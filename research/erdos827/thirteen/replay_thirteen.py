#!/usr/bin/env python3
"""Rebuild this source archive in dependency order, or replay existing Lean objects."""
import argparse
import hashlib
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

FC_REVISION = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
TOOLCHAIN = "leanprover/lean4:v4.33.1"
EXTERNAL = {"Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop",
            "FormalConjectures", "FormalConjecturesUtil", "FormalConjecturesForMathlib"}
LOCAL_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
IMPORT = re.compile(r"(?:(?:public|private|meta)\s+)*import\s+(.+)")
MODULE = re.compile(r"(?:[\w']+|«[^»]+»)(?:\.(?:[\w']+|«[^»]+»))*")


def import_header(source):
    """Read the import headers used here, respecting nested Lean block comments."""
    imports = []
    depth = 0
    for line in source.splitlines():
        out = []
        pos = 0
        while pos < len(line):
            if depth:
                token = re.search(r"/-|-/", line[pos:])
                if not token:
                    break
                depth += 1 if token.group() == "/-" else -1
                pos += token.end()
            else:
                token = re.search(r"--|/-", line[pos:])
                if not token:
                    out.append(line[pos:])
                    break
                out.append(line[pos:pos + token.start()])
                if token.group() == "--":
                    break
                depth = 1
                out.append(" ")
                pos += token.end()
        code = "".join(out).strip()
        if not code or code in ("module", "prelude"):
            continue
        match = IMPORT.fullmatch(code)
        if not match:
            if re.search(r"\bimport\b", code) and code.split()[0] in ("import","public","private","meta"):
                raise ValueError(f"Unsupported import header: {code}")
            break
        for name in match[1].split():
            if name == "all":
                continue
            if not MODULE.fullmatch(name):
                raise ValueError(f"Unsupported imported module name: {name}")
            if name not in imports:
                imports.append(name)
    return imports


def external(name):
    return name.split(".", 1)[0] in EXTERNAL


def module_path(name, suffix):
    if not LOCAL_NAME.fullmatch(name):
        raise ValueError(f"Invalid project module name: {name}")
    return Path(*name.split(".")).with_suffix(suffix)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def payload(archive, source_dir):
    with tarfile.open(archive, "r:gz") as tar:
        entries = {}
        for entry in tar:
            if entry.name in entries or not entry.isfile():
                raise ValueError(f"Duplicate or non-file archive entry: {entry.name}")
            entries[entry.name] = entry
        def read(name):
            return tar.extractfile(entries[name]).read()
        manifest = json.loads(read("manifest.json"))
        if (manifest["format"], manifest["formal_conjectures"], manifest["lean_toolchain"]) != (
                1, FC_REVISION, TOOLCHAIN):
            raise ValueError("Unrecognized archive format or dependency revision")
        ordered = read("modules.txt").decode().splitlines()
        mods = manifest["modules"]
        if not ordered or ordered != [m["name"] for m in mods] or ordered[-1] != manifest["root"]:
            raise ValueError("The module order and manifest disagree")
        prior = set()
        records = {}
        expected = {"modules.txt", "manifest.json", "replay_thirteen.py"}
        for m in mods:
            name = m["name"]
            path = module_path(name, ".lean")
            relative = "src/" + path.as_posix()
            data = read(relative)
            deps = import_header(data.decode())
            if m["imports"] != deps or digest(data) != m["sha256"]:
                raise ValueError(f"Source hash or imports disagree: {name}")
            if name in prior or any(d not in prior and not external(d) for d in deps):
                raise ValueError(f"Dependency order or duplicate module: {name}")
            prior.add(name)
            records[name] = deps
            expected.add(relative)
            if source_dir:
                target = source_dir / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
        if expected != set(entries):
            raise ValueError("The archive and manifest list different files")
        if digest(read("replay_thirteen.py")) != manifest["replay_sha256"]:
            raise ValueError("Replay helper hash disagrees")
        todo = [manifest["root"]]
        reached = set()
        while todo:
            name = todo.pop()
            if name not in reached:
                reached.add(name)
                todo.extend(d for d in records[name] if not external(d))
        if prior != reached:
            raise ValueError("The manifest contains modules outside the root's dependency closure")
    return ordered, mods


def tool_environment(fc, local_dirs):
    def output(*cmd, env=None):
        return subprocess.check_output(cmd, cwd=fc, env=env, text=True).strip()
    if output("git", "rev-parse", "HEAD") != FC_REVISION or (fc / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ValueError(f"Expected Formal Conjectures {FC_REVISION} with {TOOLCHAIN}")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("ELAN_TOOLCHAIN", None)
    lean_path = output("lake", "env", "printenv", "LEAN_PATH", env=env)
    prefix = Path(output("lake", "env", "lean", "--print-prefix", env=env))
    env["LEAN_PATH"] = os.pathsep.join([*(str(p) for p in local_dirs), lean_path])
    return env, prefix / "bin"


def build_all(ordered, modules, out, src, fc, env, binary, jobs, resume):
    """Reuse only objects built by this replayer with identical transitive source hashes."""
    store = out / ".e827-build-state.json"
    if resume:
        if not store.exists() and any(out.iterdir()):
            raise ValueError(f"No clean-replay state in {out}")
        cache = json.loads(store.read_text()) if store.exists() else {}
    else:
        if any(out.iterdir()):
            raise ValueError(f"Clean build needs an empty output directory: {out}")
        cache = {}
    def save():
        tmp = store.with_suffix(".tmp")
        tmp.write_text(json.dumps(cache, sort_keys=True))
        tmp.replace(store)
    save()
    deps = {m["name"]: [d for d in m["imports"] if not external(d)] for m in modules}
    keys = {}
    complete = set()
    for m in modules:
        n = m["name"]
        key = json.dumps([FC_REVISION, TOOLCHAIN, m["sha256"], [keys[d] for d in deps[n]]])
        keys[n] = digest(key.encode())
        saved = cache.get(n)
        if not saved or saved["key"] != keys[n]:
            continue
        base = out / module_path(n, ".olean")
        if base.is_file() and all((out / f).is_file() and digest((out / f).read_bytes()) == h
                                  for f, h in saved["outputs"].items()):
            complete.add(n)
    if complete:
        print(f"Reusing {len(complete)} clean-build objects with verified source and object hashes.", flush=True)
    def compile_one(name):
        source = src / module_path(name, ".lean")
        obj = out / module_path(name, ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([binary, "-j1", "-R", src, "-o", obj, source], cwd=fc, env=env, check=True)
        outputs = {q.relative_to(out).as_posix(): digest(q.read_bytes())
                   for q in (obj, obj.with_suffix(".olean.server"), obj.with_suffix(".olean.private")) if q.is_file()}
        return {"key": keys[name], "outputs": outputs}
    remaining = [n for n in ordered if n not in complete]
    # The pure kernel reduction of 420 finite choices can peak above 7 GiB.
    # Run this one module by itself on 16-GiB hosts.
    serial = {"E827UpperOrderGlobalGeometry"}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        active = {}
        while remaining or active:
            if not any(n in serial for n in active.values()):
                for n in remaining[:]:
                    if len(active) >= jobs:
                        break
                    if not all(d in complete for d in deps[n]):
                        continue
                    if n in serial and active:
                        break
                    print(f"[{len(complete)+len(active)+1}/{len(ordered)}] build {n}", flush=True)
                    active[pool.submit(compile_one, n)] = n
                    remaining.remove(n)
                    if n in serial:
                        break
            if not active:
                raise ValueError("No buildable module in the dependency graph")
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in done:
                n = active.pop(future)
                cache[n] = future.result()
                complete.add(n)
                save()


def replay(args):
    fc = args.formal_conjectures.resolve()
    archive = args.archive.resolve()
    with tempfile.TemporaryDirectory(prefix="e827-sources-") as tmp:
        src = Path(tmp)
        ordered, modules = payload(archive, None if args.check_only else src)
        if args.check_only:
            dirs = [p.resolve() for p in args.olean_dir]
            if not dirs or args.output is not None:
                raise ValueError("For --check-only, provide --olean-dir and omit --output")
            for name in ordered:
                if not any((p / module_path(name, ".olean")).is_file() for p in dirs):
                    raise FileNotFoundError(f"Missing project object: {name}")
        else:
            if args.output is None or args.olean_dir:
                raise ValueError("For a clean build, provide --output and omit --olean-dir")
            out = args.output.resolve()
            out.mkdir(parents=True, exist_ok=True)
            dirs = [out]
        env, bin_dir = tool_environment(fc, dirs)
        if not args.check_only:
            build_all(ordered, modules, out, src, fc, env, bin_dir / "lean", args.jobs, args.resume)
        if args.leanchecker or args.check_only:
            checker = bin_dir / "leanchecker"
            if not checker.is_file():
                raise FileNotFoundError(f"Missing pinned leanchecker: {checker}")
            targets = ordered if args.check_scope == "all" else ordered[-1:]
            for i, name in enumerate(targets, 1):
                print(f"[{i}/{len(targets)}] kernel replay {name}", flush=True)
                subprocess.run([checker, "--verbose", name], cwd=fc, env=env, check=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--archive", type=Path, default=Path(__file__).with_name("sources.tar.gz"))
    ap.add_argument("--formal-conjectures", type=Path, required=True,
                    help=f"prepared checkout at {FC_REVISION}")
    ap.add_argument("--output", type=Path, help="empty directory for the clean build")
    ap.add_argument("--check-only", action="store_true", help="kernel replay with existing objects; skip source compilation")
    ap.add_argument("--olean-dir", action="append", type=Path, default=[], help="existing object root (repeatable, priority left to right)")
    ap.add_argument("--leanchecker", action="store_true", help="also run Lean's kernel replayer after a clean source build")
    ap.add_argument("--check-scope", choices=["top", "all"], default="top",
                    help="replay declarations added by the root only (default) or by every project module")
    ap.add_argument("--jobs", type=int, default=1, help="concurrent dependency-ready compiler processes")
    ap.add_argument("--resume", action="store_true", help="continue a previous clean build in --output; verify transitive source and object hashes")
    args = ap.parse_args()
    if args.jobs < 1 or (args.check_only and args.resume):
        ap.error("Use positive --jobs and use --resume only with a source build")
    try:
        replay(args)
    except (OSError, ValueError, KeyError, tarfile.TarError, subprocess.CalledProcessError) as error:
        ap.exit(1, f"Replay failed: {error}\n")


if __name__ == "__main__":
    main()
