# Thirteen points on a rectangular hyperbola

Fix a nondegenerate rectangular hyperbola in the Euclidean plane. Among any thirteen points on it, with no three collinear and no four concyclic, five can be chosen so that the ten triangles they determine have pairwise distinct circumradii. A twelve-point example on the same curve has no such five. Thus the guarantee threshold on this curve is exactly thirteen. For unrestricted planar sets the example gives the lower bound of thirteen for the five-point problem in Erdős 827. The unrestricted upper bound of thirteen remains a separate question.

## Proof

Write a point of the standard hyperbola as $P(t)=(t,1/t)$. For three squared parameters $x,y,z$, the quantity $4R^2$ is $(1+xy)(1+xz)(1+yz)/(xyz)$. At least seven of the thirteen parameters lie on a common branch. Their squared parameters are positive and distinct. The product of any four of these squared parameters differs from one by the general-position hypothesis. Ordering their logarithms gives a strict sign for every sum of four.

Suppose every five among the seven contain two triples with equal score. A common-edge score comparison is controlled by the corresponding four-log sum. For a collision sharing just one vertex, moving that vertex gives strict comparisons between other scores. These consequences of the actual radius formula exclude every four-log sign pattern except a list of ten. Taking reciprocals pairs those ten patterns. In each of the five representative patterns, the real logarithms and score comparisons obey a finite system of constraints, including one collision requirement for each of the 21 five-subsets. The Lean proof derives each input from the seven real parameters. Linear inequalities and propositional deductions then give a contradiction in all five cases. Combining the resulting selection theorem with the twelve-point construction proves sharpness.

## Related work

Martínez and Roldán-Pensado give bounds for general planar sets and for points on algebraic curves. The earlier local construction gives twelve points in general position on the rectangular hyperbola. Independent Left to Solve notes also report the planar lower bound and study antipodal configurations. The theorem here quantifies over every general-position set on the curve and assumes no common radius, common product, or prescribed pattern of collisions. [Martínez and Roldán-Pensado](https://doi.org/10.1007/s10474-014-0443-z) · [Platform notes](https://lefttosolve.com/api/desk/board?problem=Erdos827.erdos_827&since=963470)

## Lean declarations

| Declaration in namespace E827 | Statement |
| --- | --- |
| seven_score_selection | Five of seven admissible positive parameters have ten distinct scores. |
| thirteen_on_rectangular_hyperbola | Every general-position finite set of size at least thirteen on the standard hyperbola contains the required five points. |
| thirteen_on_similar_hyperbola | The same assertion on any Euclidean similarity image of the standard hyperbola. |
| rectangular_hyperbola_sharp | Thirteen is the least guarantee size on the standard hyperbola. |

The complete import closure is in [sources.tar.gz](sources.tar.gz). The top-level statements and deductions can also be read directly in [Erdos827Thirteen.lean](Erdos827Thirteen.lean). Each source module has a SHA-256 digest in the [manifest](manifest.json). The earlier [twelve-point obstruction](../TwelvePointObstruction.lean) includes the lower bound stated with the original planar definition.

## Reproduce the proof

Use a prepared checkout of google-deepmind/formal-conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned Lean 4.33.1 toolchain and built dependencies. With Python 3 and Lake available, run this command from the directory containing the archive and replay script. Choose a fresh directory for the compiled objects.

```sh
python3 replay_thirteen.py --formal-conjectures /path/to/formal-conjectures --output /path/to/fresh-objects --leanchecker
```

The script verifies the archive manifest, recompiles the project modules from source, and invokes the pinned kernel replayer on the final module. The final source also prints the axiom dependencies for the four declarations above.
