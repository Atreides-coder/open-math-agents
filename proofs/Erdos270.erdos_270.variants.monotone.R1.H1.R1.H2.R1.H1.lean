import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1_H2_R1
import Mathlib

/-!
# A finite-width obstruction to rationality in Erdős 270

For a rational series, the scaled tail is an integer. In a fixed-width
window it differs by a quantity tending uniformly to zero from one of a
finite family of rational polynomials evaluated at the initial index.
These polynomial values lie on a common rational lattice, so the equality
is exact far enough out. A repeated state would produce a closed
polynomial recurrence. Evaluation at successive positive half-integers
excludes every such cycle.

The original question and its monotone form are discussed at
https://www.erdosproblems.com/270 . For the diagonal denominator chain
see https://www.erdosproblems.com/forum/thread/270#post-7469 .
-/

open OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1

namespace Erdos270Bands

private def denom (m k : ℕ) := (m+1).ascFactorial k

private noncomputable def term (f : ℕ → ℕ) (i : ℕ) : ℝ :=
  ((denom (i+1) (f (i+1)) : ℕ) : ℝ)⁻¹

end Erdos270Bands

open Filter Finset Polynomial Topology

namespace Erdos270Bands

abbrev Word (H : ℕ) := Fin H → Fin (H+1)

noncomputable def windowDen (j : ℕ) : ℚ[X] :=
  ∏ i ∈ range j, (4 * (X + C ((i : ℚ) + 1)) - 2)

noncomputable def windowNum (d : ℕ → ℚ[X]) (j h : ℕ) : ℚ[X] :=
  (d h).comp (X + C (j : ℚ))

noncomputable def windowState (d : ℕ → ℚ[X]) {H : ℕ} (w : Word H) : ℚ[X] :=
  ∑ i : Fin H, windowNum d (i.val+1) (w i).val / windowDen (i.val+1)

noncomputable def windowValue (d : ℕ → ℚ[X]) {H : ℕ} (w : Word H) (n : ℕ) : ℚ :=
  ∑ i : Fin H, (windowNum d (i.val+1) (w i).val).eval (n:ℚ) /
    (windowDen (i.val+1)).eval (n:ℚ)

lemma windowDen_eval (j n : ℕ) :
    (windowDen j).eval (n : ℚ) = ∏ i ∈ range j, (4*((n:ℚ)+i+1)-2) := by
  simp [windowDen, Polynomial.eval_prod, add_assoc]

lemma windowDen_eval_pos (j n : ℕ) : 0 < (windowDen j).eval (n : ℚ) := by
  rw [windowDen_eval]
  apply Finset.prod_pos
  intro i hi
  linarith [Nat.cast_nonneg (α := ℚ) i, Nat.cast_nonneg (α := ℚ) n]

lemma windowDen_ne (j : ℕ) : windowDen j ≠ 0 := by
  intro h
  simpa [h] using windowDen_eval_pos j 0

private lemma quot_error (p q : ℚ[X]) (hq : q ≠ 0) :
    Tendsto (fun n : ℕ => p.eval (n:ℚ) / q.eval (n:ℚ) - (p/q).eval (n:ℚ)) atTop (𝓝 0) := by
  have lim := (div_tendsto_atTop_zero_of_degree_lt (p%q) q (degree_mod_lt _ hq)).comp
    (tendsto_natCast_atTop_atTop (R := ℚ))
  apply lim.congr'
  have hn := (tendsto_natCast_atTop_atTop (R := ℚ)).eventually
    (q.eventually_atTop_not_isRoot hq)
  filter_upwards [hn] with n hn
  change q.eval (n:ℚ) ≠ 0 at hn
  have eq := congrArg (Polynomial.eval (n:ℚ)) (EuclideanDomain.div_add_mod p q)
  simp only [Polynomial.eval_add, Polynomial.eval_mul] at eq
  change (p % q).eval (n:ℚ) / q.eval (n:ℚ) = _
  field_simp
  linarith

lemma window_approx (d : ℕ → ℚ[X]) {H : ℕ} (w : Word H) :
    Tendsto (fun n : ℕ => windowValue d w n - (windowState d w).eval (n:ℚ)) atTop (𝓝 0) := by
  have hl := tendsto_finsetSum (Finset.univ : Finset (Fin H)) (fun i _ =>
    quot_error (windowNum d (i.val+1) (w i).val) (windowDen (i.val+1)) (windowDen_ne _))
  simpa [windowValue, windowState, Polynomial.eval_finsetSum, Finset.sum_sub_distrib] using hl

/-- Every sufficiently large integer root of a member of a fixed finite family
forces the corresponding polynomial to vanish identically. -/
lemma eventual_identity {ι : Type*} [Finite ι] (p : ι → ℚ[X]) :
    ∀ᶠ n : ℕ in atTop, ∀ i, (p i).eval (n:ℚ) = 0 → p i = 0 := by
  apply eventually_all.mpr
  intro i
  by_cases h : p i = 0
  · exact Eventually.of_forall fun _ _ => h
  · have hn := (tendsto_natCast_atTop_atTop (R := ℚ)).eventually
      ((p i).eventually_atTop_not_isRoot h)
    exact hn.mono fun _ hx he => (hx he).elim

lemma word_repeat {H : ℕ} (w : ℕ → Word H) :
    ∃ a b : ℕ, a < b ∧ b ≤ (H+1)^H ∧ w a = w b := by
  let C := (H+1)^H
  obtain ⟨i,j,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (C+1) => w i.val) (by simp [C, Word])
  have ne : i.val ≠ j.val := fun hh => hn (Fin.ext hh)
  have ilt := i.isLt
  have jlt := j.isLt
  dsimp [C] at ilt jlt
  by_cases hh : i.val < j.val
  · exact ⟨_,_, hh, by omega, he⟩
  · exact ⟨_,_, by omega, by omega, he.symm⟩

/-- A rational polynomial takes values in one fixed lattice on all natural numbers. -/
lemma integral_step (p : ℚ[X]) :
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, ∃ z : ℤ, (M:ℚ)*p.eval (n:ℚ) = z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A,ha,hp⟩ := hp
    obtain ⟨B,hb,hq⟩ := hq
    refine ⟨A*B, Nat.mul_pos ha hb, fun n => ?_⟩
    obtain ⟨u,hu⟩ := hp n
    obtain ⟨v,hv⟩ := hq n
    refine ⟨(B:ℤ)*u+(A:ℤ)*v, ?_⟩
    push_cast
    rw [Polynomial.eval_add, ←hu, ←hv]
    ring
  | monomial e c =>
    refine ⟨c.den, Nat.pos_of_ne_zero c.den_ne_zero, fun n => ?_⟩
    refine ⟨c.num * (n:ℤ)^e, ?_⟩
    have dc : (c.den:ℚ)*c = c.num := by
      have hh := (div_eq_iff (show (c.den:ℚ)≠0 by exact_mod_cast c.den_ne_zero)).mp c.num_div_den
      linarith
    simp only [Polynomial.eval_monomial, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [← mul_assoc, dc]

lemma common_integral_step {ι : Type*} [Fintype ι] (p : ι → ℚ[X]) :
    ∃ M : ℕ, 0 < M ∧ ∀ i (n : ℕ), ∃ z : ℤ, (M:ℚ)*(p i).eval (n:ℚ) = z := by
  classical
  choose m pos hm using fun i => integral_step (p i)
  refine ⟨∏ i, m i, Finset.prod_pos (fun i _ => pos i), fun i n => ?_⟩
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  obtain ⟨z,hz⟩ := hm i n
  refine ⟨(k:ℤ)*z, ?_⟩
  rw [hk]
  push_cast
  rw [←hz]
  ring

/-- Once the represented tail is integral, a close finite-window approximation
to it determines the tail exactly. All words share the same tolerance. -/
lemma window_integer_snap (d : ℕ → ℚ[X]) (H : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ (w : Word H) (z : ℤ),
      |(z:ℝ) - (windowValue d w n : ℝ)| < δ →
      (z:ℝ) = (((windowState d w).eval (n:ℚ) : ℚ) : ℝ) := by
  obtain ⟨M,hM,hm⟩ := common_integral_step (windowState d (H:=H))
  have posM : (0:ℝ) < M := by exact_mod_cast hM
  let δ : ℝ := 1 / (2*M)
  have posδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,posδ, eventually_all.mpr fun w => ?_⟩
  have hl := window_approx d w
  have ha : ∀ᶠ n : ℕ in atTop,
      |(windowValue d w n : ℝ) - (((windowState d w).eval (n:ℚ) : ℚ) : ℝ)| < δ := by
    simpa only [Rat.dist_eq, Rat.cast_sub, Rat.cast_zero, sub_zero] using (Metric.tendsto_nhds.1 hl δ posδ)
  filter_upwards [ha] with n hn z hz
  obtain ⟨v,hv⟩ := hm w n
  have hv' : (M:ℝ) * (((windowState d w).eval (n:ℚ) : ℚ) : ℝ) = v := by exact_mod_cast hv
  have hnear := abs_sub_le (z:ℝ) (windowValue d w n : ℝ) (((windowState d w).eval (n:ℚ) : ℚ) : ℝ)
  have hlt : |(z:ℝ) - (((windowState d w).eval (n:ℚ) : ℚ) : ℝ)| < 1/(M:ℝ) := by
    dsimp [δ] at hn hz
    have he : (1:ℝ)/(2*M) + 1/(2*M) = 1/M := by field_simp; ring
    linarith
  have habs := (lt_div_iff₀ posM).mp hlt
  rw [mul_comm, ←abs_of_pos posM, ←abs_mul, mul_sub, hv'] at habs
  have hint : |(M:ℤ)*z-v| < 1 := by exact_mod_cast habs
  have bounds := abs_lt.mp hint
  have heq : (M:ℤ)*z = v := by omega
  have heq' : (M:ℝ)*(z:ℝ) = v := by exact_mod_cast heq
  exact mul_left_cancel₀ posM.ne' (heq'.trans hv'.symm)

/-- Beyond one threshold, an evaluated transition of bounded words is an
identity over the entire polynomial ring. The argument is independent of
the source of the transition. -/
lemma eventual_transition (d : ℕ → ℚ[X]) (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (u v : Word H) (h : Fin (H+1)),
      (4*(n:ℚ)-2)*(windowState d u).eval ((n:ℚ)-1)
        - (windowState d v).eval (n:ℚ) = (d h.val).eval (n:ℚ) →
      (4*X-2)*(windowState d u).comp (X-1) - windowState d v = d h.val := by
  let p (e : Word H × Word H × Fin (H+1)) : ℚ[X] :=
    (4*X-2)*(windowState d e.1).comp (X-1) - windowState d e.2.1 - d e.2.2.val
  filter_upwards [eventual_identity p] with n hn u v h he
  apply sub_eq_zero.mp
  apply hn (u,v,h)
  simpa [p, Polynomial.eval_comp, sub_eq_zero] using he

/-- A path covering at least C+1 states furnishes a positive-length closed
subpath. The path is indexed from zero, so that it can start at any physical
index of the original series. -/
lemma closed_segment {H : ℕ} (d : ℕ → ℚ[X]) (w : ℕ → Word H) (h : ℕ → ℕ)
    (hstep : ∀ i < (H+1)^H,
      (4*X-2)*(windowState d (w i)).comp (X-1) - windowState d (w (i+1)) = d (h i)) :
    ∃ (t : ℕ) (P : ℕ → ℚ[X]) (g : ℕ → ℕ), 0 < t ∧ P t = P 0 ∧
      ∀ i < t, (4*X-2)*(P i).comp (X-1) - P (i+1) = d (g i) := by
  obtain ⟨a,b,hab,hb,hw⟩ := word_repeat w
  refine ⟨b-a,(fun i => windowState d (w (a+i))),(fun i => h (a+i)), by omega, ?_, ?_⟩
  · simpa [show a+(b-a)=b by omega] using congrArg (windowState d) hw.symm
  · intro i hi
    simpa [Nat.add_assoc] using hstep (a+i) (by omega)

end Erdos270Bands

open Filter Finset Polynomial Topology

namespace Erdos270Bands

/-- A polynomial sampled on a translated integer lattice grows more slowly than
the geometric factor that occurs in the band recurrence. -/
private theorem decay (P : ℝ[X]) (c : ℝ) :
    Tendsto (fun n : ℕ => P.eval ((n : ℝ) + c) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
  have unshifted (Q : ℝ[X]) :
      Tendsto (fun n : ℕ => Q.eval (n : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simpa [add_mul] using hp.add hq
    | monomial d a =>
      have h := tendsto_pow_const_mul_const_pow_of_lt_one d
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
      simpa [mul_assoc] using h.const_mul a
  have shift (n : ℕ) : (X + C c : ℝ[X]).eval (n:ℝ) = (n:ℝ)+c := by
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  apply (unshifted (P.comp (X+C c))).congr'
  filter_upwards with n
  rw [Polynomial.eval_comp, shift]

/-- A nonnegative source on the positive half-integer lattice with at least one
positive value cannot be the image of this first-order difference operator. -/
theorem no_half_integer_source (P : ℝ[X]) (D : ℕ → ℝ)
    (hn : ∀ k, 0 ≤ D k) (hp : ∃ k, 0 < D k)
    (h : ∀ k : ℕ, (4 * (k : ℝ)) * P.eval ((k : ℝ) - 1 / 2) -
      P.eval ((k : ℝ) + 1 / 2) = D k) : False := by
  let p (k : ℕ) := P.eval ((k : ℝ) + 1/2)
  have init : p 0 = -D 0 := by
    apply neg_eq_iff_eq_neg.mp
    simpa [p] using h 0
  have step (k : ℕ) : p (k+1) = 4 * ((k : ℝ)+1) * p k - D (k+1) := by
    have hk := h (k+1)
    simp only [Nat.cast_add, Nat.cast_one, show (k:ℝ)+1-1/2 = k+1/2 by ring] at hk
    dsimp [p]
    push_cast
    linarith
  have np : ∀ k, p k ≤ 0 := by
    intro k
    induction k with
    | zero => rw [init]; linarith [hn 0]
    | succ k ih =>
      rw [step]
      exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) ih).trans (hn _))
  have below (k : ℕ) : p (k+1) ≤ 2 * p k := by
    rw [step]
    have hcoef : (2 : ℝ) ≤ 4 * ((k : ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [mul_le_mul_of_nonpos_right hcoef (np k), hn (k+1)]
  let v (k : ℕ) := p k * (1 / 2 : ℝ)^k
  have anti : Antitone v := by
    apply antitone_nat_of_succ_le
    intro k
    dsimp [v]
    rw [pow_succ]
    have hb := mul_le_mul_of_nonneg_right (below k) (show 0 ≤ (1/2:ℝ)^k by positivity)
    linarith
  obtain ⟨j, hj⟩ := hp
  have hjp : p j < 0 := by
    cases j with
    | zero => rw [init]; linarith
    | succ j =>
      rw [step]
      have hh : 4 * ((j:ℝ)+1) * p j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (np j)
      linarith
  have hvj : v j < 0 := mul_neg_of_neg_of_pos hjp (by positivity)
  have lim : Tendsto v atTop (𝓝 0) := decay P (1/2)
  have hlarge := (lim.eventually_const_lt hvj).and (eventually_ge_atTop j)
  obtain ⟨k, hk, hjk⟩ := hlarge.exists
  exact (anti hjk).not_gt hk

/-- The digit of lag difference `h`, regarded as a polynomial in the return
index. -/
noncomputable def digit (h : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.range h, (2 * X - C (i : ℚ))

private theorem digit_grid (k h : ℕ) :
    ((digit h).map (Rat.castHom ℝ)).eval ((k : ℝ)+1/2) = ((2*k+1).descFactorial h : ℕ) := by
  simp only [digit, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_natCast, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_natCast, map_natCast]
  rw [show (2:ℝ)*((k:ℝ)+1/2) = ((2*k+1 : ℕ):ℝ) by push_cast; ring,
    ← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial]

/-- A nonempty sum of band digits is outside the image of the polynomial
recurrence operator. No bound on the degrees or multiplicities is necessary. -/
theorem no_cycle_sum (P : ℚ[X]) {t : ℕ} (ht : 0<t) (h : Fin t → ℕ) :
    (4*X-2) * P.comp (X-1) - P ≠ ∑ i, digit (h i) := by
  intro he
  let D (k : ℕ) : ℝ := ∑ i, ((2*k+1).descFactorial (h i) : ℕ)
  apply no_half_integer_source (P.map (Rat.castHom ℝ)) D
  · intro k
    exact Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  · let i : Fin t := ⟨0, ht⟩
    refine ⟨h i, Finset.sum_pos' (fun j _ => Nat.cast_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩⟩
    exact_mod_cast Nat.descFactorial_pos.mpr (show h i ≤ 2*h i+1 by omega)
  · intro k
    have E := congrArg (fun Q : ℚ[X] => (Q.map (Rat.castHom ℝ)).eval ((k:ℝ)+1/2)) he
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
      Polynomial.map_comp, Polynomial.map_one, Polynomial.map_sum, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_one, Polynomial.eval_finsetSum, digit_grid] at E
    simpa only [D, show (4:ℝ)*((k:ℝ)+1/2)-2=4*(k:ℝ) by ring,
      show (k:ℝ)+1/2-1=k-1/2 by ring] using E

/-- A positive-length polynomial path cannot return to its initial polynomial.
The path can use arbitrary digits at its successive edges. -/
theorem no_closed_walk (state : ℕ → ℚ[X]) {t : ℕ} (ht : 0<t)
    (d : Fin t → ℕ) (closed : state t = state 0)
    (edge : ∀ i : Fin t, (4*X-2) * (state i).comp (X-1) - state (i.val+1) = digit (d i)) :
    False := by
  have back : ∑ i : Fin t, state (i.val+1) = ∑ i : Fin t, state i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun i => state (i+1)) t, Fin.sum_univ_eq_sum_range state t]
    have h1 := Finset.sum_range_succ state t
    have h2 := Finset.sum_range_succ' state t
    rw [closed] at h1
    exact add_right_cancel (h2.symm.trans h1)
  apply no_cycle_sum (∑ i : Fin t, state i.val) ht d
  calc
    _ = ∑ i : Fin t, ((4*X-2) * (state i).comp (X-1) - state (i.val+1)) := by
      rw [Polynomial.sum_comp, Finset.mul_sum, Finset.sum_sub_distrib, back]
    _ = _ := Finset.sum_congr rfl fun i _ => edge i

end Erdos270Bands

/- Finite-window estimates for the normalized Erdős 270 tail. -/

open Finset Filter Polynomial Topology

namespace Erdos270Bands

/-- The scaled tail just after an H-term window is uniformly small as soon
as the last available lower bound on the monotone length reaches n+1. -/
theorem band_window_tail {f : ℕ → ℕ} (hm : Monotone f) {n H : ℕ}
    (hn : 2 ≤ n) (hend : n+1 ≤ f (n+H+1)) :
    Summable (fun j => (denom n n : ℝ)*term f (n+H+j)) ∧
      0 ≤ (∑' j, (denom n n : ℝ)*term f (n+H+j)) ∧
      (∑' j, (denom n n : ℝ)*term f (n+H+j)) ≤ 3/(4*(n:ℝ)+2) := by
  obtain ⟨sm,bd⟩ := frozen_tail_bound hm (denom n n) (n+H) n (by omega) hend
  refine ⟨sm, tsum_nonneg (fun j => by unfold term; positivity), bd.trans ?_⟩
  have comp : (denom (n+1) n : ℝ) ≤ denom (n+H+1) n := by
    exact_mod_cast denom_mono_base (by omega : n+1 ≤ n+H+1) n
  have pos : (0:ℝ) < denom (n+1) n := by exact_mod_cast denom_pos _ _
  have nn : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have diag : (denom n n : ℝ)*(2*n+1) = (n+1)*denom (n+1) n := by
    exact_mod_cast (show denom n n*(2*n+1)=(n+1)*denom (n+1) n by
      rw [← show denom n (n+1) = (n+1)*denom (n+1) n from (Nat.succ_ascFactorial _ _).symm]
      change _ = (n+1+n)*denom n n
      ring)
  calc
    _ ≤ (denom n n : ℝ)/(n:ℝ)*(denom (n+1) n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ pos comp) (by positivity)
    _ = ((n:ℝ)+1)/((n:ℝ)*(2*n+1)) := by
      field_simp [pos.ne', show (n:ℝ) ≠ 0 by linarith]
      nlinarith [diag]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [show (n:ℝ)*(n-2) ≥ 0 by positivity, nn]

theorem band_diagonal_succ (n : ℕ) :
    denom (n+1) (n+1) = denom n n*(4*n+2) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n+1))
  rw [show (n+1).factorial * denom (n+1) (n+1) = _ from Nat.factorial_mul_ascFactorial _ _,
    show n+1+(n+1) = (n+n+1)+1 by omega, Nat.factorial_succ (n+n+1),
    Nat.factorial_succ (n+n), Nat.factorial_succ n,
    ← show n.factorial * denom n n = _ from Nat.factorial_mul_ascFactorial _ _]
  ring

theorem band_digit_mul (m k h : ℕ) (hh : k+h=m) :
    denom m k * (2*m).descFactorial h = denom m m := by
  induction h generalizing k with
  | zero => simp_all
  | succ h ih =>
    have rel : k+1+h=m := by omega
    have fac : 2*m-h = m+1+k := by omega
    rw [Nat.descFactorial_succ, fac, ←mul_assoc, mul_comm (denom m k)]
    exact ih (k+1) rel


theorem band_digit_eval (m h : ℕ) :
    (digit h).eval (m:ℚ) = ((2*m).descFactorial h : ℕ) := by
  simp only [digit, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_C]
  rw [show (2:ℚ)*(m:ℚ) = ((2*m:ℕ):ℚ) by push_cast; ring,
    ← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial]

theorem band_den_eval (n j : ℕ) :
    (denom n n : ℚ) * (windowDen j).eval (n:ℚ) = denom (n+j) (n+j) := by
  rw [windowDen_eval]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ←mul_assoc, ih,
      show n+(j+1) = (n+j)+1 by omega, band_diagonal_succ]
    push_cast
    ring

/-- Exact rational expression for one term, whose denominator depends only on
the offset in the window. -/
theorem band_finite_term (n j k h : ℕ) (hh : k+h=n+j) :
    (denom n n:ℚ)/(denom (n+j) k:ℚ) =
      (windowNum digit j h).eval (n:ℚ) / (windowDen j).eval (n:ℚ) := by
  have du := band_den_eval n j
  have dk : (denom (n+j) k:ℚ) * (((2*(n+j)).descFactorial h:ℕ):ℚ) =
      denom (n+j) (n+j) := by exact_mod_cast band_digit_mul (n+j) k h hh
  simp only [windowNum, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, ←Nat.cast_add, band_digit_eval]
  apply (div_eq_div_iff (by exact_mod_cast (denom_pos _ _).ne') (windowDen_eval_pos _ _).ne').mpr
  rw [du, mul_comm, dk]

noncomputable def bandTail (f : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑' j, (denom n n : ℝ) * term f (n+j)

/-- The first H terms are exactly the window's rational value. -/
theorem band_window_split {f : ℕ → ℕ} (hm : Monotone f) {n H : ℕ}
    (hn : 2 ≤ n) (w : Word H)
    (hword : ∀ i : Fin H, f (n+i.val+1)+(w i).val = n+i.val+1)
    (hend : n+1 ≤ f (n+H+1)) :
    Summable (fun j => (denom n n : ℝ) * term f (n+j)) ∧
      |bandTail f n - (windowValue digit w n : ℝ)| ≤ 3/(4*(n:ℝ)+2) := by
  obtain ⟨smt,r0,rbd⟩ := band_window_tail hm hn hend
  have sm : Summable (fun j => (denom n n : ℝ)*term f (n+j)) := by
    apply (summable_nat_add_iff H).mp
    simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using smt
  refine ⟨sm, ?_⟩
  have head : ∑ i ∈ range H, (denom n n:ℝ)*term f (n+i) = (windowValue digit w n : ℝ) := by
    rw [←Fin.sum_univ_eq_sum_range (fun i => (denom n n:ℝ)*term f (n+i)) H]
    simp only [windowValue, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    have he := band_finite_term n (i.val+1) (f (n+i.val+1)) (w i).val (by
      simpa only [←Nat.add_assoc] using hword i)
    simpa only [term, ←Nat.add_assoc, Rat.cast_div, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv] using
      congrArg (fun x : ℚ => (x:ℝ)) he
  have eq := sm.sum_add_tsum_nat_add H
  change _ + _ = bandTail f n at eq
  rw [head] at eq
  have sr : (∑' j, (denom n n:ℝ)*term f (n+(j+H))) =
      (∑' j, (denom n n:ℝ)*term f (n+H+j)) := by
    apply tsum_congr
    intro j
    rw [show n+(j+H)=n+H+j by omega]
  rw [sr] at eq
  rw [show bandTail f n - (windowValue digit w n:ℝ) =
    (∑' j, (denom n n:ℝ)*term f (n+H+j)) by linarith, abs_of_nonneg r0]
  exact rbd

/-- The exact recurrence in the physical index. -/
theorem band_step {f : ℕ → ℕ} (n h : ℕ) (hh : f (n+1)+h=n+1)
    (sm : Summable (fun j => (denom n n : ℝ) * term f (n+j))) :
    (4*(n:ℝ)+2)*bandTail f n - bandTail f (n+1) = (((digit h).eval ((n+1:ℕ):ℚ) : ℚ) : ℝ) := by
  have parts := sm.sum_add_tsum_nat_add 1
  simp only [sum_range_one, Nat.add_zero] at parts
  change _ + _ = bandTail f n at parts
  have scale : (denom (n+1) (n+1):ℝ) = (denom n n:ℝ)*(4*(n:ℝ)+2) := by
    exact_mod_cast band_diagonal_succ n
  have tail_eq : bandTail f (n+1) =
      (4*(n:ℝ)+2) * (∑' j, (denom n n:ℝ) * term f (n+(j+1))) := by
    rw [bandTail, ←tsum_mul_left]
    apply tsum_congr
    intro j
    rw [scale, show n+1+j=n+(j+1) by omega]
    ring
  have head_eq : (4*(n:ℝ)+2)*((denom n n:ℝ)*term f n) =
      (((digit h).eval ((n+1:ℕ):ℚ) : ℚ) : ℝ) := by
    rw [band_digit_eval]
    simp only [Rat.cast_natCast, term]
    rw [←mul_assoc, mul_comm (4*(n:ℝ)+2), ←scale, ←div_eq_mul_inv]
    apply (div_eq_iff (by exact_mod_cast (denom_pos _ _).ne')).mpr
    exact_mod_cast (by simpa [mul_comm] using (band_digit_mul (n+1) (f (n+1)) h hh).symm :
      denom (n+1) (n+1) = (2*(n+1)).descFactorial h * denom (n+1) (f (n+1)))
  rw [←parts, tail_eq, mul_add, add_sub_cancel_right]
  exact head_eq

end Erdos270Bands

/- A rational monotone example must exit every fixed near-diagonal band in
every sufficiently late interval of an explicitly bounded length. -/

open Filter Finset Polynomial Topology

namespace Erdos270Bands

def bandWord (g : ℕ → ℕ) (H n : ℕ) : Word H := fun i =>
  ⟨min (g (n+i.val+1)) H, Nat.lt_succ_of_le (min_le_right _ _)⟩

private lemma match_polynomial_blocks (d : ℕ → ℚ[X]) (H : ℕ) (g : ℕ → ℕ) (T : ℕ → ℝ)
    (acyclic : ∀ (t : ℕ) (P : ℕ → ℚ[X]) (v : ℕ → ℕ), 0 < t → P t = P 0 →
      (∀ i < t, (4*X-2)*(P i).comp (X-1)-P (i+1) = d (v i)) → False)
    (hT : ∀ᶠ n : ℕ in atTop,
      (∀ j ≤ H, g (n+j+1) ≤ H) →
      T n = (((windowState d (bandWord g H n)).eval (n:ℚ) : ℚ) : ℝ))
    (hrec : ∀ᶠ n : ℕ in atTop, g (n+1) ≤ H →
      (4*((n:ℝ)+1)-2)*T n - T (n+1) =
        (((d (g (n+1))).eval ((n:ℚ)+1) : ℚ) : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∃ j < (H+1)^H+H+1, H < g (n+j+1) := by
  obtain ⟨N1,ex⟩ := eventually_atTop.mp hT
  obtain ⟨N2,rec⟩ := eventually_atTop.mp hrec
  obtain ⟨N3,tr⟩ := eventually_atTop.mp (eventual_transition d H)
  filter_upwards [eventually_ge_atTop N1,eventually_ge_atTop N2,eventually_ge_atTop N3]
    with n hn1 hn2 hn3
  by_contra! bound
  let w (i : ℕ) := bandWord g H (n+i)
  have exactState (i : ℕ) (hi : i ≤ (H+1)^H) :
      T (n+i) = (((windowState d (w i)).eval ((n+i:ℕ):ℚ) : ℚ) : ℝ) := by
    apply ex _ (by omega)
    intro j hj
    simpa [Nat.add_assoc] using bound (i+j) (by omega)
  have step (i : ℕ) (hi : i < (H+1)^H) :
      (4*X-2)*(windowState d (w i)).comp (X-1)-windowState d (w (i+1)) =
        d (g (n+i+1)) := by
    let m := n+i
    have hi' : i+1 ≤ (H+1)^H := by omega
    let h : Fin (H+1) := ⟨g (n+i+1), Nat.lt_succ_of_le (bound i (by omega))⟩
    apply tr (m+1) (by dsimp [m]; omega) (w i) (w (i+1)) h
    have hh := rec m (by dsimp [m]; omega) (bound i (by omega))
    have hcur := exactState i hi.le
    have hnext := exactState (i+1) hi'
    have hnex : n+(i+1)=m+1 := by dsimp [m]; omega
    rw [hnex] at hnext
    change T m = _ at hcur
    rw [hcur,hnext] at hh
    have eq : (4*((m:ℚ)+1)-2) * (windowState d (w i)).eval (m:ℚ) -
        (windowState d (w (i+1))).eval ((m:ℚ)+1) = (d h.val).eval ((m:ℚ)+1) := by
      exact_mod_cast hh
    simpa [Nat.cast_add, Nat.cast_one] using eq
  obtain ⟨t,P,v,ht,hc,he⟩ := closed_segment d w (fun i => g (n+i+1)) step
  exact acyclic t P v ht hc he

/-- Under rationality, a sufficiently late interval of `(H+1)^H+H+1`
consecutive positions contains a deficit larger than H. -/
theorem rational_band_escape {f : ℕ → ℕ} (hm : Monotone f)
    (slow : ∀ᶠ n : ℕ in atTop, f n ≤ n) (a : ℚ) (ha : (a:ℝ) = Erdos270.series f) (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ j < (H+1)^H+H+1, f (n+j+1)+H < n+j+1 := by
  let g (m : ℕ) := m-f m
  obtain ⟨N,sf⟩ := eventually_atTop.mp slow
  obtain ⟨δ,δpos,snap⟩ := window_integer_snap digit H
  have small : ∀ᶠ n : ℕ in atTop, (3:ℝ)/(4*(n:ℝ)+2) < δ := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 3
    filter_upwards [h.eventually_lt_const δpos, eventually_ge_atTop 1] with n hn hn1
    have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) pn (by linarith)) hn
  have local_state : ∀ᶠ n : ℕ in atTop, (∀ j ≤ H, g (n+j+1) ≤ H) →
      bandTail f n = (((windowState digit (bandWord g H n)).eval (n:ℚ) : ℚ) : ℝ) := by
    filter_upwards [snap,small,eventually_tail_integer slow a ha,
      eventually_ge_atTop N,eventually_ge_atTop 2] with n sn hsmall hint hn hn2
    intro localBound
    let w := bandWord g H n
    have hw (i : Fin H) : f (n+i.val+1)+(w i).val=n+i.val+1 := by
      have hi := localBound i.val i.isLt.le
      have ff := sf (n+i.val+1) (by omega)
      simp [w,bandWord,min_eq_left hi,g] at *
      omega
    have last := localBound H le_rfl
    change n+H+1-f (n+H+1) ≤ H at last
    obtain ⟨sm,approx⟩ := band_window_split hm hn2 w hw (by omega)
    obtain ⟨z,hz⟩ := hint sm
    change bandTail f n = (z:ℝ) at hz
    rw [hz] at approx ⊢
    exact sn w z (approx.trans_lt hsmall)
  have hRec : (∀ᶠ n : ℕ in atTop, g (n+1) ≤ H →
      (4*((n:ℝ)+1)-2)*bandTail f n - bandTail f (n+1) =
        (((digit (g (n+1))).eval ((n:ℚ)+1) : ℚ) : ℝ)) := by
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (H+2)] with n hn hh
    intro hg
    have slow' := sf (n+1) (by omega)
    have hg' : n+1-f (n+1) ≤ H := hg
    have sm := (frozen_tail_bound hm (denom n n) n 1 (by decide) (by omega)).1
    have h := band_step n (g (n+1)) (by dsimp [g]; omega) sm
    simpa [show 4*((n:ℝ)+1)-2=4*n+2 by ring] using h
  have he := match_polynomial_blocks digit H g (bandTail f)
    (fun t P v ht hc hstep => no_closed_walk P ht (fun i => v i.val) hc (fun i => hstep i.val i.isLt))
    local_state hRec
  filter_upwards [he] with n he
  obtain ⟨i,hi,hg⟩ := he
  exact ⟨i,hi,by dsimp [g] at hg; omega⟩

end Erdos270Bands

theorem OMA.solution : OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1_H2_R1.H1 := by
  intro f hm slow a ha H
  exact Erdos270Bands.rational_band_escape hm slow a ha H
