import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1

/-! A linear envelope for the fast monotone branch of Erdős 270.
For integer A, the denominators ((A+1)n)!/n! form a divisibility chain.
At a first crossing of A*n, the scaled tail is simultaneously a positive
integer and less than 1. H1 gives its quantitative consequence for each
possible rational denominator. The shifted chain (2n+1)!/n! also rules
out infinitely many positive crossings for a function eventually below n+1.
H2 is the remaining bounded-slope regime with infinitely many larger overshoots.

For related finite telescoping and the quadratic growth case see prior desk
note #890023 on the parent fast step, and for the original monotone problem
see https://www.erdosproblems.com/270 and https://arxiv.org/abs/2504.18712.
-/

namespace OMA.R_Erdos270_erdos_270_variants_monotone_R1_H2_R2

open Finset Filter

/-- Every rational value constrains every positive index by its denominator. -/
def H1 : Prop := ∀ f : ℕ → ℕ, Monotone f → ∀ a : ℚ, (a:ℝ) = Erdos270.series f →
  ∀ A : ℕ, a.den < A*(A+1).factorial → ∀ n : ℕ, f (n+1) ≤ A*(n+1)

/-- Orders with a global linear upper bound and infinitely many overshoots of n+1. -/
def H2 : Prop := ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop →
  (∃ A : ℕ, ∀ n : ℕ, f (n+1) ≤ A*(n+1)) →
  (∃ᶠ n in atTop, n+1 < f n) → Irrational (Erdos270.series f)

lemma denom_pos (m k : ℕ) : 0 < ((m+1).ascFactorial k) := Nat.ascFactorial_pos _ _

lemma denom_prod (m k : ℕ) : ((m+1).ascFactorial k) = ∏ i ∈ Icc (m+1) (m+k), i := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (m+1+k)*((m+1).ascFactorial k) = _
    rw [ih]
    rw [show m + (k+1) = m+k+1 by omega, prod_Icc_succ_top (by omega)]
    ring

lemma denom_mono_base {u v : ℕ} (h : u ≤ v) (k : ℕ) : ((u+1).ascFactorial k) ≤ ((v+1).ascFactorial k) := by
  induction k with
  | zero => simp
  | succ k ih => exact Nat.mul_le_mul (by omega : u+1+k ≤ v+1+k) ih

lemma denom_length_dvd (m : ℕ) {k t : ℕ} (h : k ≤ t) : ((m+1).ascFactorial k) ∣ ((m+1).ascFactorial t) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, (Nat.ascFactorial_mul_ascFactorial _ _ _).symm⟩

lemma le_dvd_diagonal {a n : ℕ} (ha : 0 < a) (hn : a ≤ n) : a ∣ ((n+1).ascFactorial n) :=
  (Nat.dvd_factorial ha hn).trans (Nat.factorial_dvd_ascFactorial _ _)

lemma series_eq (f : ℕ → ℕ) : Erdos270.series f = ∑' i, (((i+2).ascFactorial (f (i+1)) : ℝ)⁻¹) := by
  unfold Erdos270.series
  apply tsum_congr
  intro i
  simp [denom_prod,Nat.cast_prod,Nat.add_assoc]

private lemma denom_first (m k : ℕ) : ((m+1).ascFactorial (k+1)) = (m+1)*((m+1+1).ascFactorial k) :=
  (Nat.succ_ascFactorial (m+1) k).symm

/-- Difference of consecutive reciprocal products of fixed length. -/
lemma frozen_difference (m k : ℕ) :
    (((m+1).ascFactorial k) : ℝ)⁻¹ - (((m+1+1).ascFactorial k) : ℝ)⁻¹ = (k : ℝ)/(((m+1).ascFactorial (k+1)) : ℝ) := by
  have last : (((m+1).ascFactorial (k+1)) : ℝ) = ((m:ℝ)+1+k) * ((m+1).ascFactorial k) := by
    exact_mod_cast (show ((m+1).ascFactorial (k+1)) = (m+1+k)*((m+1).ascFactorial k) by rfl)
  have first : (((m+1).ascFactorial (k+1)) : ℝ) = ((m:ℝ)+1) * ((m+1+1).ascFactorial k) := by
    exact_mod_cast denom_first m k
  apply (eq_div_iff (by exact_mod_cast (denom_pos m (k+1)).ne')).mpr
  rw [sub_mul]
  have left : (((m+1).ascFactorial k) : ℝ)⁻¹ * ((m+1).ascFactorial (k+1)) = m+1+k := by
    rw [last]
    field_simp [show (((m+1).ascFactorial k) : ℝ) ≠ 0 by exact_mod_cast (denom_pos m k).ne']
  have right : (((m+1+1).ascFactorial k) : ℝ)⁻¹ * ((m+1).ascFactorial (k+1)) = m+1 := by
    rw [first]
    field_simp [show (((m+1+1).ascFactorial k) : ℝ) ≠ 0 by exact_mod_cast (denom_pos (m+1) k).ne']
  rw [left,right]
  ring

/-- Retain the final boundary contribution in the finite telescoping sum. -/
lemma frozen_partial_bound {f : ℕ → ℕ} (hm : Monotone f) (d s k N : ℕ) (hk : 0 < k)
    (bl : k+1 ≤ f (s+1)) :
    ∑ j ∈ range N, (d:ℝ)*(((s+j+2).ascFactorial (f (s+j+1)) : ℝ)⁻¹) ≤ (d:ℝ)/k *
      ((((s+2).ascFactorial k) : ℝ)⁻¹ - (((s+N+2).ascFactorial k) : ℝ)⁻¹) := by
  let w (j : ℕ) : ℝ := (d:ℝ)/k*(((s+j+2).ascFactorial k) : ℝ)⁻¹
  have step (j : ℕ) : (d:ℝ)*(((s+j+2).ascFactorial (f (s+j+1)) : ℝ)⁻¹) ≤ w j - w (j+1) := by
    let m := s+j+1
    have len : k+1 ≤ f m := bl.trans (hm (by dsimp [m]; omega))
    have low : ((m+1).ascFactorial (k+1)) ≤ ((m+1).ascFactorial (f m)) :=
      Nat.le_of_dvd (denom_pos _ _) (denom_length_dvd _ len)
    have cmp : (((m+1).ascFactorial (f m)) : ℝ)⁻¹ ≤ (((m+1).ascFactorial (k+1)) : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast denom_pos m (k+1)) (by exact_mod_cast low)
    calc
      _ ≤ (d:ℝ)*(((m+1).ascFactorial (k+1)) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left cmp (by positivity)
      _ = (d:ℝ)/k * ((((m+1).ascFactorial k) : ℝ)⁻¹ - (((m+1+1).ascFactorial k) : ℝ)⁻¹) := by
        rw [frozen_difference]
        field_simp [show (k:ℝ)≠0 by exact_mod_cast hk.ne']
      _ = _ := by
        dsimp [w,m]
        rw [mul_sub]
        congr 3
  calc
    _ ≤ ∑ j ∈ range N, (w j - w (j+1)) := sum_le_sum fun j _ => step j
    _ = w 0 - w N := by
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ,ih]; ring
    _ = _ := by simp only [w,Nat.add_zero,mul_sub]

/-- Freeze the monotone length at k+1 from index s+1 onward. -/
lemma frozen_tail_bound {f : ℕ → ℕ} (hm : Monotone f) (d s k : ℕ) (hk : 0<k)
    (bl : k+1 ≤ f (s+1)) :
    Summable (fun j => (d:ℝ)*(((s+j+2).ascFactorial (f (s+j+1)) : ℝ)⁻¹)) ∧
    (∑' j, (d:ℝ)*(((s+j+2).ascFactorial (f (s+j+1)) : ℝ)⁻¹)) ≤ (d:ℝ)/k*(((s+2).ascFactorial k) : ℝ)⁻¹ := by
  have nn (j : ℕ) : 0 ≤ (d:ℝ)*(((s+j+2).ascFactorial (f (s+j+1)) : ℝ)⁻¹) := by positivity
  have bd (N : ℕ) : ∑ j ∈ range N, (d:ℝ)*(((s+j+2).ascFactorial (f (s+j+1)) : ℝ)⁻¹) ≤ (d:ℝ)/k*(((s+2).ascFactorial k) : ℝ)⁻¹ := by
    apply (frozen_partial_bound hm d s k N hk bl).trans
    rw [mul_sub]
    have nn' : 0 ≤ (d:ℝ)/k*(((s+N+2).ascFactorial k) : ℝ)⁻¹ := by positivity
    linarith
  have sm := summable_of_sum_range_le nn bd
  exact ⟨sm, sm.tsum_le_of_sum_range_le bd⟩

/-- Exact multiplier between consecutive terms of the factorial divisibility chain
with integer slope A. -/
lemma slope_multiplier (A n : ℕ) :
    (fun (m k : ℕ) => (m+1).ascFactorial k) (n+1) (A*(n+1)) =
      (fun (m k : ℕ) => (m+1).ascFactorial k) n (A*n) * ((A+1)*(n+1+A*n).ascFactorial A) := by
  let denom := (fun (m k : ℕ) => (m+1).ascFactorial k)
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  calc
    (n+1)*denom (n+1) (A*(n+1)) = denom n (A*(n+1)+1) :=
      Nat.succ_ascFactorial (n+1) _
    _ = denom n (A*n) * (n+1+A*n).ascFactorial (A+1) := by
      rw [show A*(n+1)+1=A*n+(A+1) by ring]
      exact (Nat.ascFactorial_mul_ascFactorial _ _ _).symm
    _ = (n+1)*(denom n (A*n) * ((A+1)*(n+1+A*n).ascFactorial A)) := by
      rw [Nat.ascFactorial_succ]
      ring

/-- Any denominator clearing the rational value and the finite prefix leaves an integer tail. -/
lemma cleared_tail_integer {f : ℕ → ℕ} (a : ℚ) (ha : (a:ℝ) = Erdos270.series f)
    (n D : ℕ) (hd : a.den ∣ D)
    (hprefix : ∀ i < n, (fun (m k : ℕ) => (m+1).ascFactorial k) (i+1) (f (i+1)) ∣ D)
    (sm : Summable (fun j => (D:ℝ)*(fun (f : ℕ → ℕ) (i : ℕ) => (((i+2).ascFactorial (f (i+1)) : ℝ)⁻¹)) f (n+j))) :
    ∃ z : ℤ, (∑' j, (D:ℝ)*(fun (f : ℕ → ℕ) (i : ℕ) => (((i+2).ascFactorial (f (i+1)) : ℝ)⁻¹)) f (n+j)) = (z:ℝ) := by
  let denom := (fun (m k : ℕ) => (m+1).ascFactorial k)
  let term := (fun (f : ℕ → ℕ) (i : ℕ) => (((i+2).ascFactorial (f (i+1)) : ℝ)⁻¹))
  obtain ⟨u,hu⟩ := hd
  have full : Summable (fun i => (D:ℝ)*term f i) := by
    apply (summable_nat_add_iff n).mp
    simpa only [add_comm n] using sm
  obtain ⟨M,hM⟩ : ∑ i ∈ range n, (D:ℝ)*term f i ∈ (Int.castRingHom ℝ).range :=
    sum_mem fun i hi => ⟨(D / denom (i+1) (f (i+1)) : ℕ), by
      rw [eq_intCast, Int.cast_natCast, Nat.cast_div (hprefix i (mem_range.mp hi))
        (by exact_mod_cast (denom_pos (i+1) (f (i+1))).ne')]
      rfl⟩
  have parts := full.sum_add_tsum_nat_add n
  have total : (∑' j, (D:ℝ)*term f j) = (D:ℝ)*a := by
    rw [tsum_mul_left, ← series_eq, ← ha]
  rw [total] at parts
  have hM' : (M : ℝ) = ∑ i ∈ range n, (D:ℝ)*term f i := hM
  have h := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num a)
  have hD' : (D:ℝ) = a.den*u := by exact_mod_cast hu
  push_cast at h
  refine ⟨u*a.num-M, ?_⟩
  simp only [add_comm _ n] at parts
  push_cast
  linear_combination parts + hM' + (a : ℝ)*hD' + (u : ℝ)*h

lemma shifted_slope_chain {i n : ℕ} (h : i ≤ n) :
    (fun (m k : ℕ) => (m+1).ascFactorial k) i (i+1) ∣ (fun (m k : ℕ) => (m+1).ascFactorial k) n (n+1) := by
  let denom := (fun (m k : ℕ) => (m+1).ascFactorial k)
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    apply ih.trans
    refine ⟨4*n+6, ?_⟩
    have h0 : denom (n+1) (n+1) = denom n n * (2*(n+1+n)) := by
      have one (x : ℕ) : x.ascFactorial 1 = x := by simp [Nat.ascFactorial]
      simpa only [one_mul, one] using slope_multiplier 1 n
    change (n+1+1+(n+1))*denom (n+1) (n+1) = ((n+1+n)*denom n n)*(4*n+6)
    rw [h0]
    ring

theorem irrational_of_one_above_returns {f : ℕ → ℕ} (hm : Monotone f)
    (bound : ∀ᶠ i in atTop, f i ≤ i+1) (returns : ∃ᶠ i in atTop, i < f i) :
    Irrational (Erdos270.series f) := by
  let denom := (fun (m k : ℕ) => (m+1).ascFactorial k)
  let term := (fun (f : ℕ → ℕ) (i : ℕ) => (((i+2).ascFactorial (f (i+1)) : ℝ)⁻¹))
  rintro ⟨a,ha⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp bound
  let N := ∑ i ∈ range K, denom (i+1) (f (i+1))
  obtain ⟨m,hm0,high⟩ := frequently_atTop.mp returns (N+a.den+3)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  change n+1 < f (n+1) at high
  let D := denom n (n+1)
  have contains : denom n n ∣ D := denom_length_dvd n (Nat.le_succ n)
  have pref (i : ℕ) (hi : i < n) : denom (i+1) (f (i+1)) ∣ D := by
    by_cases h : K ≤ i+1
    · exact (denom_length_dvd _ (hK _ h)).trans (shifted_slope_chain (by omega))
    · have small : denom (i+1) (f (i+1)) ≤ N :=
        single_le_sum (f := fun j => denom (j+1) (f (j+1))) (fun _ _ => Nat.zero_le _)
          (mem_range.mpr (by omega : i<K))
      exact (le_dvd_diagonal (denom_pos _ _) (small.trans (by omega : N ≤ n))).trans contains
  have hd : a.den ∣ D := (le_dvd_diagonal a.den_pos (by omega : a.den≤n)).trans contains
  obtain ⟨sm,upper⟩ := frozen_tail_bound hm D n (n+1) (by omega) (by omega)
  have dp : 0 < D := denom_pos _ _
  have step : D ≤ denom (n+1) (n+1) := denom_mono_base (Nat.le_succ _) _
  have comp : D < (n+1)*denom (n+1) (n+1) :=
    step.trans_lt (by nlinarith [denom_pos (n+1) (n+1)])
  have strict : (D:ℝ)/(n+1:ℕ)*(denom (n+1) (n+1):ℝ)⁻¹ < 1 := by
    rw [←div_eq_mul_inv, div_lt_one (by exact_mod_cast denom_pos _ _),
      div_lt_iff₀ (by positivity), mul_comm]
    exact_mod_cast comp
  have pos : 0 < ∑' j, (D:ℝ)*term f (n+j) := sm.tsum_pos (fun j => by
    positivity) 0 (mul_pos (by exact_mod_cast dp)
        (inv_pos.mpr (by exact_mod_cast denom_pos _ _)))
  obtain ⟨z,hz⟩ := cleared_tail_integer a ha n D hd pref sm
  rw [hz] at pos upper
  have zpos := Int.cast_pos.mp pos
  have zlt : z < 1 := by exact_mod_cast upper.trans_lt strict
  omega


theorem main : H1 → H2 → OMA.R_Erdos270_erdos_270_variants_monotone_R1.H2 := by
  intro envelope residual f hm growth returns _
  rintro ⟨a,ha⟩
  have bound : ∃ A : ℕ, ∀ n : ℕ, f (n+1) ≤ A*(n+1) := by
    refine ⟨a.den+1, envelope f hm a ha (a.den+1) ?_⟩
    exact (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  by_cases large : ∃ᶠ n in atTop, n+1 < f n
  · exact residual f hm growth bound large ⟨a,ha⟩
  · have small : ∀ᶠ n in atTop, f n ≤ n+1 := by
      simpa only [Filter.not_frequently, not_lt] using large
    exact irrational_of_one_above_returns hm small returns ⟨a,ha⟩

end OMA.R_Erdos270_erdos_270_variants_monotone_R1_H2_R2
