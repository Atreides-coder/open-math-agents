import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1_H2_R2

/-! A factorial divisibility chain gives a quantitative bound for every rational value. -/

open Finset Filter OMA.R_Erdos270_erdos_270_variants_monotone_R1_H2_R2
namespace Erdos270SlopeProof

def denom (m k : ℕ) := (m+1).ascFactorial k

noncomputable def term (f : ℕ → ℕ) (i : ℕ) : ℝ := ((denom (i+1) (f (i+1)) : ℕ) : ℝ)⁻¹

lemma slope_chain (A : ℕ) {i n : ℕ} (h : i ≤ n) :
    denom i (A*i) ∣ denom n (A*n) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n _ ih => exact ih.trans ⟨_, slope_multiplier A n⟩

/-- Every rational sum has an explicit linear upper envelope, at every positive index. -/
theorem rational_slope_bound {f : ℕ → ℕ} (hm : Monotone f) (a : ℚ)
    (ha : (a:ℝ)=Erdos270.series f) {A : ℕ} (hA : a.den < A*(A+1).factorial) :
    ∀ n, f (n+1) ≤ A*(n+1) := by
  have Apos : 0 < A := by by_contra! h; simp [show A=0 by omega] at hA
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! high
    let K := A*(n+1)
    let d := denom n (A*n)
    let D := a.den*d
    have kp : 0 < K := Nat.mul_pos Apos (Nat.succ_pos _)
    have Kge : A ≤ K := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have pref (i : ℕ) (hi : i < n) : denom (i+1) (f (i+1)) ∣ D :=
      ((denom_length_dvd _ (ih i hi)).trans (slope_chain A (by omega : i+1 ≤ n))).trans
        (dvd_mul_left _ _)
    obtain ⟨sm,upper⟩ := frozen_tail_bound hm D n K kp high
    have dp : 0 < d := denom_pos _ _
    have cfac : (A+1).factorial ≤ (A+1)*(n+1+A*n).ascFactorial A := by
      rw [Nat.factorial_succ]
      apply Nat.mul_le_mul_left
      have hb := denom_mono_base (show 0 ≤ n+A*n by omega) A
      simpa [denom, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb
    have mult : a.den < K * ((A+1)*(n+1+A*n).ascFactorial A) :=
      hA.trans_le (Nat.mul_le_mul Kge cfac)
    have comp : D < K * denom (n+1) K := by
      have h := Nat.mul_lt_mul_of_pos_right mult dp
      dsimp [D,d,K] at *
      have ratio : denom (n+1) (A*(n+1)) = denom n (A*n) * ((A+1)*(n+1+A*n).ascFactorial A) := slope_multiplier A n
      rw [ratio]
      simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using h
    have strict : (D:ℝ)/K*(denom (n+1) K : ℝ)⁻¹ < 1 := by
      rw [←div_eq_mul_inv, div_lt_one (by exact_mod_cast denom_pos _ _),
        div_lt_iff₀ (by exact_mod_cast kp), mul_comm]
      exact_mod_cast comp
    have Dpos : 0 < D := Nat.mul_pos a.den_pos dp
    have pos : 0 < ∑' j, (D:ℝ)*term f (n+j) := sm.tsum_pos (fun j => by
      positivity) 0 (mul_pos (by exact_mod_cast Dpos)
        (inv_pos.mpr (by exact_mod_cast denom_pos _ _)))
    obtain ⟨z,hz⟩ := cleared_tail_integer a ha n D (dvd_mul_right _ _) pref sm
    change (∑' j, (D:ℝ)*term f (n+j)) = (z:ℝ) at hz
    change (∑' j, (D:ℝ)*term f (n+j)) ≤ (D:ℝ)/K*(denom (n+1) K:ℝ)⁻¹ at upper
    rw [hz] at pos upper
    have zpos := Int.cast_pos.mp pos
    have zlt : z < 1 := by exact_mod_cast upper.trans_lt strict
    omega

end Erdos270SlopeProof

theorem OMA.solution : OMA.R_Erdos270_erdos_270_variants_monotone_R1_H2_R2.H1 := by
  intro f hm a ha A bound
  exact Erdos270SlopeProof.rational_slope_bound hm a ha bound
