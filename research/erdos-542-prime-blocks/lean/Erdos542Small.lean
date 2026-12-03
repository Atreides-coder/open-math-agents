import FormalConjectures.ErdosProblems.«542»

/-! Small cases from Left to Solve reduction #117593, adapted there from the work of ivillar and mrnato255.
Source: https://github.com/lefttosolve2/open-math-agents/blob/28c730ff341957a90db41241dfefe144e3590f39/reductions/Erdos542.erdos_542.variants.only_two.R3.lean
Distributed under the repository Apache-2.0 license. -/

open scoped BigOperators

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R3

lemma small_dec : ∀ A ∈ (Finset.Icc 1 11).powerset, 27720 < ∑ a ∈ A, 27720 / a →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ c ∈ A, c < Nat.lcm a b) →
    A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  decide +kernel

lemma dvd_27720 : ∀ a ∈ Finset.Icc 1 11, a ∣ 27720 := by
  decide

/-- The conjecture for `n ≤ 11`. -/
lemma small {n : ℕ} {A : Finset ℕ} (hn : n ≤ 11) (hA : Erdos542.IsLcmFree n A)
    (hsum : 1 < ∑ a ∈ A, (1 : ℝ) / a) : A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  have hsub : A ⊆ Finset.Icc 1 11 := fun a ha => by
    have := Finset.mem_Icc.mp (hA.1 ha)
    exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
  have hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ c ∈ A, c < Nat.lcm a b := by
    intro a ha b hb hab c hc
    have h1 : n < Nat.lcm a b := hA.2 ha hb hab
    have h2 := (Finset.mem_Icc.mp (hA.1 hc)).2
    omega
  have hnat : 27720 < ∑ a ∈ A, 27720 / a := by
    have hterm : ∀ a ∈ A, ((27720 / a : ℕ) : ℝ) = 27720 * ((1 : ℝ) / a) := by
      intro a ha
      have hd := dvd_27720 a (hsub ha)
      have ha0 : (a : ℝ) ≠ 0 := by
        have := (Finset.mem_Icc.mp (hsub ha)).1
        exact_mod_cast (by omega : a ≠ 0)
      rw [Nat.cast_div hd ha0]
      push_cast
      ring
    have hcast : ((∑ a ∈ A, 27720 / a : ℕ) : ℝ) = 27720 * ∑ a ∈ A, (1 : ℝ) / a := by
      rw [Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl hterm
    have hr : (27720 : ℝ) < ((∑ a ∈ A, 27720 / a : ℕ) : ℝ) := by
      rw [hcast]
      linarith
    exact_mod_cast hr
  exact small_dec A (Finset.mem_powerset.mpr hsub) hnat hpair

end OMA.R_Erdos542_erdos_542_variants_only_two_R3
