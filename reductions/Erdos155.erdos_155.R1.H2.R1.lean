import OMAReductions.R_Erdos155_erdos_155_R1

/-! Shortening a Sidon set by sliding its right side across an interior gap.
A positive difference that crosses the cut shrinks by k; all other positive
differences stay fixed. A collision is therefore witnessed by two ordered
intervals of lengths d and d-k, only the longer of which crosses the cut.

A ruler too large for the shorter interval, even after deleting r marks,
has a certificate consisting of at most 1+4+...+4^r such pairs at every
admissible cut. No r marks hit all their endpoint sets. H2 asks only about
rulers carrying these certificates at every admissible gap. For one allowed
deletion, each certificate uses at most five pairs of intervals.
See the end-window criterion in D. Weisenberg's 2025 comment at
https://www.erdosproblems.com/forum/thread/155 and the original question
https://www.erdosproblems.com/155. -/

namespace OMA.R_Erdos155_erdos_155_R1_H2_R1

open Finset Filter

/-- Every gap of a ruler exceeding the shorter extremal cardinality admits
a bounded obstruction to compression after any r deletions. -/
def H1 : Prop := ∀ (N k t r : ℕ) (S : Finset ℕ), 0 < k → IsSidon (S : Set ℕ) →
  S ⊆ Icc 1 (N+k) → (∃ x ∈ S, x ≤ t) → (∃ y ∈ S, t < y) →
    (∀ x ∈ S, ∀ y ∈ S, x ≤ t → t < y → x+k < y) →
    Erdos155.F N + r < S.card →
    ∃ W : Finset (Finset ℕ), (∀ e ∈ W, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a < b ∧ c < d ∧ b-a = d-c+k ∧ (a ≤ t ∧ t < b) ∧ ¬ (c ≤ t ∧ t < d) ∧ e = {a,b,c,d}) ∧
      W.card ≤ ∑ j ∈ range (r+1), 4^j ∧ (∀ X : Finset ℕ, X.card ≤ r → ∃ e ∈ W, Disjoint X e)

/-- Only rulers with a certificate of at most five interval collisions at
every interior gap longer than k require a different shortening argument. -/
def H2 : Prop := ∀ k ≥ 2, ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
  IsSidon (S : Set ℕ) → S ⊆ Icc 1 (N+k) →
  (∀ t : ℕ, (∃ x ∈ S, x ≤ t) → (∃ y ∈ S, t < y) →
    (∀ x ∈ S, ∀ y ∈ S, x ≤ t → t < y → x+k < y) →
    ∃ W : Finset (Finset ℕ), (∀ e ∈ W, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a < b ∧ c < d ∧ b-a = d-c+k ∧ (a ≤ t ∧ t < b) ∧ ¬ (c ≤ t ∧ t < d) ∧ e = {a,b,c,d}) ∧
      W.card ≤ 5 ∧ (∀ X : Finset ℕ, X.card ≤ 1 → ∃ e ∈ W, Disjoint X e)) →
  ∃ B : Finset ℕ, B ⊆ Icc 1 N ∧ IsSidon (B : Set ℕ) ∧ S.card ≤ B.card + 1

theorem main : H1 → H2 → OMA.R_Erdos155_erdos_155_R1.H2 := by
  intro cert obstructed k hk
  filter_upwards [obstructed k hk] with N residual
  apply Finset.sup_le
  intro S hS
  obtain ⟨inc,hs⟩ := mem_filter.mp hS
  have bound := mem_powerset.mp inc
  by_contra! large
  have certificates := fun (t : ℕ) (hl : ∃ x ∈ S, x ≤ t)
      (hr : ∃ y ∈ S, t < y)
      (hg : ∀ x ∈ S, ∀ y ∈ S, x ≤ t → t < y → x+k < y) =>
    cert N k t 1 S (by omega) hs bound hl hr hg large
  obtain ⟨B,hB,hSid,hcard⟩ := residual S hs bound (by
    intro t left right gap
    obtain ⟨W,hW,small,dis⟩ := certificates t left right gap
    exact ⟨W,hW,by norm_num [Finset.sum_range_succ] at small ⊢; exact small,dis⟩)
  have hF : B.card ≤ Erdos155.F N := Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB,hSid⟩)
  omega

end OMA.R_Erdos155_erdos_155_R1_H2_R1
