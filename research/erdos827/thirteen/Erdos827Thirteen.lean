import E827UpperOrderGlobalReal
import HardGeometric34293612544
import HardGeometric34327166976
import HardGeometric34327199744
import HardGeometric34343976960
import HardGeometric34352390144
import Erdos827HyperbolaSimilarity
import Erdos827TwelvePlane

/-! # The sharp thirteen-point threshold on a rectangular hyperbola

The first theorem closes the seven-parameter selection problem. The next two
state the result for points of the Euclidean plane, for xy=1 and for every
affine similarity image of it. The existing twelve-point obstruction then
establishes sharpness. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace E827

open E827Hard E827Upper.Ordinary

set_option maxHeartbeats 3000000 in
private theorem exceptional_cases {m : ℕ} (h : m ∈ hardMasks) : ChamberGood m := by
  obtain ⟨r₀,r₁,r₂,r₃,-⟩ := hard_mirrors
  have r₄ : Mirrored 34327200256 34352390144 := by unfold Mirrored; decide
  simp only [hardMasks,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h <;> subst m
  · exact M34293612544.chamber_good
  · exact M34327166976.chamber_good
  · exact M34327199744.chamber_good
  · exact M34343976960.chamber_good
  · exact M34352390144.chamber_good
  · exact good_of_mirrored r₄ M34352390144.chamber_good
  · exact good_of_mirrored r₃ M34343976960.chamber_good
  · exact good_of_mirrored r₂ M34327199744.chamber_good
  · exact good_of_mirrored r₁ M34327166976.chamber_good
  · exact good_of_mirrored r₀ M34293612544.chamber_good

theorem seven_score_selection : SevenScoreSelection := by
  intro x hp ord gp
  by_contra bad
  obtain ⟨m,hm,hx⟩ := hard_of_no_selection x hp ord gp bad
  exact bad (exceptional_cases hm x hp ord hx)

/-- Every thirteen or more points in general position on xy=1 contain a
five-subset whose ten triangle circumradii are pairwise different. -/
theorem thirteen_on_rectangular_hyperbola {S : Finset ℝ²} (hn : 13 ≤ S.card)
    (hg : InGeneralPosition (S : Set ℝ²)) (hc : ∀ p ∈ S, p 0 * p 1 = 1) :
    ∃ T ⊆ S, T.card = 5 ∧ Erdos827.HasDistinctCircumradii T :=
  good_five_on_hyperbola_of_seven seven_score_selection hn hg hc

/-- The same conclusion on any translated, rotated, reflected or uniformly
scaled copy of xy=1. The similarity is represented by its affine isomorphism
and its positive distance scale. -/
theorem thirteen_on_similar_hyperbola (f : ℝ² ≃ᵃ[ℝ] ℝ²) {k : ℝ} (hk : 0 < k)
    (hd : ∀ a b : ℝ², dist (f a) (f b) = k * dist a b)
    {S : Finset ℝ²} (hn : 13 ≤ S.card) (hg : InGeneralPosition (S : Set ℝ²))
    (hc : ∀ p ∈ S, (f.symm p) 0 * (f.symm p) 1 = 1) :
    ∃ T ⊆ S, T.card = 5 ∧ Erdos827.HasDistinctCircumradii T :=
  good_five_on_similar_hyperbola_of_seven seven_score_selection f hk hd hn hg hc

/-- Thirteen is the least guarantee size for the rectangular hyperbola. -/
theorem rectangular_hyperbola_sharp : IsLeast
    {m : ℕ | ∀ S : Finset ℝ², S.card = m → InGeneralPosition (S : Set ℝ²) →
      (∀ p ∈ S, p 0 * p 1 = 1) → ∃ T ⊆ S, T.card = 5 ∧ Erdos827.HasDistinctCircumradii T} 13 := by
  constructor
  · intro S hS hg hc
    exact thirteen_on_rectangular_hyperbola hS.ge hg hc
  · intro m h
    by_contra! hsmall
    obtain ⟨X,hX,hgp,hxy,hbad⟩ := twelve_point_obstruction
    obtain ⟨S,hSX,hS⟩ := Finset.exists_subset_card_eq (show m ≤ X.card by omega)
    have hsub : (S : Set ℝ²) ⊆ X := hSX
    have hgpS : InGeneralPosition (S : Set ℝ²) := by
      refine ⟨?_, fun T hT => hgp.2 T (hT.trans hsub)⟩
      intro a ha b hb c hc
      exact hgp.1 (hsub ha) (hsub hb) (hsub hc)
    obtain ⟨Y,hYS,hY,hy⟩ := h S hS hgpS (fun p hp => hxy p (hSX hp))
    exact hbad Y (hYS.trans hSX) hY hy

end E827

#print axioms E827.seven_score_selection
#print axioms E827.thirteen_on_rectangular_hyperbola
#print axioms E827.thirteen_on_similar_hyperbola
#print axioms E827.rectangular_hyperbola_sharp
