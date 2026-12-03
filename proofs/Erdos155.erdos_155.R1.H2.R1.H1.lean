import OMAReductions.R_Erdos155_erdos_155_R1_H2_R1

/-! Finite interior-gap obstructions for Sidon increments. -/

open Finset

namespace Erdos155Compression

def cut (k t x : ℕ) : ℕ := if x ≤ t then x else x-k

/-- The longer difference crosses the cut, and the shorter difference stays on
one side. The four endpoints may include one shared mark. -/
def Witness (C : Finset ℕ) (k t : ℕ) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, ∃ d ∈ C,
    a<b ∧ c<d ∧ b-a=(d-c)+k ∧ (a≤t ∧ t<b) ∧ ¬(c≤t ∧ t<d)

theorem sidon_iff_posdiff (C : Set ℕ) :
    IsSidon C ↔ ∀ a∈C, ∀ b∈C, ∀ c∈C, ∀ d∈C,
      a<b → c<d → b-a=d-c → a=c ∧ b=d := by
  constructor
  · intro hs a ha b hb c hc d hd hab hcd eq
    rcases hs b hb d hd c hc a ha (by omega) with h | h
    · exact ⟨h.2.symm,h.1⟩
    · omega
  · intro hs a ha b hb c hc d hd he
    rcases lt_trichotomy a b with hh|hh|hh
    · exact Or.inr (hs a ha b hb d hd c hc hh (by omega) (by omega) |>.imp_right Eq.symm)
    · exact Or.inl ⟨hh,by omega⟩
    · have r := hs b hb a ha c hc d hd hh (by omega) (by omega)
      exact Or.inr ⟨r.2,r.1.symm⟩

theorem cut_diff {C : Finset ℕ} {k t : ℕ}
    (hclear : ∀ x ∈ C, t<x → k≤x) {a b : ℕ} (ha : a∈C) (hb : b∈C) (hab : a<b)
    (hmono : StrictMonoOn (cut k t) (C : Set ℕ)) :
    cut k t b - cut k t a + (if a≤t ∧ t<b then k else 0) = b-a := by
  have h1 := hclear a ha
  have h2 := hclear b hb
  have h3 := hmono ha hb hab
  simp only [cut] at h3 ⊢
  split_ifs at * <;> omega

/-- The cut creates a collision precisely when a witness survives. -/
theorem cut_not_sidon_iff {C : Finset ℕ} {k t : ℕ} (hk : 0<k)
    (hs : IsSidon (C : Set ℕ)) (hclear : ∀ x ∈ C, t<x → k≤x)
    (hm : StrictMonoOn (cut k t) (C : Set ℕ)) :
    ¬ IsSidon (↑(C.image (cut k t)) : Set ℕ) ↔ Witness C k t := by
  constructor
  · intro bad
    by_contra hw
    apply bad
    apply (sidon_iff_posdiff _).mpr
    intro a' ha' b' hb' c' hc' d' hd' hab hcd he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ha'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hb'
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hc'
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hd'
    have ab : a < b := (hm.lt_iff_lt ha hb).mp hab
    have cd : c < d := (hm.lt_iff_lt hc hd).mp hcd
    have e1 := cut_diff hclear ha hb ab hm
    have e2 := cut_diff hclear hc hd cd hm
    by_cases h1 : a≤t ∧ t<b <;> by_cases h2 : c≤t ∧ t<d
    · simp only [if_pos h1, if_pos h2] at e1 e2
      obtain ⟨rfl,rfl⟩ := (sidon_iff_posdiff _).mp hs a ha b hb c hc d hd ab cd (by omega)
      exact ⟨rfl,rfl⟩
    · simp only [if_pos h1, if_neg h2] at e1 e2
      exact (hw ⟨a,ha,b,hb,c,hc,d,hd,ab,cd,by omega,h1,h2⟩).elim
    · simp only [if_neg h1, if_pos h2] at e1 e2
      exact (hw ⟨c,hc,d,hd,a,ha,b,hb,cd,ab,by omega,h2,h1⟩).elim
    · simp only [if_neg h1, if_neg h2] at e1 e2
      obtain ⟨rfl,rfl⟩ := (sidon_iff_posdiff _).mp hs a ha b hb c hc d hd ab cd (by omega)
      exact ⟨rfl,rfl⟩
  · rintro ⟨a,ha,b,hb,c,hc,d,hd,ab,cd,diff,h1,h2⟩ hsid
    have e1 := cut_diff hclear ha hb ab hm
    have e2 := cut_diff hclear hc hd cd hm
    simp only [if_pos h1, if_neg h2] at e1 e2
    have err := (sidon_iff_posdiff _).mp hsid _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
      _ (mem_image_of_mem _ hc) _ (mem_image_of_mem _ hd) (hm ha hb ab) (hm hc hd cd) (by omega)
    have eac := hm.injOn ha hc err.1
    have ebd := hm.injOn hb hd err.2
    omega

/-- Every retained subset larger than F(N) has a collision witness at every
cut for which all marked cross-cut gaps strictly exceed k. -/
theorem witness_of_large_subset {N k t : ℕ} {S C : Finset ℕ}
    (hk : 0<k) (hs : IsSidon (S : Set ℕ)) (rangeS : S ⊆ Icc 1 (N+k))
    (hl : ∃ x ∈ S, x≤t) (hr : ∃ y ∈ S, t<y)
    (gap : ∀ x ∈ S, ∀ y ∈ S, x≤t → t<y → x+k<y)
    (hc : C ⊆ S) (large : Erdos155.F N < C.card) : Witness C k t := by
  obtain ⟨l,ls,lt⟩ := hl
  obtain ⟨r,rs,rt⟩ := hr
  have clear (x : ℕ) (hx : x∈S) (ht : t<x) : k≤x := by have := gap l ls x hx lt ht; omega
  have hm : StrictMonoOn (cut k t) (C:Set ℕ) := by
    intro x hx y hy xy
    have h1 := clear x (hc hx)
    have h2 := clear y (hc hy)
    have h3 := gap x (hc hx) y (hc hy)
    unfold cut
    split_ifs <;> omega
  apply (cut_not_sidon_iff hk (Set.IsSidon.subset hs hc) (fun x hx => clear x (hc hx)) hm).mp
  intro good
  have inside : C.image (cut k t) ⊆ Icc 1 N := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    have ll := (mem_Icc.mp (rangeS ls)).1
    have rr := (mem_Icc.mp (rangeS rs)).2
    have hxx := mem_Icc.mp (rangeS (hc hx))
    have h1 := gap x (hc hx) r rs
    have h2 := gap l ls x (hc hx)
    apply mem_Icc.mpr
    unfold cut
    split_ifs <;> omega
  have upper : (C.image (cut k t)).card ≤ Erdos155.F N :=
    le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr inside,good⟩)
  rw [card_image_of_injOn hm.injOn] at upper
  omega

/-- Every single-mark deletion leaves two colliding differences under compression. -/
theorem witness_avoiding {N k t : ℕ} {S : Finset ℕ}
    (hk : 0<k) (hs : IsSidon (S : Set ℕ)) (rangeS : S ⊆ Icc 1 (N+k))
    (hl : ∃ x ∈ S, x≤t) (hr : ∃ y ∈ S, t<y)
    (gap : ∀ x ∈ S, ∀ y ∈ S, x≤t → t<y → x+k<y)
    (large : Erdos155.F N + 1 < S.card) (z : ℕ) : Witness (S.erase z) k t := by
  apply witness_of_large_subset hk hs rangeS hl hr gap (erase_subset _ _)
  have h := pred_card_le_card_erase (s:=S) (a:=z)
  omega

end Erdos155Compression

namespace SidonCutWitness

open Finset

/-- A family of edges, each with at most k vertices, that cannot be hit by r
vertices already has a small finite subfamily with this property. -/
theorem finite_obstruction {α : Type*} [DecidableEq α]
    {k : ℕ} (r : ℕ) (E : Set (Finset α)) (rank : ∀ e ∈ E, e.card ≤ k)
    (avoid : ∀ X : Finset α, X.card ≤ r → ∃ e ∈ E, Disjoint X e) :
    ∃ W : Finset (Finset α), (∀ e ∈ W, e ∈ E) ∧ W.card ≤ ∑ j ∈ range (r+1), k^j ∧
      ∀ X : Finset α, X.card ≤ r → ∃ e ∈ W, Disjoint X e := by
  classical
  induction r generalizing E with
  | zero =>
    obtain ⟨e,he,-⟩ := avoid ∅ (by simp)
    refine ⟨{e},by simpa,by simp,?_⟩
    intro X hX
    have hx : X = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨e,by simp,by simp [hx]⟩
  | succ r ih =>
    obtain ⟨e,he,-⟩ := avoid ∅ (by simp)
    have next (x : α) : ∃ W : Finset (Finset α),
        (∀ a ∈ W, a ∈ E ∧ x ∉ a) ∧ W.card ≤ ∑ j ∈ range (r+1), k^j ∧
        ∀ X : Finset α, X.card ≤ r → ∃ a ∈ W, Disjoint X a := by
      apply ih {a | a ∈ E ∧ x ∉ a} (fun a ha => rank a ha.1)
      intro X hX
      obtain ⟨a,ha,hdis⟩ := avoid (insert x X) ((Finset.card_insert_le _ _).trans (by omega))
      exact ⟨a,⟨ha,fun hx => Finset.disjoint_left.mp hdis (by simp) hx⟩,
        hdis.mono_left (Finset.subset_insert _ _)⟩
    choose W subset size avoids using next
    refine ⟨insert e (e.biUnion W), ?_, ?_, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | hu
      · exact he
      · obtain ⟨x,_,hx⟩ := mem_biUnion.mp hu
        exact (subset x _ hx).1
    · calc
        _ ≤ (e.biUnion W).card + 1 := card_insert_le _ _
        _ ≤ (∑ x ∈ e, (W x).card) + 1 := by
          gcongr
          exact card_biUnion_le
        _ ≤ (∑ _x ∈ e, ∑ j ∈ range (r+1), k^j) + 1 := by
          gcongr with x; exact size x
        _ ≤ k * (∑ j ∈ range (r+1), k^j) + 1 := by
          simp only [sum_const, nsmul_eq_mul]
          gcongr; exact rank _ he
        _ = ∑ j ∈ range (r+1+1), k^j := by
          rw [Finset.sum_range_succ' (fun j : ℕ => k^j) (r+1), Finset.mul_sum]
          simp only [pow_succ', pow_zero]
    · intro X hX
      by_cases h : Disjoint X e
      · exact ⟨e, mem_insert_self _ _, h⟩
      obtain ⟨x,hx,heX⟩ := Finset.not_disjoint_iff.mp h
      obtain ⟨a,ha,hdis⟩ := avoids x (X.erase x) (by rw [card_erase_of_mem hx]; omega)
      refine ⟨a,mem_insert_of_mem (mem_biUnion.mpr ⟨x,heX,ha⟩),?_⟩
      intro s hsX hsa
      have empty : s ⊆ (∅ : Finset α) := by
        intro y hys
        by_cases hy : y = x
        · exact ((subset x a ha).2 (hy ▸ hsa hys)).elim
        · exact (Finset.disjoint_left.mp hdis (mem_erase.mpr ⟨hy,hsX hys⟩) (hsa hys)).elim
      exact empty

end SidonCutWitness

open Finset
namespace Erdos155Compression

/-- One edge is the set of endpoints of two intervals that become equal in length. -/
def collisionEdges (S : Finset ℕ) (k t : ℕ) : Set (Finset ℕ) :=
  {e | ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    a < b ∧ c < d ∧ b-a = d-c+k ∧ (a ≤ t ∧ t < b) ∧ ¬ (c ≤ t ∧ t < d) ∧
    e = {a,b,c,d}}

/-- A jump exceeding r forces a bounded family of colliding intervals at each
interior gap longer than k. Every deletion of at most r points misses some edge
of this same family. For r=1 at most five collisions are needed. -/
theorem collision_certificate {N k t r : ℕ} {S : Finset ℕ}
    (hk : 0<k) (hs : IsSidon (S : Set ℕ)) (rangeS : S ⊆ Icc 1 (N+k))
    (hl : ∃ x ∈ S, x≤t) (hr : ∃ y ∈ S, t<y)
    (gap : ∀ x ∈ S, ∀ y ∈ S, x≤t → t<y → x+k<y)
    (large : Erdos155.F N + r < S.card) :
    ∃ W : Finset (Finset ℕ), (∀ e ∈ W, e ∈ collisionEdges S k t) ∧
      W.card ≤ ∑ j ∈ range (r+1), 4^j ∧
      ∀ X : Finset ℕ, X.card ≤ r → ∃ e ∈ W, Disjoint X e := by
  apply SidonCutWitness.finite_obstruction r
  · intro e he
    obtain ⟨a,_,b,_,c,_,d,_,_,_,_,_,_,rfl⟩ := he
    have ha := card_insert_le a ({b,c,d} : Finset ℕ)
    have hb := card_insert_le b ({c,d} : Finset ℕ)
    have hc := card_insert_le c ({d} : Finset ℕ)
    simp only [card_singleton] at hc
    omega
  · intro X hX
    have nleft : Erdos155.F N < (S \ X).card := by
      have lo : S.card - X.card ≤ (S \ X).card := Finset.le_card_sdiff _ _
      omega
    obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,len,cross,uncross⟩ :=
      witness_of_large_subset hk hs rangeS hl hr gap (Finset.sdiff_subset : S \ X ⊆ S) nleft
    obtain ⟨has,hax⟩ := mem_sdiff.mp ha
    obtain ⟨hbs,hbx⟩ := mem_sdiff.mp hb
    obtain ⟨hcs,hcx⟩ := mem_sdiff.mp hc
    obtain ⟨hds,hdx⟩ := mem_sdiff.mp hd
    refine ⟨{a,b,c,d},⟨a,has,b,hbs,c,hcs,d,hds,hab,hcd,len,cross,uncross,rfl⟩,?_⟩
    rw [Finset.disjoint_left]
    intro x hx he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl <;> contradiction

end Erdos155Compression

theorem OMA.solution : OMA.R_Erdos155_erdos_155_R1_H2_R1.H1 := by
  intro N k t r S hk hs hS hl hr hg big
  exact Erdos155Compression.collision_certificate hk hs hS hl hr hg big
