import FormalConjectures.ErdosProblems.«542»

/-! Projection onto multiples and threshold descent for Erdős 542. -/

namespace Erdos542Projection

def projection (d a : ℕ) : ℕ := Nat.lcm a d / d

private theorem projection_mul (d a : ℕ) : projection d a * d = Nat.lcm a d :=
  Nat.div_mul_cancel (Nat.dvd_lcm_right a d)

private theorem divides_mul_of_projection_dvd {d a m : ℕ}
    (h : projection d a ∣ m) : a ∣ m * d := by
  obtain ⟨k, rfl⟩ := h
  rw [mul_right_comm, projection_mul]
  exact (Nat.dvd_lcm_left a d).trans (dvd_mul_right _ _)

theorem project {n d : ℕ} {A : Finset ℕ} (hd : 0 < d)
    (hA : Erdos542.IsLcmFree n A) :
    let B := A.filter (fun a => Nat.lcm a d ≤ n)
    Set.InjOn (projection d) (B : Set ℕ) ∧
      Erdos542.IsLcmFree (n / d) (B.image (projection d)) := by
  classical
  dsimp only
  let B := A.filter (fun a => Nat.lcm a d ≤ n)
  have hcollision {a b m : ℕ} (ha : a ∈ B) (hb : b ∈ B)
      (hm : m ≤ n / d) (hmpos : 0 < m)
      (ham : projection d a ∣ m) (hbm : projection d b ∣ m) : a = b := by
    by_contra hne
    have hdvd := Nat.lcm_dvd (divides_mul_of_projection_dvd ham)
      (divides_mul_of_projection_dvd hbm)
    have hle := Nat.le_of_dvd (Nat.mul_pos hmpos hd) hdvd
    have hmul : m * d ≤ n :=
      (Nat.mul_le_mul_right d hm).trans (Nat.div_mul_le_self n d)
    exact (not_le_of_gt (hA.2 (Finset.mem_filter.mp ha).1
      (Finset.mem_filter.mp hb).1 hne)) (hle.trans hmul)
  have hpos {a : ℕ} (ha : a ∈ B) : 0 < projection d a := by
    have ha' : 0 < a := (Finset.mem_Icc.mp (hA.1 (Finset.mem_filter.mp ha).1)).1
    by_contra! h
    have hz : projection d a = 0 := by omega
    have hp := Nat.lcm_pos ha' hd
    rw [← projection_mul, hz] at hp
    simp at hp
  have hproj {a : ℕ} (ha : a ∈ B) : projection d a ≤ n / d :=
    Nat.div_le_div_right (Finset.mem_filter.mp ha).2
  constructor
  · intro a ha b hb heq
    exact hcollision ha hb (hproj hb) (hpos hb) (heq ▸ dvd_rfl) dvd_rfl
  · constructor
    · intro c hc
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_Icc.mpr ⟨hpos ha, hproj ha⟩
    · intro x hx y hy hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      by_contra! h
      have he := hcollision ha hb h (Nat.lcm_pos (hpos ha) (hpos hb))
        (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
      exact hne (congrArg (projection d) he)

theorem halve_top {n b : ℕ} {A : Finset ℕ}
    (hA : Erdos542.IsLcmFree n A) (hb : 2 * b ∈ A)
    (hbpos : 0 < b) (hsmall : n < 3 * b) :
    Erdos542.IsLcmFree n (insert b (A.erase (2 * b))) ∧
      (∑ a ∈ A, (1 : ℝ) / a) + 1 / (2 * b : ℕ) =
        ∑ a ∈ insert b (A.erase (2 * b)), (1 : ℝ) / a := by
  classical
  let B := A.erase (2 * b)
  have hbn := (Finset.mem_Icc.mp (hA.1 hb)).2
  have hcompat {c : ℕ} (hc : c ∈ B) : n < Nat.lcm b c := by
    by_contra! h
    obtain ⟨k, hk⟩ := Nat.dvd_lcm_left b c
    have hcpos : 0 < c := (Finset.mem_Icc.mp (hA.1 (Finset.mem_of_mem_erase hc))).1
    have hlpos := Nat.lcm_pos hbpos hcpos
    have hkpos : 0 < k := by
      by_contra! hz
      have : k = 0 := by omega
      simp [this, hk] at hlpos
    have hkle : k < 3 := by
      by_contra! hge
      have hmul : b * 3 ≤ b * k := Nat.mul_le_mul_left b hge
      omega
    have hdiv : Nat.lcm b c ∣ 2 * b := by
      have hcases : k = 1 ∨ k = 2 := by omega
      rcases hcases with hk' | hk' <;>
        simp [hk, hk', mul_comm, dvd_mul_right]
    have hdiv' := (Nat.dvd_lcm_right b c).trans hdiv
    have hle := Nat.le_of_dvd (by omega : 0 < 2 * b) (Nat.lcm_dvd hdiv' dvd_rfl)
    exact (not_le_of_gt (hA.2 (Finset.mem_of_mem_erase hc) hb
      (Finset.ne_of_mem_erase hc))) (hle.trans hbn)
  have hbnot : b ∉ B := by
    intro h
    have hh := hcompat h
    rw [Nat.lcm_self] at hh
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact Finset.mem_Icc.mpr ⟨hbpos, by omega⟩
    · exact hA.1 (Finset.mem_of_mem_erase hc)
  · intro a ha c hc hne
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact (hne rfl).elim
      · exact hcompat hc
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · simpa [Nat.lcm_comm] using hcompat ha
      · exact hA.2 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hc) hne
  · change (_ + _) = ∑ a ∈ insert b B, (1 : ℝ) / a
    rw [Finset.sum_insert hbnot, ← Finset.sum_erase_add A _ hb]
    have hreal : (b : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp; ring

noncomputable def oddResidual (n a : ℕ) : ℝ :=
  if 2 ∣ a then 0 else if 2 * a ≤ n then 1 / (2 * (a : ℝ)) else 1 / (a : ℝ)

private theorem split_at_two {n a : ℕ} (ha : a ≤ n) (ha0 : 0 < a) :
    (1 : ℝ) / a =
      (if Nat.lcm a 2 ≤ n then 1 / (2 * (projection 2 a : ℝ)) else 0) + oddResidual n a := by
  by_cases h : 2 ∣ a
  · have hl := Nat.lcm_eq_left h
    have hp : 2 * projection 2 a = a := by
      rw [mul_comm, projection_mul, hl]
    have hr : (2 : ℝ) * projection 2 a = a := by exact_mod_cast hp
    simp [oddResidual, h, hl, ha, hr]
  · have ho := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h)
    have hl : Nat.lcm a 2 = 2 * a := by rw [ho.coprime_two_right.lcm_eq_mul, mul_comm]
    have hp : projection 2 a = a := by
      unfold projection
      rw [hl, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    by_cases hle : 2 * a ≤ n
    · simp only [oddResidual, h, hl, hp, hle, if_false, if_true]
      have hra : (a : ℝ) ≠ 0 := by positivity
      field_simp; ring
    · simp [oddResidual, h, hl, hle]

theorem bound_via_odd_family {n : ℕ} {A : Finset ℕ}
    (hA : Erdos542.IsLcmFree n A)
    (hhalf : ∀ B : Finset ℕ, Erdos542.IsLcmFree (n / 2) B →
      (∑ b ∈ B, (1 : ℝ) / b) ≤ 1)
    (hodd : ∀ B : Finset ℕ, Erdos542.IsLcmFree n B → (∀ b ∈ B, ¬ 2 ∣ b) →
      (∑ b ∈ B, oddResidual n b) ≤ 1 / 2) :
    (∑ a ∈ A, (1 : ℝ) / a) ≤ 1 := by
  classical
  let B := A.filter (fun a => Nat.lcm a 2 ≤ n)
  let O := A.filter (fun a => ¬ 2 ∣ a)
  have hproj := project (by decide : 0 < 2) hA
  change Set.InjOn (projection 2) (B : Set ℕ) ∧
    Erdos542.IsLcmFree (n / 2) (B.image (projection 2)) at hproj
  have hBs := hhalf _ hproj.2
  rw [Finset.sum_image hproj.1] at hBs
  have hO : Erdos542.IsLcmFree n O := by
    have hsub : O ⊆ A := Finset.filter_subset _ _
    exact ⟨fun _ h => hA.1 (hsub h), fun _ ha _ hc hn => hA.2 (hsub ha) (hsub hc) hn⟩
  have hOs := hodd _ hO (fun a ha => (Finset.mem_filter.mp ha).2)
  have hsumO : (∑ a ∈ O, oddResidual n a) = ∑ a ∈ A, oddResidual n a := by
    unfold O
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : 2 ∣ a <;> simp [oddResidual, h]
  rw [hsumO] at hOs
  calc
    _ = (∑ a ∈ B, 1 / (2 * (projection 2 a : ℝ))) + ∑ a ∈ A, oddResidual n a := by
      unfold B
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      have hmem := Finset.mem_Icc.mp (hA.1 ha)
      exact split_at_two hmem.2 hmem.1
    _ = (1 / 2 : ℝ) * (∑ a ∈ B, 1 / (projection 2 a : ℝ)) + ∑ a ∈ A, oddResidual n a := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [one_div_mul_one_div]
    _ ≤ 1 := by linarith

end Erdos542Projection

#print axioms Erdos542Projection.project
#print axioms Erdos542Projection.halve_top
#print axioms Erdos542Projection.bound_via_odd_family
