import Erdos542Uniform
import Erdos542Projection
import Erdos542Small

/-! Quotient structure of divisor blocks and an extremal parity reduction. -/

namespace Erdos542PrimeBlocks

def block (p d : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun a ↦ Nat.lcm a d ≤ p * d)

theorem factorization_of_block_member {p d a : ℕ} {A : Finset ℕ}
    (hd : 0 < d) (hA : Erdos542.IsLcmFree (p * d) A)
    (hn : p * d ∈ A) (ha : a ∈ block p d A) (hne : a ≠ p * d) :
    ∃ k e u : ℕ, 2 ≤ k ∧ k < p ∧ ¬ k ∣ p ∧ 0 < e ∧
      k.Coprime u ∧ a = k * e ∧ d = u * e := by
  obtain ⟨haA, hal⟩ := Finset.mem_filter.mp ha
  have ha0 : 0 < a := (Finset.mem_Icc.mp (hA.1 haA)).1
  let e := a.gcd d
  let k := a / e
  let u := d / e
  have he : 0 < e := Nat.gcd_pos_of_pos_left d ha0
  have hak : k * e = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a d)
  have hdu : u * e = d := Nat.div_mul_cancel (Nat.gcd_dvd_right a d)
  have hcop : k.Coprime u := Nat.coprime_div_gcd_div_gcd (by omega : 0 < a.gcd d)
  have hld : Nat.lcm a d = k * d := by
    calc
      Nat.lcm a d = Nat.lcm (k * e) (u * e) := by rw [hak, hdu]
      _ = (k * u) * e := by rw [Nat.lcm_mul_right, hcop.lcm_eq_mul]
      _ = k * d := by rw [mul_assoc, hdu]
  have hkp : k ≤ p := by
    rw [hld] at hal
    exact Nat.le_of_mul_le_mul_right hal hd
  have hnd : ¬ k ∣ p := by
    intro h
    have hap : a ∣ p * d := (Nat.dvd_lcm_left a d).trans
      (by rw [hld]; exact Nat.mul_dvd_mul_right h d)
    exact (not_lt_of_ge (Nat.lcm_eq_right hap).le) (hA.2 haA hn hne)
  have hk : 0 < k := Nat.pos_of_ne_zero fun hz ↦
    (Nat.ne_of_gt ha0) (by simpa [hz] using hak.symm)
  have hk2 : 2 ≤ k := by
    by_contra! hz
    have hk1 : k = 1 := by omega
    apply hnd
    rw [hk1]
    exact one_dvd _
  have hklt : k < p := lt_of_le_of_ne hkp (fun h ↦ hnd (h ▸ dvd_rfl))
  exact ⟨k, e, u, hk2, hklt, hnd, he, hcop, hak.symm, hdu.symm⟩

theorem exact_multiple_block_exceeds_one {p d K : ℕ} {A : Finset ℕ}
    (hp : 2 ≤ p) (hK : 2 ≤ K) (hd : K ≤ d)
    (hA : Erdos542.IsLcmFree (p * d) A) (hn : p * d ∈ A)
    (hmin : ∀ a ∈ A, K ≤ a)
    (hmass : 1 < ∑ a ∈ A, (1 : ℝ) / a)
    (hleast : ∀ B : Finset ℕ, Erdos542.IsLcmFree (p * d - 1) B →
      (∀ b ∈ B, K ≤ b) → (∑ b ∈ B, (1 : ℝ) / b) ≤ 1)
    (hdiv : ∀ a ∈ block p d A, d ∣ a) :
    let P := (block p d A).image (Erdos542Projection.projection d)
    Erdos542.IsLcmFree p P ∧ p ∈ P ∧ 1 < ∑ k ∈ P, (1 : ℝ) / k := by
  classical
  have hdpos : 0 < d := by omega
  have hdn : d < p * d := by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < p by omega) hdpos
  let C := block p d A
  let f := Erdos542Projection.projection d
  let P := C.image f
  have hC : (1 : ℝ) / d < ∑ a ∈ C, (1 : ℝ) / a := by
    simpa only [C, block, Nat.lcm_comm] using
      Erdos542Uniform.divisor_block_mass hA hn hK hd hdn (dvd_mul_left d p) hmin hmass hleast
  obtain ⟨hinj, hproj⟩ := Erdos542Projection.project hdpos hA
  have hpn : p * d ∈ C := Finset.mem_filter.mpr
    ⟨hn, (Nat.lcm_eq_left (dvd_mul_left d p)).le⟩
  have hscaled : ∀ a ∈ C, (1 : ℝ) / a = (1 / d) * (1 / (f a : ℝ)) := by
    intro a ha
    obtain ⟨t, ht⟩ := hdiv a ha
    have hf : f a = t := by
      dsimp [f, Erdos542Projection.projection]
      rw [Nat.lcm_eq_left (hdiv a ha), ht, Nat.mul_div_cancel_left _ hdpos]
    rw [hf, ht, Nat.cast_mul, one_div_mul_one_div]
  have hs : (∑ a ∈ C, (1 : ℝ) / a) = (1 / d) * ∑ k ∈ P, 1 / (k : ℝ) := by
    change (∑ a ∈ C, (1 : ℝ) / a) = (1 / d) * ∑ k ∈ C.image f, 1 / (k : ℝ)
    rw [Finset.sum_image (s := C) (g := f) (f := fun k : ℕ ↦ (1 : ℝ) / k) hinj,
      Finset.mul_sum]
    exact Finset.sum_congr rfl hscaled
  have positivity_d : (0 : ℝ) < 1 / d := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simpa [P, f, C, block, Nat.mul_div_cancel _ hdpos] using hproj
  · apply Finset.mem_image.mpr
    refine ⟨p * d, hpn, ?_⟩
    simp [Erdos542Projection.projection, Nat.lcm_eq_left (dvd_mul_left d p),
      Nat.mul_div_cancel _ hdpos]
  · rw [hs] at hC
    exact lt_of_mul_lt_mul_left (show (1 / (d : ℝ)) * 1 <
      (1 / d) * ∑ k ∈ P, 1 / (k : ℝ) by simpa using hC) positivity_d.le

theorem odd_block_has_proper_member {p d K : ℕ} {A : Finset ℕ}
    (hp : 2 ≤ p) (hK : 2 ≤ K) (hd : K ≤ d) (hodd : Odd d)
    (hA : Erdos542.IsLcmFree (p * d) A) (hn : p * d ∈ A)
    (hmin : ∀ a ∈ A, K ≤ a)
    (hmass : 1 < ∑ a ∈ A, (1 : ℝ) / a)
    (hleast : ∀ B : Finset ℕ, Erdos542.IsLcmFree (p * d - 1) B →
      (∀ b ∈ B, K ≤ b) → (∑ b ∈ B, (1 : ℝ) / b) ≤ 1)
    (hsmall : ∀ P : Finset ℕ, Erdos542.IsLcmFree p P → p ∈ P →
      (∑ k ∈ P, (1 : ℝ) / k) ≤ 1) :
    ∃ a ∈ block p d A, ∃ k e u : ℕ, 2 ≤ k ∧ k < p ∧ ¬ k ∣ p ∧
      3 ≤ u ∧ k.Coprime u ∧ a = k * e ∧ d = u * e ∧ 3 * a ≤ (p - 1) * d := by
  have hdpos : 0 < d := by omega
  have hbad : ¬ ∀ a ∈ block p d A, d ∣ a := by
    intro hdiv
    obtain ⟨hf, hp', hs⟩ :=
      exact_multiple_block_exceeds_one hp hK hd hA hn hmin hmass hleast hdiv
    exact (not_le_of_gt hs) (hsmall _ hf hp')
  push Not at hbad
  obtain ⟨a, ha, hnd⟩ := hbad
  have hne : a ≠ p * d := fun h ↦ hnd (h ▸ dvd_mul_left d p)
  obtain ⟨k, e, u, hk2, hkp, hknd, he, hcop, ha', hd'⟩ :=
    factorization_of_block_member hdpos hA hn ha hne
  have hu : 3 ≤ u := by
    by_contra! hz
    interval_cases u
    · simp [hd'] at hdpos
    · exact hnd (by simp [ha', hd'])
    · exact (Nat.not_even_iff_odd.mpr hodd) ⟨e, by omega⟩
  refine ⟨a, ha, k, e, u, hk2, hkp, hknd, hu, hcop, ha', hd', ?_⟩
  rw [ha', hd', ← mul_assoc, ← mul_assoc]
  apply Nat.mul_le_mul_right
  simpa [mul_comm] using Nat.mul_le_mul (by omega : k ≤ p - 1) hu

theorem small_projection_exceptions {p : ℕ} {P : Finset ℕ}
    (hp : p ≤ 11) (hP : Erdos542.IsLcmFree p P) (hpP : p ∈ P)
    (hmass : 1 < ∑ k ∈ P, (1 : ℝ) / k) :
    (p = 5 ∧ P = {2, 3, 5}) ∨ (p = 11 ∧ P = {3, 4, 5, 7, 11}) := by
  rcases OMA.R_Erdos542_erdos_542_variants_only_two_R3.small hp hP hmass with h | h
  · have h5 : 5 ∈ P := by simp [h]
    have hlow := (Finset.mem_Icc.mp (hP.1 h5)).2
    rw [h] at hpP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpP
    exact Or.inl ⟨by omega, h⟩
  · have h11 : 11 ∈ P := by simp [h]
    have hlow := (Finset.mem_Icc.mp (hP.1 h11)).2
    exact Or.inr ⟨by omega, h⟩

theorem small_cofactor_at_prime {p d K : ℕ} {A : Finset ℕ}
    (hp : 2 ≤ p) (hp11 : p ≤ 11) (hK : p < K) (hd : K ≤ d) (hprime : d.Prime)
    (hA : Erdos542.IsLcmFree (p * d) A) (hn : p * d ∈ A)
    (hmin : ∀ a ∈ A, K ≤ a)
    (hmass : 1 < ∑ a ∈ A, (1 : ℝ) / a)
    (hleast : ∀ B : Finset ℕ, Erdos542.IsLcmFree (p * d - 1) B →
      (∀ b ∈ B, K ≤ b) → (∑ b ∈ B, (1 : ℝ) / b) ≤ 1) :
    let P := (block p d A).image (Erdos542Projection.projection d)
    (p = 5 ∧ P = {2, 3, 5}) ∨ (p = 11 ∧ P = {3, 4, 5, 7, 11}) := by
  have hdiv : ∀ a ∈ block p d A, d ∣ a := by
    intro a ha
    by_contra h
    obtain ⟨haA, hal⟩ := Finset.mem_filter.mp ha
    have hcop := (hprime.coprime_iff_not_dvd.mpr h).symm
    rw [hcop.lcm_eq_mul] at hal
    have hle := Nat.le_of_mul_le_mul_right hal hprime.pos
    have := hmin a haA
    omega
  obtain ⟨hP, hpP, hmassP⟩ :=
    exact_multiple_block_exceeds_one hp (by omega) hd hA hn hmin hmass hleast hdiv
  exact small_projection_exceptions hp11 hP hpP hmassP

theorem triple_prime_square_anchor {q K : ℕ} {A : Finset ℕ}
    (hK : 3 ≤ K) (hq : q.Prime) (hodd : Odd q) (hd : K ≤ q ^ 2)
    (hA : Erdos542.IsLcmFree (3 * q ^ 2) A) (hn : 3 * q ^ 2 ∈ A)
    (hmin : ∀ a ∈ A, K ≤ a)
    (hmass : 1 < ∑ a ∈ A, (1 : ℝ) / a)
    (hleast : ∀ B : Finset ℕ, Erdos542.IsLcmFree (3 * q ^ 2 - 1) B →
      (∀ b ∈ B, K ≤ b) → (∑ b ∈ B, (1 : ℝ) / b) ≤ 1) :
    2 * q ∈ A := by
  obtain ⟨e, hdiv, hsmall, hmem⟩ := Erdos542Uniform.odd_triple_needs_even_divisor
    (by omega) hd hodd.pow hA hn hmin hmass hleast
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hdiv
  interval_cases j
  · have h := hmin _ hmem
    simp at h
    omega
  · simpa using hmem
  · have hpos : 0 < q ^ 2 := pow_pos hq.pos _
    omega

theorem parity_restricted_maximizer {n K : ℕ} {A : Finset ℕ}
    (_hK : 1 ≤ K) (hA : Erdos542.IsLcmFree n A) (hmin : ∀ a ∈ A, K ≤ a) :
    ∃ B : Finset ℕ, Erdos542.IsLcmFree n B ∧ (∀ b ∈ B, K ≤ b) ∧
      (∀ b, K ≤ b → 2 * b ∈ B → 3 * b ≤ n) ∧
      (∑ a ∈ A, (1 : ℝ) / a) ≤ ∑ b ∈ B, (1 : ℝ) / b := by
  classical
  let S := ((Finset.Icc K n).powerset).filter (Erdos542.IsLcmFree n)
  have hAS : A ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, hA⟩
    exact fun a ha ↦ Finset.mem_Icc.mpr ⟨hmin a ha, (Finset.mem_Icc.mp (hA.1 ha)).2⟩
  obtain ⟨B, hBS, hmax⟩ := S.exists_max_image
    (fun B ↦ ∑ b ∈ B, (1 : ℝ) / b) ⟨A, hAS⟩
  obtain ⟨hBsub, hB⟩ := Finset.mem_filter.mp hBS
  have hminB : ∀ b ∈ B, K ≤ b := fun b hb ↦
    (Finset.mem_Icc.mp (Finset.mem_powerset.mp hBsub hb)).1
  refine ⟨B, hB, hminB, ?_, hmax A hAS⟩
  intro b hKb hb
  by_contra! hbad
  let D := insert b (B.erase (2 * b))
  obtain ⟨hD, hgain⟩ := Erdos542Projection.halve_top hB hb (by omega) hbad
  have hDS : D ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, hD⟩
    intro a ha
    apply Finset.mem_Icc.mpr
    refine ⟨?_, (Finset.mem_Icc.mp (hD.1 ha)).2⟩
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hKb
    · exact hminB a (Finset.mem_of_mem_erase ha)
  have hDmax := hmax D hDS
  have hbR : (0 : ℝ) < ((2 * b : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * b by omega)
  have hp := one_div_pos.mpr hbR
  change (∑ a ∈ B, (1 : ℝ) / a) + 1 / (2 * b : ℕ) = ∑ a ∈ D, (1 : ℝ) / a at hgain
  linarith

theorem cross_prime_block {p q a b : ℕ}
    (hq : q.Prime) (ha : p < a) (hqa : ¬ q ∣ a) (hb : 0 < b) :
    p * q < Nat.lcm a (q * b) := by
  have hcop := (hq.coprime_iff_not_dvd.mpr hqa).symm
  have hdiv : Nat.lcm a q ∣ Nat.lcm a (q * b) :=
    Nat.lcm_dvd (Nat.dvd_lcm_left a (q * b))
      ((dvd_mul_right q b).trans (Nat.dvd_lcm_right a (q * b)))
  have hl := Nat.le_of_dvd (Nat.lcm_pos (by omega) (Nat.mul_pos hq.pos hb)) hdiv
  rw [hcop.lcm_eq_mul] at hl
  exact (Nat.mul_lt_mul_of_pos_right ha hq.pos).trans_le hl

theorem outside_prime_block_unchanged {p q : ℕ} {A : Finset ℕ}
    (hp : 0 < p) (hq : q.Prime)
    (hbound : A ⊆ Finset.Icc (p + 1) (p * q - 1))
    (hout : ∀ a ∈ A, ¬ q ∣ a) :
    Erdos542.IsLcmFree (p * q - 1) A ↔ Erdos542.IsLcmFree (p * q) A := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp (h.1 ha)
      exact Finset.mem_Icc.mpr ⟨ha1, ha2.trans (Nat.sub_le _ _)⟩
    · intro a ha b hb hne
      by_contra! hl
      have hlt := h.2 ha hb hne
      have heq : Nat.lcm a b = p * q := by omega
      have had : a ∣ p * q := heq ▸ Nat.dvd_lcm_left a b
      have hcop := (hq.coprime_iff_not_dvd.mpr (hout a ha)).symm
      have hle := Nat.le_of_dvd hp (hcop.dvd_of_dvd_mul_right had)
      have hgt := (Finset.mem_Icc.mp (hbound ha)).1
      omega
  · intro h
    refine ⟨?_, fun a ha b hb hne ↦ (Nat.sub_le _ _).trans_lt (h.2 ha hb hne)⟩
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp (hbound ha)
    exact Finset.mem_Icc.mpr ⟨by omega, ha2⟩

end Erdos542PrimeBlocks

#print axioms Erdos542PrimeBlocks.factorization_of_block_member
#print axioms Erdos542PrimeBlocks.exact_multiple_block_exceeds_one
#print axioms Erdos542PrimeBlocks.parity_restricted_maximizer
#print axioms Erdos542PrimeBlocks.odd_block_has_proper_member
#print axioms Erdos542PrimeBlocks.small_projection_exceptions
#print axioms Erdos542PrimeBlocks.small_cofactor_at_prime
#print axioms Erdos542PrimeBlocks.triple_prime_square_anchor
#print axioms Erdos542PrimeBlocks.cross_prime_block
#print axioms Erdos542PrimeBlocks.outside_prime_block_unchanged
