import FormalConjectures.ErdosProblems.«542»

/-! Divisor-block descent for a least threshold with reciprocal mass above one. -/

namespace Erdos542Uniform

private def touching (n d : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun a ↦ Nat.lcm d a ≤ n)

theorem divisor_block_mass {n d K : ℕ} {A : Finset ℕ}
    (hA : Erdos542.IsLcmFree n A) (hn : n ∈ A)
    (hK : 2 ≤ K) (hd : K ≤ d) (hdn : d < n) (hdiv : d ∣ n)
    (hmin : ∀ b ∈ A, K ≤ b)
    (hmass : 1 < ∑ a ∈ A, (1 : ℝ) / a)
    (hleast : ∀ B : Finset ℕ, Erdos542.IsLcmFree (n - 1) B →
      (∀ b ∈ B, K ≤ b) → (∑ b ∈ B, (1 : ℝ) / b) ≤ 1) :
    (1 : ℝ) / d < ∑ a ∈ A.filter (fun a ↦ Nat.lcm d a ≤ n), (1 : ℝ) / a := by
  classical
  let C := touching n d A
  let D := A.filter (fun a ↦ n < Nat.lcm d a)
  have hnC : n ∈ C := Finset.mem_filter.mpr ⟨hn, (Nat.lcm_eq_right hdiv).le⟩
  have hnD : n ∉ D := fun h ↦ (not_lt_of_ge (Finset.mem_filter.mp hnC).2)
    (Finset.mem_filter.mp h).2
  have hdD : d ∉ D := by simp [D, not_lt_of_ge hdn.le]
  let B := insert d D
  have hpos : ∀ b ∈ B, K ≤ b := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hd
    · exact hmin b (Finset.mem_filter.mp hb).1
  have hB : Erdos542.IsLcmFree (n - 1) B := by
    constructor
    · intro b hb
      refine Finset.mem_Icc.mpr ⟨by have := hpos b hb; omega, ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · omega
      · have hbn := (Finset.mem_Icc.mp (hA.1 (Finset.mem_filter.mp hb).1)).2
        have hne : b ≠ n := fun e ↦ hnD (e ▸ hb)
        omega
    · intro b hb c hc hne
      apply lt_of_le_of_lt (Nat.sub_le n 1)
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · exact (hne rfl).elim
        · exact (Finset.mem_filter.mp hc).2
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · rw [Nat.lcm_comm]
          exact (Finset.mem_filter.mp hb).2
        · exact hA.2 (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1 hne
  have hsplit : (∑ a ∈ C, (1 : ℝ) / a) + (∑ a ∈ D, (1 : ℝ) / a) =
      ∑ a ∈ A, (1 : ℝ) / a := by
    simpa only [C, touching, D, not_le] using
      A.sum_filter_add_sum_filter_not (fun a ↦ Nat.lcm d a ≤ n) (fun a ↦ (1 : ℝ) / a)
  have hbmass := hleast B hB hpos
  rw [show B = insert d D from rfl, Finset.sum_insert hdD] at hbmass
  change (1 : ℝ) / d < ∑ a ∈ C, (1 : ℝ) / a
  linarith

theorem odd_triple_needs_even_divisor {d K : ℕ} {A : Finset ℕ}
    (hK : 2 ≤ K) (hd : K ≤ d) (hodd : Odd d)
    (hA : Erdos542.IsLcmFree (3 * d) A) (hn : 3 * d ∈ A)
    (hmin : ∀ b ∈ A, K ≤ b)
    (hmass : 1 < ∑ a ∈ A, (1 : ℝ) / a)
    (hleast : ∀ B : Finset ℕ, Erdos542.IsLcmFree (3 * d - 1) B →
      (∀ b ∈ B, K ≤ b) → (∑ b ∈ B, (1 : ℝ) / b) ≤ 1) :
    ∃ e, e ∣ d ∧ 3 * e ≤ d ∧ 2 * e ∈ A := by
  classical
  have hdpos : 0 < d := by omega
  let C := touching (3 * d) d A
  have hmassC : (1 : ℝ) / d < ∑ a ∈ C, (1 : ℝ) / a :=
    divisor_block_mass hA hn hK hd (by omega) (dvd_mul_left d 3) hmin hmass hleast
  have hnC : 3 * d ∈ C := Finset.mem_filter.mpr
    ⟨hn, (Nat.lcm_eq_right (dvd_mul_left d 3)).le⟩
  have htwo : ∀ b ∈ C, b ≠ 3 * d → Nat.lcm d b = 2 * d := by
    intro b hb hne
    obtain ⟨hbA, hbl⟩ := Finset.mem_filter.mp hb
    have hbpos : 0 < b := (Finset.mem_Icc.mp (hA.1 hbA)).1
    have hpos : 0 < Nat.lcm d b := Nat.lcm_pos (by omega) hbpos
    obtain ⟨k, hk⟩ := Nat.dvd_lcm_left d b
    have hk3 : k ≤ 3 := by
      have h : d * k ≤ d * 3 := by rw [← hk, mul_comm d 3]; exact hbl
      exact Nat.le_of_mul_le_mul_left h (by omega)
    have hk1 : 1 ≤ k := by
      by_contra! h
      interval_cases k
      simp_all
    have hbad : ¬ b ∣ 3 * d := by
      intro h
      exact (not_lt_of_ge (Nat.lcm_eq_right h).le) (hA.2 hbA hn hne)
    interval_cases k
    · exact (hbad (dvd_trans (Nat.dvd_lcm_right d b) (by
        simp [hk, dvd_mul_left]))).elim
    · simpa [mul_comm] using hk
    · exact (hbad (dvd_trans (Nat.dvd_lcm_right d b) (by simp [hk, mul_comm]))).elim
  have hex : ∃ b ∈ C, b ≠ 3 * d := by
    by_contra! h
    have heq : C = {3 * d} := by
      ext b
      exact ⟨fun hb ↦ Finset.mem_singleton.mpr (h b hb),
        fun hb ↦ (Finset.mem_singleton.mp hb).symm ▸ hnC⟩
    rw [heq, Finset.sum_singleton] at hmassC
    have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
    push_cast at hmassC
    have hle := (one_div_le_one_div_of_le hdr (show (d : ℝ) ≤ 3 * d by linarith))
    linarith
  obtain ⟨b, hbC, hbn⟩ := hex
  have hbA := (Finset.mem_filter.mp hbC).1
  have hbD : b ∣ 2 * d := htwo b hbC hbn ▸ Nat.dvd_lcm_right d b
  have heq : C = insert b {3 * d} := by
    ext a
    constructor
    · intro ha
      by_cases han : a = 3 * d
      · simp [han]
      · have had : a ∣ 2 * d := htwo a ha han ▸ Nat.dvd_lcm_right d a
        have haA := (Finset.mem_filter.mp ha).1
        have hab : a = b := by
          by_contra h
          have hl := Nat.le_of_dvd (by omega : 0 < 2 * d) (Nat.lcm_dvd had hbD)
          have hgt := hA.2 haA hbA h
          omega
        simp [hab]
    · intro ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hbC
      · exact (Finset.mem_singleton.mp ha).symm ▸ hnC
  have hbd : ¬ b ∣ d := by
    intro h
    exact (not_lt_of_ge (Nat.lcm_eq_right (h.trans (dvd_mul_left d 3))).le)
      (hA.2 hbA hn hbn)
  have hbe : Even b := by
    by_contra h
    have hbo : Odd b := (Nat.not_even_iff_odd.mp h)
    exact hbd (hbo.coprime_two_right.dvd_of_dvd_mul_left hbD)
  obtain ⟨e, he⟩ := hbe
  have hbe' : b = 2 * e := by omega
  have hed : e ∣ d := by
    rw [hbe'] at hbD
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hbD
  have hne : e ≠ d := by
    intro h
    rw [heq, Finset.sum_insert (by simpa using hbn), Finset.sum_singleton, hbe', h] at hmassC
    push_cast at hmassC
    have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
    field_simp at hmassC
    nlinarith
  obtain ⟨k, hk⟩ := hed
  have hk3 : 3 ≤ k := by
    by_contra! hp
    interval_cases k
    · simp_all
    · exact hne (by simpa using hk.symm)
    · exact (Nat.not_even_iff_odd.mpr hodd) ⟨e, by omega⟩
  refine ⟨e, ⟨k, hk⟩, ?_, hbe' ▸ hbA⟩
  simpa [hk, mul_comm] using Nat.mul_le_mul_left e hk3

private def multiples (n b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (b ∣ ·)

theorem cover_bound {n K : ℕ} {A : Finset ℕ}
    (hA : Erdos542.IsLcmFree n A) (hmin : ∀ b ∈ A, K ≤ b)
    (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m)
    (hcover : ∀ b ∈ Finset.Icc K n,
      (1 : ℝ) / b ≤ ∑ m ∈ multiples n b, w m) :
    ∑ b ∈ A, (1 : ℝ) / b ≤ ∑ m ∈ Finset.Icc 1 n, w m := by
  classical
  have hdisj : (A : Set ℕ).PairwiseDisjoint (multiples n) := by
    intro b hb c hc hne
    apply Finset.disjoint_left.mpr
    intro m hmb hmc
    obtain ⟨hm, hbD⟩ := Finset.mem_filter.mp hmb
    have hcD := (Finset.mem_filter.mp hmc).2
    have hle := Nat.le_of_dvd (Finset.mem_Icc.mp hm).1 (Nat.lcm_dvd hbD hcD)
    exact (not_le_of_gt (hA.2 hb hc hne)) (hle.trans (Finset.mem_Icc.mp hm).2)
  have hsub : A.biUnion (multiples n) ⊆ Finset.Icc 1 n := by
    intro m hm
    obtain ⟨b, _, hmb⟩ := Finset.mem_biUnion.mp hm
    exact (Finset.mem_filter.mp hmb).1
  calc
    ∑ b ∈ A, (1 : ℝ) / b ≤ ∑ b ∈ A, ∑ m ∈ multiples n b, w m := by
      exact Finset.sum_le_sum fun b hb ↦
        hcover b (Finset.mem_Icc.mpr ⟨hmin b hb, (Finset.mem_Icc.mp (hA.1 hb)).2⟩)
    _ = ∑ m ∈ A.biUnion (multiples n), w m := (Finset.sum_biUnion hdisj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ ↦ hw m)

theorem interval_extension {n N K : ℕ} {s : ℝ}
    (hnN : n ≤ N)
    (hbound : ∀ B : Finset ℕ, Erdos542.IsLcmFree n B → (∀ b ∈ B, K ≤ b) →
      ∑ b ∈ B, (1 : ℝ) / b ≤ s)
    (A : Finset ℕ) (hA : Erdos542.IsLcmFree N A) (hmin : ∀ b ∈ A, K ≤ b) :
    ∑ b ∈ A, (1 : ℝ) / b ≤ s + ((N - n : ℕ) : ℝ) / (n + 1 : ℕ) := by
  classical
  let B := A.filter (· ≤ n)
  let C := A.filter (n < ·)
  have hB : Erdos542.IsLcmFree n B := by
    refine ⟨?_, ?_⟩
    · intro b hb
      obtain ⟨hbA, hbn⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA.1 hbA)).1, hbn⟩
    · intro b hb c hc hne
      exact hnN.trans_lt (hA.2 (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1 hne)
  have hC : C ⊆ Finset.Ioc n N := by
    intro b hb
    obtain ⟨hbA, hnb⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_Ioc.mpr ⟨hnb, (Finset.mem_Icc.mp (hA.1 hbA)).2⟩
  have hcard : C.card ≤ N - n := by
    simpa using Finset.card_le_card hC
  have hsplit : (∑ b ∈ A, (1 : ℝ) / b) =
      (∑ b ∈ B, (1 : ℝ) / b) + ∑ b ∈ C, (1 : ℝ) / b := by
    simpa only [B, C, not_le] using
      (Finset.sum_filter_add_sum_filter_not A (· ≤ n) (fun b => (1 : ℝ) / b)).symm
  rw [hsplit]
  apply add_le_add (hbound B hB (fun b hb ↦ hmin b (Finset.mem_filter.mp hb).1))
  calc
    ∑ b ∈ C, (1 : ℝ) / b ≤ ∑ _ ∈ C, (1 : ℝ) / (n + 1 : ℕ) := by
      apply Finset.sum_le_sum
      intro b hb
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (Finset.mem_Ioc.mp (hC hb)).1)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end Erdos542Uniform

#print axioms Erdos542Uniform.divisor_block_mass
#print axioms Erdos542Uniform.odd_triple_needs_even_divisor
#print axioms Erdos542Uniform.cover_bound
#print axioms Erdos542Uniform.interval_extension
