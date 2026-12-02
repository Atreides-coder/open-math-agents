import Mathlib
import FormalConjectures.ErdosProblems.«827»

/-! # Twelve points without a rainbow five on the rectangular hyperbola

Checked against Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
The main geometric theorem is `E827.twelve_point_obstruction`.
Theorem `E827.thirteen_le_of_universal` gives the lower bound for any cardinality
having the defining universal property of the planar five-point threshold.
The final theorem is `E827.thirteen_le_n_five : 13 ≤ Erdos827.n 5`.
Run `lake env lean /path/to/TwelvePointObstruction.lean` in the pinned checkout.
-/


namespace E827

/-- Four times the squared circumradius on the rectangular hyperbola, expressed
in the squared parameters of its three points. -/
noncomputable def score (x y z : ℝ) : ℝ :=
  (1 + x * y) * (1 + x * z) * (1 + y * z) / (x * y * z)

end E827

namespace E827

noncomputable section

private def qa (a b : ℝ) := 16 * a * b * (1 + a * b)
private def qb (a b : ℝ) := 495 * a * b - 16 * (1 + a * b) * (a + b)
private def qc (a b : ℝ) := 16 * (1 + a * b)
private def quad (A B C t : ℝ) := A*t^2 - B*t + C
private def Q (a b t : ℝ) := quad (qa a b) (qb a b) (qc a b) t

private def lowerRoot (A B C : ℝ) := (B - Real.sqrt (B^2 - 4*A*C))/(2*A)
private def upperRoot (A B C : ℝ) := (B + Real.sqrt (B^2 - 4*A*C))/(2*A)
private def dRoot (b : ℝ) := lowerRoot (qa (1/2) b) (qb (1/2) b) (qc (1/2) b)
private def fRoot (b : ℝ) := upperRoot (qa 4 b) (qb 4 b) (qc 4 b)

/-- A negative test value separates the two real quadratic roots. -/
private theorem quadratic_roots {A B C t : ℝ} (hA : 0 < A) (ht : quad A B C t < 0) :
    lowerRoot A B C < t ∧ t < upperRoot A B C ∧
    (∀ x, quad A B C x = A * (x - lowerRoot A B C) * (x - upperRoot A B C)) := by
  have hD : 0 ≤ B^2 - 4*A*C := by
    unfold quad at ht
    nlinarith [mul_neg_of_pos_of_neg hA ht, sq_nonneg (2*A*t-B)]
  have hs := Real.sq_sqrt hD
  have hf (x : ℝ) : quad A B C x = A * (x - lowerRoot A B C) * (x - upperRoot A B C) := by
    unfold quad lowerRoot upperRoot
    generalize hv : Real.sqrt (B^2 - 4*A*C) = v at hs ⊢
    field_simp [ne_of_gt hA]
    linear_combination hs
  have ho : lowerRoot A B C ≤ upperRoot A B C := by
    unfold lowerRoot upperRoot
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Real.sqrt_nonneg (B^2 - 4*A*C)]
  rw [hf] at ht
  have hl : lowerRoot A B C < t := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hA.le (sub_nonpos.mpr h))
      (sub_nonpos.mpr (h.trans ho)))) ht
  have hh : t < upperRoot A B C := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hl.le))
      (sub_nonneg.mpr h))) ht
  exact ⟨hl, hh, hf⟩

private theorem lower_bracket {A B C l u : ℝ} (hA : 0 < A) (hlu : l ≤ u)
    (hl : 0 < quad A B C l) (hu : quad A B C u < 0) :
    l ≤ lowerRoot A B C ∧ lowerRoot A B C ≤ u ∧ quad A B C (lowerRoot A B C) = 0 := by
  obtain ⟨hs, ht, hf⟩ := quadratic_roots hA hu
  refine ⟨?_, hs.le, by simp [hf]⟩
  by_contra! hn
  rw [hf] at hl
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hA.le (sub_nonneg.mpr hn.le)) (sub_nonpos.mpr (hlu.trans ht.le)))) hl

private theorem upper_bracket {A B C l u : ℝ} (hA : 0 < A) (hlu : l ≤ u)
    (hl : quad A B C l < 0) (hu : 0 < quad A B C u) :
    l ≤ upperRoot A B C ∧ upperRoot A B C ≤ u ∧ quad A B C (upperRoot A B C) = 0 := by
  obtain ⟨hs, ht, hf⟩ := quadratic_roots hA hl
  refine ⟨ht.le, ?_, by simp [hf]⟩
  by_contra! hn
  rw [hf] at hu
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hA.le (sub_nonneg.mpr (hs.le.trans hlu)))
    (sub_nonpos.mpr hn.le))) hu

/- The next four certificates write each boundary value, up to its sign, in
   the quadratic Bernstein basis on the interval [5/64, 2/25]. All terms
   are nonnegative and the constant remainder is strictly positive. -/
private theorem d_at_low {b : ℝ} (hb : b ∈ Set.Icc (5/64 : ℝ) (2/25)) :
    0 < Q (1/2) b (467/250) := by
  have hl : 0 ≤ b - 5/64 := sub_nonneg.mpr hb.1
  have hu : 0 ≤ 2/25 - b := sub_nonneg.mpr hb.2
  have h : Q (1/2) b (467/250) =
      (1/1000000) + (46432621/225) * (2/25-b)^2 +
      (1168014896/5625) * (2/25-b) * (b-5/64) +
      (184048576/140625) * (b-5/64)^2 := by unfold Q quad qa qb qc; ring
  have hp : 0 < (1/1000000) + (46432621/225) * (2/25-b)^2 +
      (1168014896/5625) * (2/25-b) * (b-5/64) +
      (184048576/140625) * (b-5/64)^2 := by positivity
  linarith only [h, hp]

private theorem d_at_high {b : ℝ} (hb : b ∈ Set.Icc (5/64 : ℝ) (2/25)) :
    Q (1/2) b (1969/1000) < 0 := by
  have hl : 0 ≤ b - 5/64 := sub_nonneg.mpr hb.1
  have hu : 0 ≤ 2/25 - b := sub_nonneg.mpr hb.2
  have h : -Q (1/2) b (1969/1000) =
      (1/1000000) + (5121911/3600) * (2/25-b)^2 +
      (1228148356/5625) * (2/25-b) * (b-5/64) +
      (30499238336/140625) * (b-5/64)^2 := by unfold Q quad qa qb qc; ring
  have hp : 0 < (1/1000000) + (5121911/3600) * (2/25-b)^2 +
      (1228148356/5625) * (2/25-b) * (b-5/64) +
      (30499238336/140625) * (b-5/64)^2 := by positivity
  linarith only [h, hp]

private theorem f_at_low {b : ℝ} (hb : b ∈ Set.Icc (5/64 : ℝ) (2/25)) :
    Q 4 b (10207/1000) < 0 := by
  have hl : 0 ≤ b - 5/64 := sub_nonneg.mpr hb.1
  have hu : 0 ≤ 2/25 - b := sub_nonneg.mpr hb.2
  have h : -Q 4 b (10207/1000) =
      (1/1000000) + (3936356/225) * (2/25-b)^2 +
      (19494226912/5625) * (2/25-b) * (b-5/64) +
      (481053004736/140625) * (b-5/64)^2 := by unfold Q quad qa qb qc; ring
  have hp : 0 < (1/1000000) + (3936356/225) * (2/25-b)^2 +
      (19494226912/5625) * (2/25-b) * (b-5/64) +
      (481053004736/140625) * (b-5/64)^2 := by positivity
  linarith only [h, hp]

private theorem f_at_high {b : ℝ} (hb : b ∈ Set.Icc (5/64 : ℝ) (2/25)) :
    0 < Q 4 b (10387/1000) := by
  have hl : 0 ≤ b - 5/64 := sub_nonneg.mpr hb.1
  have hu : 0 ≤ 2/25 - b := sub_nonneg.mpr hb.2
  have h : Q 4 b (10387/1000) =
      (1/1000000) + (757549916/225) * (2/25-b)^2 +
      (18819725728/5625) * (2/25-b) * (b-5/64) +
      (1001960384/140625) * (b-5/64)^2 := by unfold Q quad qa qb qc; ring
  have hp : 0 < (1/1000000) + (757549916/225) * (2/25-b)^2 +
      (18819725728/5625) * (2/25-b) * (b-5/64) +
      (1001960384/140625) * (b-5/64)^2 := by positivity
  linarith only [h, hp]

private theorem d_bounds {b : ℝ} (hb : b ∈ Set.Icc (5/64 : ℝ) (2/25)) :
    1868/1000 ≤ dRoot b ∧ dRoot b ≤ 1969/1000 ∧ Q (1/2) b (dRoot b) = 0 := by
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  apply lower_bracket
  · unfold qa; positivity
  · norm_num
  · convert d_at_low hb using 1
    norm_num [Q]
  · convert d_at_high hb using 1
    norm_num [Q]

private theorem f_bounds {b : ℝ} (hb : b ∈ Set.Icc (5/64 : ℝ) (2/25)) :
    10207/1000 ≤ fRoot b ∧ fRoot b ≤ 10387/1000 ∧ Q 4 b (fRoot b) = 0 := by
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  apply upper_bracket
  · unfold qa; positivity
  · norm_num
  · convert f_at_low hb using 1
    norm_num [Q]
  · convert f_at_high hb using 1
    norm_num [Q]


private theorem Q_factor (a b t : ℝ) :
    Q a b t = 16*((1+a*b)*(1+a*t)*(1+b*t)) - 495*(a*b*t) := by
  unfold Q quad qa qb qc
  ring

private theorem score_of_Q {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (h : Q a b t = 0) : score a b t = 495/16 := by
  unfold score
  apply (div_eq_iff (by positivity)).2
  rw [Q_factor] at h
  linarith

private def residual (b : ℝ) := Q (1/16) (dRoot b) (fRoot b)

private theorem left_sign : residual (5/64) ≤ 0 := by
  have hd : 1968/1000 ≤ dRoot (5/64) ∧ dRoot (5/64) ≤ 1969/1000 ∧ Q (1/2) (5/64) (dRoot (5/64)) = 0 := by
    apply lower_bracket <;> norm_num [Q, qa, qb, qc, quad]
  have hf : 10207/1000 ≤ fRoot (5/64) ∧ fRoot (5/64) ≤ 10208/1000 ∧ Q 4 (5/64) (fRoot (5/64)) = 0 := by
    apply upper_bracket <;> norm_num [Q, qa, qb, qc, quad]
  obtain ⟨hdl, hdu, _⟩ := hd
  obtain ⟨hfl, hfu, _⟩ := hf
  have hdpos : 0 ≤ dRoot (5/64) := le_trans (by norm_num) hdl
  have hfpos : 0 ≤ fRoot (5/64) := le_trans (by norm_num) hfl
  have hn : (1+1/16*(dRoot (5/64)))*(1+1/16*(fRoot (5/64)))*(1+(dRoot (5/64))*(fRoot (5/64))) ≤ (1+1/16*(1969/1000))*(1+1/16*(10208/1000))*(1+(1969/1000)*(10208/1000)) := by gcongr
  have hm : 1/16*(1968/1000)*(10207/1000) ≤ 1/16*(dRoot (5/64))*(fRoot (5/64)) := by gcongr
  unfold residual
  rw [Q_factor]
  linarith only [hn, hm]

private theorem right_sign : 0 ≤ residual (2/25) := by
  have hd : 1868/1000 ≤ dRoot (2/25) ∧ dRoot (2/25) ≤ 1869/1000 ∧ Q (1/2) (2/25) (dRoot (2/25)) = 0 := by
    apply lower_bracket <;> norm_num [Q, qa, qb, qc, quad]
  have hf : 10386/1000 ≤ fRoot (2/25) ∧ fRoot (2/25) ≤ 10387/1000 ∧ Q 4 (2/25) (fRoot (2/25)) = 0 := by
    apply upper_bracket <;> norm_num [Q, qa, qb, qc, quad]
  obtain ⟨hdl, hdu, _⟩ := hd
  obtain ⟨hfl, hfu, _⟩ := hf
  have hdpos : 0 ≤ dRoot (2/25) := le_trans (by norm_num) hdl
  have hfpos : 0 ≤ fRoot (2/25) := le_trans (by norm_num) hfl
  have hn : (1+1/16*(1868/1000))*(1+1/16*(10386/1000))*(1+(1868/1000)*(10386/1000)) ≤ (1+1/16*(dRoot (2/25)))*(1+1/16*(fRoot (2/25)))*(1+(dRoot (2/25))*(fRoot (2/25))) := by gcongr
  have hm : 1/16*(dRoot (2/25))*(fRoot (2/25)) ≤ 1/16*(1869/1000)*(10387/1000) := by gcongr
  unfold residual
  rw [Q_factor]
  linarith only [hn, hm]


/-- Six squared magnitudes realizing the four equal Pasch circumradii. -/
theorem pasch_exists :
    ∃ b d f : ℝ, 5/64 ≤ b ∧ b ≤ 2/25 ∧ (1868/1000) ≤ d ∧ d ≤ (1969/1000) ∧
    (10207/1000) ≤ f ∧ f ≤ (10387/1000) ∧ score (1/16) d f = 495/16 ∧
    score (1/2) b d = 495/16 ∧ score 4 b f = 495/16 := by
  have hne (b : ℝ) (hb : b ∈ Set.Icc (5/64 : ℝ) (2/25)) : 0 < b :=
    lt_of_lt_of_le (by norm_num) hb.1
  have hc : ContinuousOn residual (Set.Icc (5/64 : ℝ) (2/25)) := by
    intro x hx
    have hxpos : 0 < x := hne x hx
    apply ContinuousAt.continuousWithinAt
    unfold residual Q quad dRoot fRoot lowerRoot upperRoot qa qb qc
    fun_prop (disch := positivity)
  obtain ⟨b, hb, hz⟩ := intermediate_value_Icc (show (5/64 : ℝ) ≤ 2/25 by norm_num) hc
    (show (0 : ℝ) ∈ Set.Icc (residual (5/64)) (residual (2/25)) from ⟨left_sign, right_sign⟩)
  obtain ⟨hdl, hdu, hd⟩ := d_bounds hb
  obtain ⟨hfl, hfu, hf⟩ := f_bounds hb
  have hdpos : 0 < dRoot b := lt_of_lt_of_le (by norm_num) hdl
  have hfpos : 0 < fRoot b := lt_of_lt_of_le (by norm_num) hfl
  exact ⟨b, dRoot b, fRoot b, hb.1, hb.2, hdl, hdu, hfl, hfu,
    score_of_Q (by norm_num) hdpos hfpos hz,
    score_of_Q (by norm_num) (hne b hb) hdpos hd,
    score_of_Q (by norm_num) (hne b hb) hfpos hf⟩

end
end E827

namespace E827

abbrev Triple := Fin 6 × Fin 6 × Fin 6

def line : Fin 4 → Triple := ![(0,2,4),(0,3,5),(1,2,3),(1,4,5)]

def vertices (t : Triple) : Finset (Fin 6) := {t.1,t.2.1,t.2.2}

private theorem cover : ∀ M : Finset (Fin 6), M.card = 5 → ∃ a b : Fin 4,
    vertices (line a) ⊆ M ∧ vertices (line b) ⊆ M ∧ vertices (line a) ≠ vertices (line b) := by
  decide

private theorem line_card : ∀ a : Fin 4, (vertices (line a)).card = 3 := by decide

noncomputable def value (x : Fin 6 → ℝ) (t : Triple) := score (x t.1) (x t.2.1) (x t.2.2)

theorem five_positions {x : Fin 6 → ℝ} (hl : ∀ a : Fin 4, value x (line a) = 495 / 16)
    (m : Fin 5 → Fin 6) : ∃ i j k p q r : Fin 5,
    ({i,j,k} : Finset _).card = 3 ∧ ({p,q,r} : Finset _).card = 3 ∧
    ({i,j,k} : Finset _) ≠ {p,q,r} ∧
    score (x (m i)) (x (m j)) (x (m k)) = score (x (m p)) (x (m q)) (x (m r)) := by
  classical
  by_cases hm : Function.Injective m
  · let M := Finset.univ.image m
    have hM : M.card = 5 := by simp [M, Finset.card_image_of_injective _ hm]
    obtain ⟨a,b,ha,hb,hab⟩ := cover M hM
    let w := Function.invFun m
    have hw {i} (hi : i ∈ M) : m (w i) = i := by
      obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hi
      exact congrArg m (Function.leftInverse_invFun hm j)
    let tri (t : Triple) : Finset (Fin 5) := {w t.1, w t.2.1, w t.2.2}
    have mems (t : Triple) (ht : vertices t ⊆ M) :
        m (w t.1) = t.1 ∧ m (w t.2.1) = t.2.1 ∧ m (w t.2.2) = t.2.2 :=
      ⟨hw (ht (by simp [vertices])),hw (ht (by simp [vertices])),hw (ht (by simp [vertices]))⟩
    have image_tri (t : Triple) (ht : vertices t ⊆ M) : (tri t).image m = vertices t := by
      obtain ⟨h1,h2,h3⟩ := mems t ht
      simp [tri,vertices,h1,h2,h3]
    have card_tri (a : Fin 4) (ha : vertices (line a) ⊆ M) : (tri (line a)).card = 3 := by
      rw [← Finset.card_image_of_injective _ hm, image_tri _ ha, line_card]
    refine ⟨_,_,_,_,_,_,card_tri a ha,card_tri b hb,?_,?_⟩
    · intro he
      apply hab
      rw [← image_tri _ ha, ← image_tri _ hb]
      exact congrArg (Finset.image m) he
    · obtain ⟨h1,h2,h3⟩ := mems _ ha
      obtain ⟨h4,h5,h6⟩ := mems _ hb
      rw [h1,h2,h3,h4,h5,h6]
      exact (hl a).trans (hl b).symm
  · simp only [Function.Injective] at hm
    push Not at hm
    obtain ⟨i,j,hmij,hij⟩ := hm
    have free : ∀ i j : Fin 5, i ≠ j → ∃ k l : Fin 5,
        k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by decide
    obtain ⟨k,l,hkl,hki,hkj,hli,hlj⟩ := free i j hij
    refine ⟨i,k,l,j,k,l,?_,?_,?_,?_⟩
    · simp [hki.symm,hli.symm,hkl]
    · simp [hkj.symm,hlj.symm,hkl]
    · intro hset
      have hmem : i ∈ ({j,k,l} : Finset _) := by rw [← hset]; simp
      simp [hij,hki.symm,hli.symm] at hmem
    · rw [hmij]

end E827

namespace E827

abbrev Label := Fin 6 × Bool

def lower : Fin 6 → ℕ := ![500,625,4000,14944,32000,81656]
def upper : Fin 6 → ℕ := ![500,640,4000,15752,32000,83096]

def Box (x : Fin 6 → ℝ) := ∀ i, (lower i : ℝ) ≤ 8000 * x i ∧ 8000 * x i ≤ upper i

theorem box_pos {x : Fin 6 → ℝ} (h : Box x) (i) : 0 < x i := by
  have hp : ∀ j, 0 < lower j := by decide
  have hr : (0:ℝ) < lower i := by exact_mod_cast hp i
  linarith [(h i).1]

theorem box_inj {x : Fin 6 → ℝ} (h : Box x) : Function.Injective x := by
  have sep : ∀ i j : Fin 6, i < j → upper i < lower j := by decide
  have mono : StrictMono x := by
    intro i j hij
    have hr : (upper i : ℝ) < lower j := by exact_mod_cast sep i j hij
    linarith [(h i).2, (h j).1]
  exact mono.injective

noncomputable def parameter (x : Fin 6 → ℝ) (i : Label) : ℝ :=
  if i.2 then Real.sqrt (x i.1) else -Real.sqrt (x i.1)

theorem parameter_sq {x : Fin 6 → ℝ} (h : Box x) (i : Label) :
    parameter x i ^ 2 = x i.1 := by
  rcases i with ⟨i,s⟩
  cases s <;> simp [parameter, Real.sq_sqrt (box_pos h i).le]

theorem parameter_ne_zero {x : Fin 6 → ℝ} (h : Box x) (i) : parameter x i ≠ 0 := by
  intro hz
  have := parameter_sq h i
  rw [hz] at this
  linarith [box_pos h i.1]

theorem parameter_inj {x : Fin 6 → ℝ} (h : Box x) : Function.Injective (parameter x) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ he
  have hsq := congrArg (fun z : ℝ => z^2) he
  change parameter x (i,s)^2 = parameter x (j,t)^2 at hsq
  simp only [parameter_sq h] at hsq
  obtain rfl : i = j := box_inj h hsq
  have hp := Real.sqrt_pos.2 (box_pos h i)
  cases s <;> cases t <;> simp [parameter] at he ⊢ <;> linarith

private theorem three_signs (i j k : Label) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ (i.1 = j.1 ∧ j.1 = k.1) := by
  rcases i with ⟨i,a⟩; rcases j with ⟨j,b⟩; rcases k with ⟨k,c⟩
  rintro ⟨rfl,rfl⟩
  cases a <;> cases b <;> cases c <;> simp_all

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem product_gap : ∀ i j k l : Fin 6,
    ¬(i=j ∧ j=k) → ¬(i=j ∧ j=l) → ¬(i=k ∧ k=l) → ¬(j=k ∧ k=l) →
    upper i * upper j * upper k * upper l < 8000^4 ∨
    8000^4 < lower i * lower j * lower k * lower l := by decide

theorem four_product_ne {x : Fin 6 → ℝ} (h : Box x) (i j k l : Label)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    parameter x i * parameter x j * parameter x k * parameter x l ≠ 1 := by
  intro he
  have hs := congrArg (fun z : ℝ => z^2) he
  change (_)^2 = (1:ℝ)^2 at hs
  simp only [mul_pow,parameter_sq h,one_pow] at hs
  have hh : (8000*x i.1)*(8000*x j.1)*(8000*x k.1)*(8000*x l.1) = (8000:ℝ)^4 := by
    linear_combination 8000^4 * hs
  have hp (t : Label) : 0 ≤ 8000 * x t.1 := by have := box_pos h t.1; positivity
  have hi := hp i
  have hj := hp j
  have hk := hp k
  have hL := hp l
  rcases product_gap i.1 j.1 k.1 l.1 (three_signs i j k hij hik hjk)
    (three_signs i j l hij hil hjl) (three_signs i k l hik hil hkl)
    (three_signs j k l hjk hjl hkl) with hu | hl
  · have hu' : (upper i.1:ℝ) * upper j.1 * upper k.1 * upper l.1 < (8000:ℝ)^4 := by exact_mod_cast hu
    apply (not_lt_of_ge (hh ▸ (show (8000*x i.1)*(8000*x j.1)*(8000*x k.1)*(8000*x l.1) ≤
        (upper i.1:ℝ)*upper j.1*upper k.1*upper l.1 by
          gcongr <;> exact (h _).2))) hu'
  · have hl' : (8000:ℝ)^4 < (lower i.1:ℝ)*lower j.1*lower k.1*lower l.1 := by exact_mod_cast hl
    apply (not_lt_of_ge (hh ▸ (show (lower i.1:ℝ)*lower j.1*lower k.1*lower l.1 ≤
        (8000*x i.1)*(8000*x j.1)*(8000*x k.1)*(8000*x l.1) by
          gcongr <;> exact (h _).1))) hl'

end E827

/- Euclidean circles and general position on the rectangular hyperbola. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace E827

/-- Point of the rectangular hyperbola for a nonzero parameter. -/
noncomputable def point (t : ℝ) : ℝ² := WithLp.toLp 2 ![t, t⁻¹]

/-- The fourth intersection parameter for the circle through the first three is (abc)⁻¹. -/
private noncomputable def center (a b c : ℝ) : ℝ² :=
  WithLp.toLp 2 ![(a + b + c + (a * b * c)⁻¹) / 2, (a⁻¹ + b⁻¹ + c⁻¹ + a * b * c) / 2]

/-- Closed form for the squared radius of the displayed circle. -/
private noncomputable def radiusSq (a b c : ℝ) : ℝ :=
  ((1 + a ^ 2 * b ^ 2) * (1 + b ^ 2 * c ^ 2) * (1 + c ^ 2 * a ^ 2)) / (4 * (a * b * c) ^ 2)

private theorem dist_sq_coords (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- The three points have the stated squared distance from the explicit center. -/
private theorem dist_sq_center {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {t : ℝ} (ht : t = a ∨ t = b ∨ t = c) :
    dist (point t) (center a b c) ^ 2 = radiusSq a b c := by
  rw [dist_sq_coords]
  rcases ht with rfl | rfl | rfl <;>
    simp [point, center, radiusSq, mul_inv_rev] <;>
    field_simp <;> ring

private theorem center_coord_relation {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hst : s ≠ t)
    {p q : ℝ²} (hp : dist (point s) p ^ 2 = dist (point t) p ^ 2)
    (hq : dist (point s) q ^ 2 = dist (point t) q ^ 2) :
    s * t * (q 0 - p 0) = q 1 - p 1 := by
  simp only [dist_sq_coords] at hp hq
  change (s - p 0) ^ 2 + (s⁻¹ - p 1) ^ 2 = (t - p 0) ^ 2 + (t⁻¹ - p 1) ^ 2 at hp
  change (s - q 0) ^ 2 + (s⁻¹ - q 1) ^ 2 = (t - q 0) ^ 2 + (t⁻¹ - q 1) ^ 2 at hq
  have h : (s - t) * (q 0 - p 0) + (s⁻¹ - t⁻¹) * (q 1 - p 1) = 0 := by
    linear_combination (hp - hq) / 2
  have hscaled : (s - t) * (s * t * (q 0 - p 0) - (q 1 - p 1)) = 0 := calc
    _ = s * t * ((s - t) * (q 0 - p 0) + (s⁻¹ - t⁻¹) * (q 1 - p 1)) := by field_simp; ring
    _ = 0 := by rw [h, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hscaled).resolve_left (sub_ne_zero.mpr hst))

/-- For three distinct parameters, the displayed center is the unique equidistant point. -/
private theorem center_unique {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {q : ℝ²}
    (habq : dist (point a) q = dist (point b) q)
    (hacq : dist (point a) q = dist (point c) q) : q = center a b c := by
  let p := center a b c
  have ha' : dist (point a) p ^ 2 = radiusSq a b c := dist_sq_center ha hb hc (Or.inl rfl)
  have hb' : dist (point b) p ^ 2 = radiusSq a b c := dist_sq_center ha hb hc (Or.inr (Or.inl rfl))
  have hc' : dist (point c) p ^ 2 = radiusSq a b c := dist_sq_center ha hb hc (Or.inr (Or.inr rfl))
  have e₁ := center_coord_relation ha hb hab (ha'.trans hb'.symm) (congrArg (· ^ 2) habq)
  have e₂ := center_coord_relation ha hc hac (ha'.trans hc'.symm) (congrArg (· ^ 2) hacq)
  have h : (a * (b - c)) * (q 0 - p 0) = 0 := by linear_combination e₁ - e₂
  have hx := (mul_eq_zero.mp h).resolve_left (mul_ne_zero ha (sub_ne_zero.mpr hbc))
  have hy : q 1 - p 1 = 0 := by rw [← e₁, hx, mul_zero]
  apply PiLp.ext
  intro i
  fin_cases i
  · exact sub_eq_zero.mp hx
  · exact sub_eq_zero.mp hy

theorem point_injective : Function.Injective point := by
  intro a b h
  exact congrArg (fun p : ℝ² => p 0) h

/-- A line intersects the rectangular hyperbola in at most two points. -/
theorem not_collinear {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬Collinear ℝ ({point a, point b, point c} : Set ℝ²) := by
  intro h
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem
    (show point a ∈ ({point a, point b, point c} : Set ℝ²) by simp)).mp h
  obtain ⟨s, hs⟩ := hv (point b) (by simp)
  obtain ⟨t, ht⟩ := hv (point c) (by simp)
  have hx : b = s * v 0 + a := congrArg (fun p : ℝ² => p 0) hs
  have hy : b⁻¹ = s * v 1 + a⁻¹ := congrArg (fun p : ℝ² => p 1) hs
  have kx : c = t * v 0 + a := congrArg (fun p : ℝ² => p 0) ht
  have ky : c⁻¹ = t * v 1 + a⁻¹ := congrArg (fun p : ℝ² => p 1) ht
  have det : (b - a) * (c⁻¹ - a⁻¹) - (c - a) * (b⁻¹ - a⁻¹) = 0 := by
    rw [show b - a = s * v 0 by linarith, show c - a = t * v 0 by linarith,
      show b⁻¹ - a⁻¹ = s * v 1 by linarith, show c⁻¹ - a⁻¹ = t * v 1 by linarith]
    ring
  have factor : (a-b)*(a-c)*(b-c) = -(a*b*c) *
      ((b-a)*(c⁻¹-a⁻¹) - (c-a)*(b⁻¹-a⁻¹)) := by
    field_simp
    ring
  rw [det, mul_zero] at factor
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))
    (sub_ne_zero.mpr hbc)) factor

/-- Four distinct hyperbola points on a circle have parameter product one. -/
theorem not_cospherical {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hprod : a * b * c * d ≠ 1) :
    ¬Cospherical ({point a, point b, point c, point d} : Set ℝ²) := by
  rintro ⟨q, r, hr⟩
  have h₁ := hr (point a) (by simp)
  have h₂ := hr (point b) (by simp)
  have h₃ := hr (point c) (by simp)
  have h₄ := hr (point d) (by simp)
  have hcent : center a b c = center a b d :=
    (center_unique ha hb hc hab hac hbc (h₁.trans h₂.symm) (h₁.trans h₃.symm)).symm.trans
      (center_unique ha hb hd hab had hbd (h₁.trans h₂.symm) (h₁.trans h₄.symm))
  have hcoord := congrArg (fun p : ℝ² => p 0) hcent
  change (a+b+c+(a*b*c)⁻¹)/2 = (a+b+d+(a*b*d)⁻¹)/2 at hcoord
  have factor : (c-d)*(a*b*c*d-1) = a*b*c*d *
      ((a+b+c+(a*b*c)⁻¹) - (a+b+d+(a*b*d)⁻¹)) := by
    field_simp
    ring
  rw [show (a+b+c+(a*b*c)⁻¹) - (a+b+d+(a*b*d)⁻¹) = 0 by linarith, mul_zero] at factor
  exact (mul_ne_zero (sub_ne_zero.mpr hcd) (sub_ne_zero.mpr hprod)) factor

/-- The explicit circumcircle, in the exact predicate used in Erdős 827. -/
theorem onCircleOfRadius_point {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Erdos827.OnCircleOfRadius {point a, point b, point c}
      (Real.sqrt (score (a^2) (b^2) (c^2)) / 2) := by
  have hscore : 0 ≤ score (a^2) (b^2) (c^2) := by unfold score; positivity
  have hscore' : radiusSq a b c = score (a^2) (b^2) (c^2) / 4 := by
    unfold radiusSq score
    field_simp
  refine ⟨center a b c, ?_⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  have eq : dist p (center a b c) ^ 2 = radiusSq a b c := by
    rcases hp with rfl | rfl | rfl
    · exact dist_sq_center ha hb hc (Or.inl rfl)
    · exact dist_sq_center ha hb hc (Or.inr (Or.inl rfl))
    · exact dist_sq_center ha hb hc (Or.inr (Or.inr rfl))
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [eq, hscore', div_pow, Real.sq_sqrt hscore]
  norm_num

/-- General position for an indexed family of hyperbola points. The condition
on quadruples concerns four different indices; injectivity is unnecessary. -/
theorem inGeneralPosition_range {ι : Type*} (u : ι → ℝ) (hu : ∀ i, u i ≠ 0)
    (hfour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      u i * u j * u k * u l ≠ 1) :
    InGeneralPosition (Set.range (fun i => point (u i))) := by
  constructor
  · rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ z ⟨k, rfl⟩ hxy hyz hxz
    exact not_collinear (hu i) (hu j) (hu k) (fun e => hxy (congrArg _ e))
      (fun e => hxz (congrArg _ e)) (fun e => hyz (congrArg _ e))
  · intro T hT hcard
    obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl⟩ := Set.ncard_eq_four.mp hcard
    obtain ⟨i, rfl⟩ := hT (show x ∈ ({x,y,z,w} : Set ℝ²) by simp)
    obtain ⟨j, rfl⟩ := hT (show y ∈ ({point (u i),y,z,w} : Set ℝ²) by simp)
    obtain ⟨k, rfl⟩ := hT (show z ∈ ({point (u i),point (u j),z,w} : Set ℝ²) by simp)
    obtain ⟨l, rfl⟩ := hT (show w ∈ ({point (u i),point (u j),point (u k),w} : Set ℝ²) by simp)
    apply not_cospherical (hu i) (hu j) (hu k) (hu l)
        (fun e => hxy (congrArg _ e)) (fun e => hxz (congrArg _ e)) (fun e => hxw (congrArg _ e))
        (fun e => hyz (congrArg _ e)) (fun e => hyw (congrArg _ e)) (fun e => hzw (congrArg _ e))
    apply hfour i j k l <;> rintro rfl <;> contradiction

end E827

/- A twelve-point obstruction for the planar Erdős problem 827. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace E827

private theorem exists_box_and_lines :
    ∃ x : Fin 6 → ℝ, Box x ∧ ∀ a : Fin 4, value x (line a) = 495/16 := by
  obtain ⟨b,d,f,hb,hb',hd,hd',hf,hf',hdf,hbd,hbf⟩ := pasch_exists
  let x : Fin 6 → ℝ := ![1/16,b,1/2,d,4,f]
  refine ⟨x, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [x, lower, upper] <;> constructor <;> linarith
  · have s (a b c : ℝ) : score b a c = score a b c := by unfold score; ring
    intro a
    fin_cases a
    · change score (1/16) (1/2) 4 = _
      norm_num [score]
    · simpa [line,value,x] using hdf
    · simpa [line,value,x] using (s (1/2) b d).trans hbd
    · change score b 4 f = _
      exact (s 4 b f).trans hbf

/-- A signed witness. Recording its indexing also gives a sharpness witness
on the positive branch. -/
theorem signed_twelve_witness :
    ∃ (x : Fin 6 → ℝ) (X : Finset ℝ²), Box x ∧
      X = Finset.univ.image (fun i : Label => point (parameter x i)) ∧ X.card = 12 ∧ InGeneralPosition (X : Set ℝ²) ∧
      (∀ p ∈ X, p 0 * p 1 = 1) ∧
      ∀ Y ⊆ X, Y.card = 5 → ¬ Erdos827.HasDistinctCircumradii Y := by
  classical
  obtain ⟨x,hx,hl⟩ := exists_box_and_lines
  let z : Label → ℝ² := fun i => point (parameter x i)
  let X := Finset.univ.image z
  have hinj : Function.Injective z := point_injective.comp (parameter_inj hx)
  refine ⟨x, X, hx, rfl, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    decide
  · have hgp := inGeneralPosition_range (parameter x) (parameter_ne_zero hx) (four_product_ne hx)
    simpa [X,z] using hgp
  · intro p hp
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hp
    change parameter x i * (parameter x i)⁻¹ = 1
    exact mul_inv_cancel₀ (parameter_ne_zero hx i)
  · intro Y hY hc good
    let b := Fintype.equivFinOfCardEq (α := Y) (n := 5) (by simpa using hc)
    let g : Fin 5 ↪ ℝ² := ⟨fun i => (b.symm i).val, Subtype.val_injective.comp b.symm.injective⟩
    have hg (i : Fin 5) : g i ∈ Y := (b.symm i).property
    have hp (i : Fin 5) : ∃ t : Label, z t = g i := by
      obtain ⟨t,-,ht⟩ := Finset.mem_image.mp (hY (hg i))
      exact ⟨t, ht⟩
    choose t ht using hp
    obtain ⟨i,j,k,p,q,r,h1,h2,hd,he⟩ := five_positions hl (fun i => (t i).1)
    have mapped (a b c : Fin 5) : ({a,b,c} : Finset _).map g = {g a,g b,g c} := by simp
    have circle (a b c : Fin 5) : Erdos827.OnCircleOfRadius {g a,g b,g c}
        (Real.sqrt (score (x (t a).1) (x (t b).1) (x (t c).1))/2) := by
      have h := onCircleOfRadius_point (parameter_ne_zero hx (t a))
        (parameter_ne_zero hx (t b)) (parameter_ne_zero hx (t c))
      simpa only [← ht, z, parameter_sq hx] using h
    apply good _ (show ({g i,g j,g k} : Finset _) ⊆ Y by simp [Finset.insert_subset_iff,hg]) _
      (show ({g p,g q,g r} : Finset _) ⊆ Y by simp [Finset.insert_subset_iff,hg])
      (by rwa [← mapped, Finset.card_map]) (by rwa [← mapped, Finset.card_map])
      (fun h => hd (Finset.map_injective g (by simpa [mapped] using h))) _ (circle i j k)
    rw [he]
    exact circle p q r

/-- Twelve points on the rectangular hyperbola in planar general position,
with no five having ten distinct circumradii, in the original problem's definitions. -/
theorem twelve_point_obstruction :
    ∃ X : Finset ℝ², X.card = 12 ∧ InGeneralPosition (X : Set ℝ²) ∧
      (∀ p ∈ X, p 0 * p 1 = 1) ∧
      ∀ Y ⊆ X, Y.card = 5 → ¬ Erdos827.HasDistinctCircumradii Y := by
  obtain ⟨_,X,-,-,hX⟩ := signed_twelve_witness
  exact ⟨X,hX⟩

/-- The six points with positive parameter alone already obstruct a rainbow five. -/
theorem six_positive_obstruction :
    ∃ S : Finset ℝ², S.card = 6 ∧ InGeneralPosition (S : Set ℝ²) ∧
      (∀ p ∈ S, 0 < p 0 ∧ p 0 * p 1 = 1) ∧
      ∀ Y ⊆ S, Y.card = 5 → ¬ Erdos827.HasDistinctCircumradii Y := by
  classical
  obtain ⟨x,X,hx,hX,-,hgp,hconic,hbad⟩ := signed_twelve_witness
  let z (i : Fin 6) := point (parameter x (i,true))
  let S := Finset.univ.image z
  have hSX : S ⊆ X := by
    intro p hp
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hp
    rw [hX]
    exact Finset.mem_image.mpr ⟨(i,true),Finset.mem_univ _,rfl⟩
  have hsub : (S : Set ℝ²) ⊆ X := hSX
  refine ⟨S, ?_, ?_, ?_, fun Y hY => hbad Y (hY.trans hSX)⟩
  · have hi : Function.Injective z := by
      intro a b he
      exact congrArg Prod.fst (parameter_inj hx (point_injective he))
    rw [Finset.card_image_of_injective _ hi]
    decide
  · refine ⟨?_, fun T hT => hgp.2 T (hT.trans hsub)⟩
    intro a ha b hb c hc
    exact hgp.1 (hsub ha) (hsub hb) (hsub hc)
  · intro p hp
    refine ⟨?_,hconic p (hSX hp)⟩
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hp
    change 0 < Real.sqrt (x i)
    exact Real.sqrt_pos.2 (box_pos hx i)

/-- Every cardinality with the universal five-point property is at least thirteen. -/
theorem thirteen_le_of_universal {m : ℕ}
    (hm : ∀ X : Finset ℝ², X.card = m → InGeneralPosition (X : Set ℝ²) →
      ∃ Y ⊆ X, Y.card = 5 ∧ Erdos827.HasDistinctCircumradii Y) : 13 ≤ m := by
  by_contra! hsmall
  obtain ⟨X,hX,hgp,-,hbad⟩ := twelve_point_obstruction
  obtain ⟨S,hSX,hS⟩ := Finset.exists_subset_card_eq (show m ≤ X.card by omega)
  have hsub : (S : Set ℝ²) ⊆ X := hSX
  have hgpS : InGeneralPosition (S : Set ℝ²) := by
    refine ⟨?_, fun T hT => hgp.2 T (hT.trans hsub)⟩
    intro a ha b hb c hc
    exact hgp.1 (hsub ha) (hsub hb) (hsub hc)
  obtain ⟨Y,hYS,hY,hgood⟩ := hm S hS hgpS
  exact hbad Y (hYS.trans hSX) hY hgood

end E827

/- Shorter proof of the Martinez–Roldán-Pensado polynomial bound `n k = O(k^6)` for
Erdős Problem 827: among all `k`-tuples in a general-position set `X` of size `6 k^6`,
for each bad pair of indices or pair of 3-subsets at most `2 |X|^{k-1}` tuples collide,
leaving an injective tuple whose image has all circumradii distinct. -/

/- The supporting lemmas and counting argument are adapted from the merged
Left to Solve proof by Chinhai (commit 835e95d3d1268f8636f1bb1901e6e97f665ea0db,
proofs/Erdos827.erdos_827.variants.martinez_roldan_pensado.lean).
We retain its explicit construction before applying the infimum bound. -/

open Erdos827 EuclideanGeometry Finset

namespace E827.FiniteThreshold

private lemma rad_eq {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  classical
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨a, b, hab, hE⟩ := card_eq_two.mp (show (T.erase x).card = 2 by
    have := card_erase_add_one hx; omega)
  have hT' : insert x {a, b} = T := by rw [← hE, insert_erase hx]
  obtain ⟨c, hc⟩ := hT' ▸ hr
  obtain ⟨d, hd⟩ := hT' ▸ hs
  by_cases hcd : c = d
  · exact (hc x (by simp)).symm.trans (hcd ▸ hd x (by simp))
  · have := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hcd hab
      (hc a (by simp)) (hc b (by simp)) (hc x (by simp))
      (hd a (by simp)) (hd b (by simp)) (hd x (by simp))
    exact False.elim ((notMem_erase x T) (by rw [hE]; rcases this with h | h <;> simp [h]))

private lemma no_three {X E : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²))
    (hEX : E ⊆ X) (hE : E.card = 2) {x y z : ℝ²}
    (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  classical
  have ne_c {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X) (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r) (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw; simp only [mem_coe, mem_insert] at hw
      rcases hw with rfl | rfl | hw; exacts [huX, hvX, hEX hw]
    · rw [Set.ncard_coe_finset, card_insert_of_notMem (by simp [huv, hu]),
        card_insert_of_notMem hv, hE]
    · exact ⟨c, r, fun w hw => by
        simp only [mem_coe, mem_insert] at hw
        rcases hw with rfl | hw
        · exact huc _ (mem_insert_self ..)
        · exact hvc w (mem_insert.mpr hw)⟩
  obtain ⟨c, hc⟩ := h₁; obtain ⟨d, hd⟩ := h₂; obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun h => ne_c hxX hyX hx hy hxy hc (h ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hE
  obtain h | h := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd
    ((dist_comm _ _).trans (hc a (by simp))) ((dist_comm _ _).trans (hd a (by simp)))
    ((dist_comm _ _).trans (he a (by simp))) ((dist_comm _ _).trans (hc b (by simp)))
    ((dist_comm _ _).trans (hd b (by simp))) ((dist_comm _ _).trans (he b (by simp)))
  · exact ne_c hxX hzX hx hz hxz hc (h ▸ he)
  · exact ne_c hyX hzX hy hz hyz hd (h ▸ he)

private lemma two_fiber {X : Type*} [Fintype X] {k : ℕ} (B : Finset (Fin k → X)) (i : Fin k)
    (h : ∀ f ∈ B, ∀ g ∈ B, ∀ t ∈ B,
      (∀ j, j ≠ i → f j = g j) → (∀ j, j ≠ i → f j = t j) →
      f ≠ g → f ≠ t → g ≠ t → False) :
    B.card ≤ 2 * Fintype.card X ^ (k - 1) := by
  classical
  let res (g : Fin k → X) : {j : Fin k // j ≠ i} → X := fun j => g j
  let fib f := B.filter (res · = f)
  calc B.card ≤ (univ.biUnion fib).card :=
        card_le_card fun g hg => mem_biUnion.mpr ⟨res g, mem_univ _, by simp [fib, hg]⟩
    _ ≤ ∑ f, (fib f).card := card_biUnion_le
    _ ≤ ∑ _ : {j : Fin k // j ≠ i} → X, 2 := sum_le_sum fun f _ => by
        by_contra! hc
        obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp hc
        obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
        obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
        obtain ⟨hc1, hc2⟩ := mem_filter.mp hc
        exact h a ha1 b hb1 c hc1
          (fun j hj => congrFun (ha2.trans hb2.symm) ⟨j, hj⟩)
          (fun j hj => congrFun (ha2.trans hc2.symm) ⟨j, hj⟩) hab hac hbc
    _ = 2 * Fintype.card X ^ (k - 1) := by
        simp [Fintype.card_subtype_compl, Nat.mul_comm]

/-- An explicit member of the set whose natural infimum defines the threshold. -/
theorem has_rainbow_of_card {k : ℕ} (hk : 1 ≤ k) (X : Finset ℝ²)
    (hcard : X.card = 6 * k ^ 6) (hgen : InGeneralPosition (X : Set ℝ²)) :
    ∃ Y ⊆ X, Y.card = k ∧ HasDistinctCircumradii Y := by
  classical
  let img (f : Fin k → ↥X) (S : Finset (Fin k)) := S.image fun v => (f v : ℝ²)
  let dup (i j : Fin k) := (univ : Finset (Fin k → ↥X)).filter fun f => i ≠ j ∧ f i = f j
  let rep (T U : Finset (Fin k)) := (univ : Finset (Fin k → ↥X)).filter fun f =>
    Function.Injective f ∧ T ≠ U ∧ ∃ r, OnCircleOfRadius (img f T) r ∧ OnCircleOfRadius (img f U) r
  let ρ := X.card ^ (k - 1)
  have hdup (i j : Fin k) : (dup i j).card ≤ 2 * ρ := by
    dsimp [ρ]; rw [← Fintype.card_coe X]
    refine two_fiber (dup i j) i fun f hf g hg _ _ hfg _ hne _ _ => hne (funext fun x => ?_)
    by_cases hx : x = i
    · subst x
      exact (mem_filter.mp hf).2.2.trans ((hfg j (mem_filter.mp hf).2.1.symm).trans (mem_filter.mp hg).2.2.symm)
    · exact hfg x hx
  have hrep (T U : Finset (Fin k)) (hT : T.card = 3) (hU : U.card = 3) : (rep T U).card ≤ 2 * ρ := by
    by_cases hTU : T = U
    · subst hTU; simp [rep]
    obtain ⟨i, hiT, hiU⟩ := Finset.not_subset.mp fun h => hTU (eq_of_subset_of_card_le h (by omega))
    dsimp [ρ]; rw [← Fintype.card_coe X]
    refine two_fiber (rep T U) i fun f hf g hg t ht hfg hft hnefg hneft hnegt => ?_
    obtain ⟨hfi, _, r, hfr, hfur⟩ := (mem_filter.mp hf).2
    obtain ⟨hgi, _, s, hgs, hgus⟩ := (mem_filter.mp hg).2
    obtain ⟨hti, _, q, htq, htuq⟩ := (mem_filter.mp ht).2
    have inj {a : Fin k → ↥X} (ha : Function.Injective a) : Function.Injective (fun v => (a v : ℝ²)) :=
      fun _ _ h => ha (Subtype.ext h)
    have eqU {a : Fin k → ↥X} (ha : ∀ j, j ≠ i → f j = a j) : img f U = img a U :=
      image_congr fun j hj => congrArg Subtype.val (ha j (ne_of_mem_of_not_mem hj hiU))
    have hUc : (img f U).card = 3 := (card_image_of_injective U (inj hfi)).trans hU
    have hrs := rad_eq hUc hfur ((eqU hfg).symm ▸ hgus)
    have hrq := rad_eq hUc hfur ((eqU hft).symm ▸ htuq)
    subst hrs; subst hrq
    let E := img f (T.erase i)
    have eqE {a : Fin k → ↥X} (ha : ∀ j, j ≠ i → f j = a j) : E = img a (T.erase i) :=
      image_congr fun j hj => congrArg Subtype.val (ha j (mem_erase.mp hj).1)
    have hE : E.card = 2 := by
      have := card_erase_add_one hiT
      rw [show E = img f (T.erase i) from rfl, card_image_of_injective _ (inj hfi)]; omega
    have hEX : E ⊆ X := fun v hv => by obtain ⟨j, _, rfl⟩ := mem_image.mp hv; exact (f j).2
    have hnot {a : Fin k → ↥X} (ha : Function.Injective a) : (a i : ℝ²) ∉ img a (T.erase i) := fun h => by
      obtain ⟨j, hj, hji⟩ := mem_image.mp h; exact (mem_erase.mp hj).1 (inj ha hji)
    have hne {a b : Fin k → ↥X} (he : ∀ j, j ≠ i → a j = b j) (hn : a ≠ b) : (a i : ℝ²) ≠ (b i : ℝ²) :=
      fun hi => hn (funext fun j => if hj : j = i then hj ▸ Subtype.ext hi else he j hj)
    have hins (a : Fin k → ↥X) : insert (a i : ℝ²) (img a (T.erase i)) = img a T := by
      rw [show img a T = (insert i (T.erase i)).image (fun v => (a v : ℝ²)) by rw [insert_erase hiT], image_insert]
    exact no_three hgen.2 hEX hE (f i).2 (g i).2 (t i).2
      (hnot hfi) ((eqE hfg).symm ▸ hnot hgi) ((eqE hft).symm ▸ hnot hti)
      (hne hfg hnefg) (hne hft hneft) (hne (fun j hj => (hfg j hj).symm.trans (hft j hj)) hnegt)
      ((hins f).symm ▸ hfr) ((eqE hfg).symm ▸ (hins g).symm ▸ hgs) ((eqE hft).symm ▸ (hins t).symm ▸ htq)
  let Ts := (univ : Finset (Fin k)).powersetCard 3
  let Bdup := (univ : Finset (Fin k × Fin k)).biUnion fun w => dup w.1 w.2
  let Brep := (Ts ×ˢ Ts).biUnion fun w => rep w.1 w.2
  have hBdup : Bdup.card ≤ k ^ 6 * (2 * ρ) := by
    have h1 : Bdup.card ≤ (k * k) * (2 * ρ) := by
      simpa [Fintype.card_prod] using card_biUnion_le_card_mul (univ : Finset (Fin k × Fin k))
        (fun w => dup w.1 w.2) (2 * ρ) (fun w _ => hdup w.1 w.2)
    have h2 : k * k ≤ k ^ 6 := by rw [← pow_two]; exact Nat.pow_le_pow_right hk (by decide)
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have hBrep : Brep.card ≤ k ^ 6 * (2 * ρ) := by
    have hTs : Ts.card ≤ k ^ 3 := by simpa [Ts, card_powersetCard] using Nat.choose_le_pow k 3
    have hP : (Ts ×ˢ Ts).card ≤ k ^ 6 := by
      rw [card_product, show k ^ 6 = k ^ 3 * k ^ 3 by ring]; exact Nat.mul_le_mul hTs hTs
    exact (card_biUnion_le_card_mul (Ts ×ˢ Ts) _ (2 * ρ) fun w hw => by
      obtain ⟨h1, h2⟩ := mem_product.mp hw
      exact hrep w.1 w.2 (mem_powersetCard.mp h1).2 (mem_powersetCard.mp h2).2).trans
        (Nat.mul_le_mul_right _ hP)
  have hlt : (Bdup ∪ Brep).card < (univ : Finset (Fin k → ↥X)).card := calc
    (Bdup ∪ Brep).card ≤ Bdup.card + Brep.card := card_union_le _ _
    _ ≤ k ^ 6 * (2 * ρ) + k ^ 6 * (2 * ρ) := Nat.add_le_add hBdup hBrep
    _ = 4 * k ^ 6 * ρ := by ring
    _ < X.card * ρ := Nat.mul_lt_mul_of_pos_right (by rw [hcard]; have : 0 < k ^ 6 := Nat.pow_pos hk; omega)
        (by dsimp [ρ]; rw [hcard]; positivity)
    _ = (univ : Finset (Fin k → ↥X)).card := by
        simp only [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ρ, ← pow_succ']
        congr 1; omega
  obtain ⟨f, -, hnot⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hfi : Function.Injective f := fun i j hij => by
    by_contra hne
    exact hnot (mem_union_left _ (mem_biUnion.mpr ⟨(i, j), mem_univ _, mem_filter.mpr ⟨mem_univ _, hne, hij⟩⟩))
  have hinj : Function.Injective fun v => (f v : ℝ²) := fun _ _ h => hfi (Subtype.ext h)
  refine ⟨img f univ, fun p hp => by obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact (f i).2,
    by rw [show img f univ = univ.image _ from rfl, card_image_of_injective _ hinj, card_univ, Fintype.card_fin],
    fun Y hY Z hZ hy hz hyz r hr hs => ?_⟩
  obtain ⟨T, rfl⟩ := subset_univ_image_iff.mp hY
  obtain ⟨U, rfl⟩ := subset_univ_image_iff.mp hZ
  have hcT : T.card = 3 := (card_image_of_injective T hinj).symm.trans hy
  have hcU : U.card = 3 := (card_image_of_injective U hinj).symm.trans hz
  exact hnot (mem_union_right _ (mem_biUnion.mpr ⟨(T, U),
    mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcT⟩, mem_powersetCard.mpr ⟨subset_univ _, hcU⟩⟩,
    mem_filter.mpr ⟨mem_univ _, hfi, fun h => hyz (congrArg (img f) h), r, hr, hs⟩⟩))

end E827.FiniteThreshold

/-- The defining set for the five-point threshold is nonempty. -/
theorem E827.threshold_nonempty :
    {m : ℕ | ∀ X : Finset ℝ², X.card = m → InGeneralPosition (X : Set ℝ²) →
      ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y}.Nonempty :=
  ⟨6 * 5 ^ 6, E827.FiniteThreshold.has_rainbow_of_card (k := 5) (by decide)⟩

/- Lower bound for the five-point threshold in the original planar problem. -/

namespace E827

/-- Twelve points in general position can fail to contain a rainbow five. -/
theorem thirteen_le_n_five : 13 ≤ Erdos827.n 5 := by
  exact thirteen_le_of_universal (Nat.sInf_mem threshold_nonempty)

end E827

#print axioms E827.twelve_point_obstruction
#print axioms E827.thirteen_le_of_universal
#print axioms E827.thirteen_le_n_five
#print axioms E827.six_positive_obstruction
