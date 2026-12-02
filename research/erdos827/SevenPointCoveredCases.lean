import Mathlib
import FormalConjectures.ErdosProblems.«827»

/-! # Seven points on one branch of the rectangular hyperbola

For 100 of the 352 candidate four-product sign patterns, a seven-point set on
one branch in general position contains five points with ten distinct
circumradii. The underlying patterns and their count are defined below. The general
thirteen-point upper bound is provided only as an implication from SevenScoreSelection.
Use the pinned Formal Conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
and run lake env lean on this file. -/


section
namespace E827

/-- Four times the squared circumradius on the rectangular hyperbola, expressed
in the squared parameters of its three points. -/
noncomputable def score (x y z : ℝ) : ℝ :=
  (1 + x * y) * (1 + x * z) * (1 + y * z) / (x * y * z)

end E827
end

section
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
end

section
/- Convert an injective list of ten triangle scores into the corresponding
geometric rainbow property in the original Erdős 827 definitions. -/

open EuclideanGeometry Erdos827 Finset

namespace E827

/-- A planar triple cannot lie on circles of two different radii.
This fixed-chord argument is from Chinhai's merged Left to Solve proof,
commit 835e95d3d1268f8636f1bb1901e6e97f665ea0db. -/
theorem onCircleOfRadius_unique {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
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

/-- Sorted triples of five indices, in lexicographic order. -/
def fiveScoreTriples : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4), (0,3,4),
   (1,2,3), (1,2,4), (1,3,4), (2,3,4)]

/-- All triangle scores in terms of the five squared parameters. -/
noncomputable def fiveScores (x : Fin 5 → ℝ) : List ℝ :=
  fiveScoreTriples.map fun q => score (x q.1) (x q.2.1) (x q.2.2)

private def indexSet (q : Fin 5 × Fin 5 × Fin 5) : Finset (Fin 5) := {q.1,q.2.1,q.2.2}

private theorem triples_cover : (univ : Finset (Fin 5)).powersetCard 3 =
    (fiveScoreTriples.map indexSet).toFinset := by decide

/-- Pairwise distinct scores of the ten triples imply pairwise distinct
circumradii of the five Euclidean points. -/
theorem hasDistinctCircumradii_of_fiveScores (u : Fin 5 → ℝ) (hu : ∀ i, u i ≠ 0)
    (hinj : Function.Injective u) (h : (fiveScores (fun i => (u i)^2)).Nodup) :
    HasDistinctCircumradii (univ.image (fun i => point (u i))) := by
  classical
  let p : Fin 5 → ℝ² := fun i => point (u i)
  let value (q : Fin 5 × Fin 5 × Fin 5) := score ((u q.1)^2) ((u q.2.1)^2) ((u q.2.2)^2)
  have hp : Function.Injective p := point_injective.comp hinj
  have scores_same := (List.nodup_map_iff_inj_on (f := value)
    (show fiveScoreTriples.Nodup by decide)).mp h
  have cover (T : Finset ℝ²) (hT : T ⊆ univ.image p) (hc : T.card = 3) :
      ∃ q ∈ fiveScoreTriples, (indexSet q).image p = T := by
    obtain ⟨I,rfl⟩ := subset_univ_image_iff.mp hT
    have hm : I ∈ (univ : Finset (Fin 5)).powersetCard 3 :=
      mem_powersetCard.mpr ⟨subset_univ _, (card_image_of_injective I hp).symm.trans hc⟩
    rw [triples_cover] at hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact ⟨q,hq,rfl⟩
  have circle (q : Fin 5 × Fin 5 × Fin 5) :
      OnCircleOfRadius ((indexSet q).image p) (Real.sqrt (value q) / 2) := by
    simpa [indexSet, p, value] using onCircleOfRadius_point (hu q.1) (hu q.2.1) (hu q.2.2)
  have nonneg (q : Fin 5 × Fin 5 × Fin 5) : 0 ≤ value q := by
    dsimp [value, score]
    positivity
  intro T hT U hU h3 h3' hne r hr hs
  obtain ⟨i,hi,rfl⟩ := cover T hT h3
  obtain ⟨j,hj,rfl⟩ := cover U hU h3'
  have hri := onCircleOfRadius_unique h3 hr (circle i)
  have hrj := onCircleOfRadius_unique h3' hs (circle j)
  have hsqrt : Real.sqrt (value i) = Real.sqrt (value j) := by linarith
  have he := (Real.sqrt_inj (nonneg i) (nonneg j)).mp hsqrt
  exact hne (congrArg (fun q => (indexSet q).image p) (scores_same i hi j hj he))

end E827
end

section
/- From thirteen points on the rectangular hyperbola to seven admissible
same-branch parameters for the upper-bound problem. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace E827

private theorem equal_distance_of_product {x y u v : ℝ}
    (hprod : x * y * u * v = 1) (q : ℝ²)
    (h₁ : q 0 = (x+y+u+v)/2) (h₂ : q 1 = (x⁻¹+y⁻¹+u⁻¹+v⁻¹)/2) :
    dist (point x) q = dist (point y) q := by
  have hx : x ≠ 0 := by rintro rfl; simp at hprod
  have hy : y ≠ 0 := by rintro rfl; simp at hprod
  have hu : u ≠ 0 := by rintro rfl; simp at hprod
  have hv : v = 1/(x*y*u) :=
    (eq_div_iff (mul_ne_zero (mul_ne_zero hx hy) hu)).2 (by rw [mul_comm]; exact hprod)
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  change (x - q 0)^2 + (x⁻¹ - q 1)^2 = (y - q 0)^2 + (y⁻¹ - q 1)^2
  rw [h₁, h₂, hv]
  field_simp
  ring

/-- A fourth point whose parameter completes product one is on the same
circle. The midpoint sums give its center even when parameters repeat. -/
theorem cospherical_of_product_one {a b c d : ℝ} (h : a*b*c*d = 1) :
    Cospherical ({point a, point b, point c, point d} : Set ℝ²) := by
  let q : ℝ² := WithLp.toLp 2 ![(a+b+c+d)/2, (a⁻¹+b⁻¹+c⁻¹+d⁻¹)/2]
  have hb : dist (point b) q = dist (point a) q := by
    apply equal_distance_of_product (x := b) (y := a) (u := c) (v := d)
    · simpa only [mul_comm a b] using h
    · change (a+b+c+d)/2 = _; ring
    · change (a⁻¹+b⁻¹+c⁻¹+d⁻¹)/2 = _; ring
  have hc : dist (point c) q = dist (point a) q := by
    apply equal_distance_of_product (x := c) (y := a) (u := b) (v := d)
    · calc c*a*b*d = a*b*c*d := by ring
           _ = 1 := h
    · change (a+b+c+d)/2 = _; ring
    · change (a⁻¹+b⁻¹+c⁻¹+d⁻¹)/2 = _; ring
  have hd : dist (point d) q = dist (point a) q := by
    apply equal_distance_of_product (x := d) (y := a) (u := b) (v := c)
    · calc d*a*b*c = a*b*c*d := by ring
           _ = 1 := h
    · change (a+b+c+d)/2 = _; ring
    · change (a⁻¹+b⁻¹+c⁻¹+d⁻¹)/2 = _; ring
  refine ⟨q, dist (point a) q, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rfl
  · exact hb
  · exact hc
  · exact hd

/-- General position excludes unit product of squared parameters whenever
the signed product is positive. In particular this applies on either branch. -/
theorem four_square_product_ne_one {S : Set ℝ²} (hg : InGeneralPosition S)
    {a b c d : ℝ} (ha : point a ∈ S) (hb : point b ∈ S)
    (hc : point c ∈ S) (hd : point d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hpos : 0 < a*b*c*d) : a^2*b^2*c^2*d^2 ≠ 1 := by
  intro h
  have hs : (a*b*c*d)^2 = (1 : ℝ)^2 := by nlinarith only [h]
  have hcircle := cospherical_of_product_one ((sq_eq_sq₀ hpos.le zero_le_one).mp hs)
  apply hg.2 {point a, point b, point c, point d} _ _ hcircle
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · apply Set.ncard_eq_four.mpr
    exact ⟨point a, point b, point c, point d, fun e => hab (point_injective e),
      fun e => hac (point_injective e), fun e => had (point_injective e),
      fun e => hbc (point_injective e), fun e => hbd (point_injective e),
      fun e => hcd (point_injective e), rfl⟩

/-- Select seven distinct parameters from one branch of any thirteen. -/
theorem exists_seven_same_sign {s : Finset ℝ} (hn : 13 ≤ s.card) (hnz : ∀ x ∈ s, x ≠ 0) :
    ∃ t ⊆ s, t.card = 7 ∧ ((∀ x ∈ t, 0 < x) ∨ (∀ x ∈ t, x < 0)) := by
  classical
  have hc := Finset.card_filter_add_card_filter_not (s := s) (fun x : ℝ => 0 < x)
  by_cases hp : 7 ≤ (s.filter (fun x : ℝ => 0 < x)).card
  · obtain ⟨t, ht, he⟩ := Finset.exists_subset_card_eq hp
    exact ⟨t, ht.trans (Finset.filter_subset _ _), he, Or.inl
      (fun x hx => (Finset.mem_filter.mp (ht hx)).2)⟩
  · have hn' : 7 ≤ (s.filter (fun x : ℝ => ¬0 < x)).card := by omega
    obtain ⟨t, ht, he⟩ := Finset.exists_subset_card_eq hn'
    refine ⟨t, ht.trans (Finset.filter_subset _ _), he, Or.inr ?_⟩
    intro x hx
    obtain ⟨hxs, hle⟩ := Finset.mem_filter.mp (ht hx)
    exact lt_of_le_of_ne (le_of_not_gt hle) (hnz x hxs)

/-- The logarithmic order model needs distinct logarithms and every four-term
sum nonzero. Both hypotheses follow on the selected seven parameters. -/
theorem exists_seven_log_admissible {s : Finset ℝ} (hn : 13 ≤ s.card)
    (hnz : ∀ x ∈ s, x ≠ 0) {S : Set ℝ²} (hg : InGeneralPosition S)
    (hS : ∀ x ∈ s, point x ∈ S) :
    ∃ t ⊆ s, t.card = 7 ∧ Set.InjOn (fun x : ℝ => Real.log (x^2)) (↑t : Set ℝ) ∧
      ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, ∀ d ∈ t, a ≠ b → a ≠ c → a ≠ d →
        b ≠ c → b ≠ d → c ≠ d →
        Real.log (a^2) + Real.log (b^2) + Real.log (c^2) + Real.log (d^2) ≠ 0 := by
  obtain ⟨t, ht, hc, hsign⟩ := exists_seven_same_sign hn hnz
  have nz (a : ℝ) (ha : a ∈ t) : a ≠ 0 := hnz a (ht ha)
  have hp (a : ℝ) (ha : a ∈ t) : 0 < a^2 := sq_pos_of_ne_zero (nz a ha)
  refine ⟨t, ht, hc, ?_, ?_⟩
  · intro a ha b hb hlog
    have he := Real.log_injOn_pos (hp a ha) (hp b hb) hlog
    rcases hsign with h | h
    · exact (sq_eq_sq₀ (h a ha).le (h b hb).le).mp he
    · have hab := (sq_eq_sq_iff_abs_eq_abs a b).mp he
      simpa [abs_of_neg (h a ha), abs_of_neg (h b hb)] using hab
  · intro a ha b hb c hc d hd hab hac had hbc hbd hcd hlog
    have hpos : 0 < a*b*c*d := by
      rcases hsign with h | h
      · exact mul_pos (mul_pos (mul_pos (h a ha) (h b hb)) (h c hc)) (h d hd)
      · rw [mul_assoc (a*b)]
        exact mul_pos (mul_pos_of_neg_of_neg (h a ha) (h b hb))
          (mul_pos_of_neg_of_neg (h c hc) (h d hd))
    apply four_square_product_ne_one hg (hS a (ht ha)) (hS b (ht hb))
      (hS c (ht hc)) (hS d (ht hd)) hab hac had hbc hbd hcd hpos
    apply Real.eq_one_of_pos_of_log_eq_zero (by positivity [hp a ha, hp b hb, hp c hc, hp d hd])
    rw [Real.log_mul (by positivity [hp a ha, hp b hb, hp c hc]) (hp d hd).ne',
      Real.log_mul (by positivity [hp a ha, hp b hb]) (hp c hc).ne',
      Real.log_mul (hp a ha).ne' (hp b hb).ne']
    exact hlog

end E827
end

section
/- Conditional upper bound on the rectangular hyperbola. All the geometry
is discharged here. The remaining statement is a selection problem on seven
ordered positive reals, stated explicitly as `SevenScoreSelection`. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace E827

/-- The unresolved seven-parameter selection statement used by the reduction. -/
def SevenScoreSelection : Prop :=
  ∀ x : Fin 7 → ℝ, (∀ i, 0 < x i) → StrictMono x →
    (∀ i j k l, i < j → j < k → k < l →
      Real.log (x i) + Real.log (x j) + Real.log (x k) + Real.log (x l) ≠ 0) →
    ∃ e : Fin 5 ↪o Fin 7, (fiveScores (fun i => x (e i))).Nodup

/-- Sort the squared magnitudes of the seven admissible parameters while
retaining the signed parameters belonging to the input set. -/
theorem exists_ordered_seven {s : Finset ℝ} (hn : 13 ≤ s.card)
    (hnz : ∀ x ∈ s, x ≠ 0) {S : Set ℝ²} (hg : InGeneralPosition S)
    (hS : ∀ x ∈ s, point x ∈ S) :
    ∃ u : Fin 7 → ℝ, (∀ i, u i ∈ s) ∧ StrictMono (fun i => (u i)^2) ∧
      ∀ i j k l, i < j → j < k → k < l →
        Real.log ((u i)^2) + Real.log ((u j)^2) +
        Real.log ((u k)^2) + Real.log ((u l)^2) ≠ 0 := by
  classical
  obtain ⟨t, hts, ht, hlog, hfour⟩ := exists_seven_log_admissible hn hnz hg hS
  have hinj : Set.InjOn (fun a : ℝ => a^2) (↑t : Set ℝ) :=
    fun _ ha _ hb h => hlog ha hb (congrArg Real.log h)
  let sqs := t.image (fun a : ℝ => a^2)
  have hc : sqs.card = 7 := (Finset.card_image_of_injOn hinj).trans ht
  let e := sqs.orderIsoOfFin hc
  have pick (i : Fin 7) : ∃ a ∈ t, a^2 = (e i : ℝ) := Finset.mem_image.mp (e i).property
  choose u hu he using pick
  have hord : StrictMono (fun i => (u i)^2) := by
    intro i j hij
    change (u i)^2 < (u j)^2
    rw [he i, he j]
    exact e.strictMono hij
  have ui : Function.Injective u := fun _ _ h => hord.injective (congrArg (fun a : ℝ => a^2) h)
  refine ⟨u, fun i => hts (hu i), hord, ?_⟩
  intro i j k l hij hjk hkl
  exact hfour (u i) (hu i) (u j) (hu j) (u k) (hu k) (u l) (hu l)
    (ui.ne hij.ne) (ui.ne (hij.trans hjk).ne) (ui.ne ((hij.trans hjk).trans hkl).ne)
    (ui.ne hjk.ne) (ui.ne (hjk.trans hkl).ne) (ui.ne hkl.ne)

/-- Parameterized version: the seven-score selection implies the existence of
five actual Euclidean points with all ten circumradii distinct. -/
theorem good_five_of_parameters (hseven : SevenScoreSelection) {s : Finset ℝ}
    (hn : 13 ≤ s.card) (hnz : ∀ x ∈ s, x ≠ 0) {S : Finset ℝ²}
    (hg : InGeneralPosition (S : Set ℝ²)) (hS : ∀ x ∈ s, point x ∈ S) :
    ∃ T ⊆ S, T.card = 5 ∧ Erdos827.HasDistinctCircumradii T := by
  classical
  obtain ⟨u, hu, hord, hfour⟩ := exists_ordered_seven hn hnz hg hS
  obtain ⟨e, he⟩ := hseven (fun i => (u i)^2)
    (fun i => sq_pos_of_ne_zero (hnz _ (hu i))) hord hfour
  let v : Fin 5 → ℝ := fun i => u (e i)
  have vn (i : Fin 5) : v i ≠ 0 := hnz _ (hu _)
  have ui : Function.Injective u := fun _ _ h => hord.injective (congrArg (fun a : ℝ => a^2) h)
  have vi : Function.Injective v := ui.comp e.injective
  refine ⟨Finset.univ.image (fun i => point (v i)), ?_, ?_, hasDistinctCircumradii_of_fiveScores v vn vi he⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hS _ (hu (e i))
  · have hp : Function.Injective (fun i => point (v i)) := point_injective.comp vi
    rw [Finset.card_image_of_injective _ hp]
    simp

/-- On xy = 1 the horizontal coordinate determines the point. -/
private theorem eta_hyperbola (p : ℝ²) (hp : p 0 * p 1 = 1) : point (p 0) = p := by
  have hzero : p 0 ≠ 0 := by intro hz; simp [hz] at hp
  have hy : p 1 = 1 / p 0 := (eq_div_iff hzero).2 (by rwa [mul_comm])
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · change (p 0)⁻¹ = p 1
    rw [hy, one_div]

/-- Conditional reduction in the original Euclidean predicate, for arbitrary
finite sets on the standard rectangular hyperbola. -/
theorem good_five_on_hyperbola_of_seven (hseven : SevenScoreSelection) {S : Finset ℝ²}
    (hn : 13 ≤ S.card) (hg : InGeneralPosition (S : Set ℝ²))
    (hxy : ∀ p ∈ S, p 0 * p 1 = 1) :
    ∃ T ⊆ S, T.card = 5 ∧ Erdos827.HasDistinctCircumradii T := by
  classical
  let s : Finset ℝ := S.image (fun p => p 0)
  have hi : Set.InjOn (fun p : ℝ² => p 0) (↑S : Set ℝ²) := by
    intro p hp q hq h
    exact (eta_hyperbola p (hxy p hp)).symm.trans ((congrArg point h).trans (eta_hyperbola q (hxy q hq)))
  have hcard : s.card = S.card := Finset.card_image_of_injOn hi
  apply good_five_of_parameters (s := s) hseven (hcard.symm ▸ hn) _ hg
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    rw [eta_hyperbola p (hxy p hp)]
    exact hp
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    intro hz
    have hh := hxy p hp
    simp [hz] at hh

end E827
end

section
/- Algebraic score identities on the rectangular hyperbola, in squared magnitudes. -/

namespace E827Upper

noncomputable def squaredScore (a b c : ℝ) : ℝ :=
  (1 + a * b) * (1 + b * c) * (1 + c * a) / (a * b * c)

noncomputable def logEdge (a b : ℝ) : ℝ :=
  Real.log (1 + a * b) - (Real.log a + Real.log b) / 2

theorem log_score (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (squaredScore a b c) = logEdge a b + logEdge a c + logEdge b c := by
  unfold squaredScore logEdge
  rw [Real.log_div (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul ha.ne' hb.ne']
  rw [mul_comm c a]
  ring

theorem logEdge_monge {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hab : a < b) (hcd : c < d) :
    logEdge a d + logEdge b c < logEdge a c + logEdge b d := by
  have hprod : (1+a*d)*(1+b*c) < (1+a*c)*(1+b*d) := by
    nlinarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)]
  have h := Real.log_lt_log (show 0 < (1+a*d)*(1+b*c) by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at h
  unfold logEdge
  linarith only [h]

theorem swap_identity {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) :
    squaredScore a b v - squaredScore a b u =
      (1+a*b)*(v-u)*(a*b*u*v-1)/(a*b*u*v) := by
  unfold squaredScore
  field_simp
  <;> ring

theorem swap_lt_of_product_gt {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (huv : u < v) (h : 1 < a*b*u*v) :
    squaredScore a b u < squaredScore a b v := by
  apply sub_pos.mp
  rw [swap_identity ha hb hu hv]
  exact div_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr huv)) (sub_pos.mpr h)) (by positivity)

theorem swap_lt_of_product_lt {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (huv : u < v) (h : a*b*u*v < 1) :
    squaredScore a b v < squaredScore a b u := by
  apply sub_neg.mp
  rw [swap_identity ha hb hu hv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (by positivity) (sub_pos.mpr huv)) (sub_neg.mpr h)) (by positivity)

end E827Upper
end

section
/- The sign patterns for four-term sums drawn from seven ordered logarithms. -/

namespace E827.SignPatterns

abbrev Quad := Fin 7 × Fin 7 × Fin 7 × Fin 7

/-- Lexicographic order, with increasing entries in each quadruple. -/
def quads : List Quad := do
  let a ← List.finRange 7
  let b ← List.finRange 7
  guard (a < b)
  let c ← List.finRange 7
  guard (b < c)
  let d ← List.finRange 7
  guard (c < d)
  pure (a,b,c,d)

def below (p q : Quad) : Bool :=
  decide (p.1 ≤ q.1 ∧ p.2.1 ≤ q.2.1 ∧ p.2.2.1 ≤ q.2.2.1 ∧ p.2.2.2 ≤ q.2.2.2)

/-- Enumerate upward-closed choices, keeping the positive coordinates of the processed prefix. -/
def enumerate (pre : List Quad) : List Quad → List (List Quad)
  | [] => [[]]
  | q :: qs =>
    let pos := (enumerate (q :: pre) qs).map (q :: ·)
    if pre.any (below · q) then pos else enumerate pre qs ++ pos

private theorem complete (p : Quad → Bool)
    (hp : ∀ a b, below a b = true → p a = true → p b = true)
    (pre qs : List Quad) (hpre : ∀ a ∈ pre, p a = true) : qs.filter p ∈ enumerate pre qs := by
  induction qs generalizing pre with
  | nil => simp [enumerate]
  | cons q qs ih =>
    by_cases hq : p q = true
    · have ht := ih (q :: pre) (by simpa [hq] using hpre)
      have hmem : q :: qs.filter p ∈ (enumerate (q :: pre) qs).map (q :: ·) :=
        List.mem_map.mpr ⟨_,ht,rfl⟩
      simp [enumerate,hq]
      split <;> simp_all
    · have hf : pre.any (below · q) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨a,ha,hl⟩ := List.any_eq_true.mp h
        exact hq (hp a q hl (hpre a ha))
      simpa [enumerate,List.filter_cons,hq,hf] using
        (show qs.filter p ∈ enumerate pre qs ∨
          qs.filter p ∈ (enumerate (q :: pre) qs).map (q :: ·) from Or.inl (ih pre hpre))

def total (u : Fin 7 → ℝ) (q : Quad) : ℝ := u q.1 + u q.2.1 + u q.2.2.1 + u q.2.2.2

noncomputable def positives (u : Fin 7 → ℝ) := quads.filter (fun q => decide (0 < total u q))

def patterns := enumerate [] quads

theorem positives_mem {u : Fin 7 → ℝ} (hu : Monotone u) : positives u ∈ patterns := by
  apply complete
  · intro a b hab ha
    obtain ⟨h1,h2,h3,h4⟩ := of_decide_eq_true hab
    apply decide_eq_true
    have hs : total u a ≤ total u b :=
      add_le_add (add_le_add (add_le_add (hu h1) (hu h2)) (hu h3)) (hu h4)
    exact lt_of_lt_of_le (of_decide_eq_true ha) hs
  · simp

theorem quads_count : quads.length = 35 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
theorem patterns_count : patterns.length = 352 := by decide

end E827.SignPatterns
end

section
/- Explicit rainbow five-sets on 16 open regions of ordered squared magnitudes.
The hypotheses only use the four-product signs needed by each proof. Together
the regions include 100 of the 352 order ideals of signs for seven magnitudes. -/
namespace E827Upper

abbrev IndexTriple := Fin 7 × Fin 7 × Fin 7

def fiveTriples (a b c d e : Fin 7) : List IndexTriple :=
  [(a,b,c), (a,b,d), (a,b,e), (a,c,d), (a,c,e), (a,d,e),
   (b,c,d), (b,c,e), (b,d,e), (c,d,e)]

noncomputable def tripleValue (x : Fin 7 → ℝ) (t : IndexTriple) : ℝ :=
  squaredScore (x t.1) (x t.2.1) (x t.2.2)

/-- An ascending chain for five indices 1 2 3 4 5. -/
theorem chamber_chain_00 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h1234 : x 1 * x 2 * x 3 * x 4 < 1)
    (h1236 : x 1 * x 2 * x 3 * x 6 < 1)
    (h1245 : x 1 * x 2 * x 4 * x 5 < 1)
    (h1256 : x 1 * x 2 * x 5 * x 6 < 1)
    (h1345 : x 1 * x 3 * x 4 * x 5 < 1)
    (h1346 : 1 < x 1 * x 3 * x 4 * x 6)
    (h2345 : 1 < x 2 * x 3 * x 4 * x 5)
    : ((fiveTriples 1 2 3 4 5).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 2) (x 3) (x 5) := by
    have hp : 1 < x 2 * x 3 * x 4 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 2) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 2) (x 4) (x 5) := by
    have hp : 1 < x 2 * x 5 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 2) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 3) (x 4) (x 5) := by
    have hp : 1 < x 4 * x 5 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 4) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 3) (x 4) (x 5) < squaredScore (x 1) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 1 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 1) (pos 3) (ord (show (1 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 4) (x 5) < squaredScore (x 1) (x 3) (x 5) := by
    have hp : x 1 * x 5 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_lt (pos 1) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 1) (x 3) (x 5) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : x 1 * x 3 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_lt (pos 1) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 1) (x 3) (x 6) := by
    have hp : 1 < x 1 * x 3 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1346
    have hh := swap_lt_of_product_gt (pos 1) (pos 3) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 1) (x 3) (x 6) < squaredScore (x 1) (x 2) (x 6) := by
    have hp : x 1 * x 6 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_lt (pos 1) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 1) (x 2) (x 6) < squaredScore (x 1) (x 2) (x 5) := by
    have hp : x 1 * x 2 * x 5 * x 6 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1256
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 5) (pos 6) (ord (show (5 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 1) (x 2) (x 5) < squaredScore (x 1) (x 2) (x 4) := by
    have hp : x 1 * x 2 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 2) (x 3) := by
    have hp : x 1 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 3, 4), (2, 3, 5), (2, 4, 5), (3, 4, 5), (1, 4, 5), (1, 3, 5), (1, 3, 4), (1, 2, 5), (1, 2, 4), (1, 2, 3)]
  have perm : (fiveTriples 1 2 3 4 5).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 2 3 4 5 6. -/
theorem chamber_chain_01 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h1236 : x 1 * x 2 * x 3 * x 6 < 1)
    (h1256 : 1 < x 1 * x 2 * x 5 * x 6)
    (h1346 : x 1 * x 3 * x 4 * x 6 < 1)
    (h2345 : x 2 * x 3 * x 4 * x 5 < 1)
    (h2346 : 1 < x 2 * x 3 * x 4 * x 6)
    (h2356 : 1 < x 2 * x 3 * x 5 * x 6)
    (h3456 : 1 < x 3 * x 4 * x 5 * x 6)
    : ((fiveTriples 2 3 4 5 6).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 3) (x 4) (x 5) < squaredScore (x 2) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 2) (x 3) (x 5) := by
    have hp : x 2 * x 5 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_lt (pos 2) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 2) (x 3) (x 4) := by
    have hp : x 2 * x 3 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_lt (pos 2) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 2) (x 3) (x 6) := by
    have hp : 1 < x 2 * x 3 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 2) (pos 3) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 2) (x 3) (x 6) < squaredScore (x 2) (x 4) (x 6) := by
    have hp : 1 < x 2 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 2) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 2) (x 4) (x 6) < squaredScore (x 3) (x 4) (x 6) := by
    have hp : 1 < x 4 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 4) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 3) (x 4) (x 6) < squaredScore (x 1) (x 3) (x 6) := by
    have hp : x 3 * x 6 * x 1 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1346
    have hh := swap_lt_of_product_lt (pos 3) (pos 6) (pos 1) (pos 4) (ord (show (1 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 1) (x 3) (x 6) < squaredScore (x 1) (x 2) (x 6) := by
    have hp : x 1 * x 6 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_lt (pos 1) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 1) (x 2) (x 6) < squaredScore (x 2) (x 5) (x 6) := by
    have hp : 1 < x 2 * x 6 * x 1 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1256
    have hh := swap_lt_of_product_gt (pos 2) (pos 6) (pos 1) (pos 5) (ord (show (1 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 2) (x 5) (x 6) < squaredScore (x 3) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2356
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 3) (x 5) (x 6) < squaredScore (x 4) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h3456
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 6), (2, 4, 6), (3, 4, 6), (2, 5, 6), (3, 5, 6), (4, 5, 6)]
  have perm : (fiveTriples 2 3 4 5 6).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 0 2 3 4 5. -/
theorem chamber_chain_02 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0234 : x 0 * x 2 * x 3 * x 4 < 1)
    (h0236 : x 0 * x 2 * x 3 * x 6 < 1)
    (h0245 : x 0 * x 2 * x 4 * x 5 < 1)
    (h0256 : x 0 * x 2 * x 5 * x 6 < 1)
    (h0345 : x 0 * x 3 * x 4 * x 5 < 1)
    (h0346 : 1 < x 0 * x 3 * x 4 * x 6)
    (h2345 : 1 < x 2 * x 3 * x 4 * x 5)
    : ((fiveTriples 0 2 3 4 5).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 2) (x 3) (x 5) := by
    have hp : 1 < x 2 * x 3 * x 4 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 2) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 2) (x 4) (x 5) := by
    have hp : 1 < x 2 * x 5 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 2) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 3) (x 4) (x 5) := by
    have hp : 1 < x 4 * x 5 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 4) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 3) (x 4) (x 5) < squaredScore (x 0) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 0 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0345
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 0) (pos 3) (ord (show (0 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 0) (x 4) (x 5) < squaredScore (x 0) (x 3) (x 5) := by
    have hp : x 0 * x 5 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0345
    have hh := swap_lt_of_product_lt (pos 0) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 0) (x 3) (x 5) < squaredScore (x 0) (x 3) (x 4) := by
    have hp : x 0 * x 3 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0345
    have hh := swap_lt_of_product_lt (pos 0) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 0) (x 3) (x 4) < squaredScore (x 0) (x 3) (x 6) := by
    have hp : 1 < x 0 * x 3 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0346
    have hh := swap_lt_of_product_gt (pos 0) (pos 3) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 3) (x 6) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : x 0 * x 6 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 2) (x 5) := by
    have hp : x 0 * x 2 * x 5 * x 6 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0256
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 5) (pos 6) (ord (show (5 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 2) (x 5) < squaredScore (x 0) (x 2) (x 4) := by
    have hp : x 0 * x 2 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0245
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 2) (x 4) < squaredScore (x 0) (x 2) (x 3) := by
    have hp : x 0 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 3, 4), (2, 3, 5), (2, 4, 5), (3, 4, 5), (0, 4, 5), (0, 3, 5), (0, 3, 4), (0, 2, 5), (0, 2, 4), (0, 2, 3)]
  have perm : (fiveTriples 0 2 3 4 5).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 0 1 3 4 5. -/
theorem chamber_chain_03 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0134 : x 0 * x 1 * x 3 * x 4 < 1)
    (h0136 : x 0 * x 1 * x 3 * x 6 < 1)
    (h0145 : x 0 * x 1 * x 4 * x 5 < 1)
    (h0156 : x 0 * x 1 * x 5 * x 6 < 1)
    (h0345 : x 0 * x 3 * x 4 * x 5 < 1)
    (h0346 : 1 < x 0 * x 3 * x 4 * x 6)
    (h1345 : 1 < x 1 * x 3 * x 4 * x 5)
    : ((fiveTriples 0 1 3 4 5).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 1) (x 3) (x 5) := by
    have hp : 1 < x 1 * x 3 * x 4 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_gt (pos 1) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 3) (x 5) < squaredScore (x 1) (x 4) (x 5) := by
    have hp : 1 < x 1 * x 5 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_gt (pos 1) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 4) (x 5) < squaredScore (x 3) (x 4) (x 5) := by
    have hp : 1 < x 4 * x 5 * x 1 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_gt (pos 4) (pos 5) (pos 1) (pos 3) (ord (show (1 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 3) (x 4) (x 5) < squaredScore (x 0) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 0 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0345
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 0) (pos 3) (ord (show (0 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 0) (x 4) (x 5) < squaredScore (x 0) (x 3) (x 5) := by
    have hp : x 0 * x 5 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0345
    have hh := swap_lt_of_product_lt (pos 0) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 0) (x 3) (x 5) < squaredScore (x 0) (x 3) (x 4) := by
    have hp : x 0 * x 3 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0345
    have hh := swap_lt_of_product_lt (pos 0) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 0) (x 3) (x 4) < squaredScore (x 0) (x 3) (x 6) := by
    have hp : 1 < x 0 * x 3 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0346
    have hh := swap_lt_of_product_gt (pos 0) (pos 3) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 3) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0136
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 3) (ord (show (1 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 0) (x 1) (x 5) := by
    have hp : x 0 * x 1 * x 5 * x 6 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0156
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 5) (pos 6) (ord (show (5 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 1) (x 5) < squaredScore (x 0) (x 1) (x 4) := by
    have hp : x 0 * x 1 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0145
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 1) (x 4) < squaredScore (x 0) (x 1) (x 3) := by
    have hp : x 0 * x 1 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0134
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(1, 3, 4), (1, 3, 5), (1, 4, 5), (3, 4, 5), (0, 4, 5), (0, 3, 5), (0, 3, 4), (0, 1, 5), (0, 1, 4), (0, 1, 3)]
  have perm : (fiveTriples 0 1 3 4 5).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 2 3 4 5 6. -/
theorem chamber_chain_04 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0236 : x 0 * x 2 * x 3 * x 6 < 1)
    (h0256 : 1 < x 0 * x 2 * x 5 * x 6)
    (h0346 : x 0 * x 3 * x 4 * x 6 < 1)
    (h2345 : x 2 * x 3 * x 4 * x 5 < 1)
    (h2346 : 1 < x 2 * x 3 * x 4 * x 6)
    (h2356 : 1 < x 2 * x 3 * x 5 * x 6)
    (h3456 : 1 < x 3 * x 4 * x 5 * x 6)
    : ((fiveTriples 2 3 4 5 6).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 3) (x 4) (x 5) < squaredScore (x 2) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 2) (x 3) (x 5) := by
    have hp : x 2 * x 5 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_lt (pos 2) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 2) (x 3) (x 4) := by
    have hp : x 2 * x 3 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_lt (pos 2) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 2) (x 3) (x 6) := by
    have hp : 1 < x 2 * x 3 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 2) (pos 3) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 2) (x 3) (x 6) < squaredScore (x 2) (x 4) (x 6) := by
    have hp : 1 < x 2 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 2) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 2) (x 4) (x 6) < squaredScore (x 3) (x 4) (x 6) := by
    have hp : 1 < x 4 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 4) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 3) (x 4) (x 6) < squaredScore (x 0) (x 3) (x 6) := by
    have hp : x 3 * x 6 * x 0 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0346
    have hh := swap_lt_of_product_lt (pos 3) (pos 6) (pos 0) (pos 4) (ord (show (0 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 3) (x 6) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : x 0 * x 6 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 2) (x 5) (x 6) := by
    have hp : 1 < x 2 * x 6 * x 0 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0256
    have hh := swap_lt_of_product_gt (pos 2) (pos 6) (pos 0) (pos 5) (ord (show (0 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 2) (x 5) (x 6) < squaredScore (x 3) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2356
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 3) (x 5) (x 6) < squaredScore (x 4) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h3456
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 6), (2, 4, 6), (3, 4, 6), (2, 5, 6), (3, 5, 6), (4, 5, 6)]
  have perm : (fiveTriples 2 3 4 5 6).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 2 3 4 5 6. -/
theorem chamber_chain_05 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0236 : x 0 * x 2 * x 3 * x 6 < 1)
    (h0256 : 1 < x 0 * x 2 * x 5 * x 6)
    (h0346 : x 0 * x 3 * x 4 * x 6 < 1)
    (h1234 : x 1 * x 2 * x 3 * x 4 < 1)
    (h1236 : 1 < x 1 * x 2 * x 3 * x 6)
    (h1345 : x 1 * x 3 * x 4 * x 5 < 1)
    (h2345 : 1 < x 2 * x 3 * x 4 * x 5)
    (h2346 : 1 < x 2 * x 3 * x 4 * x 6)
    (h2356 : 1 < x 2 * x 3 * x 5 * x 6)
    (h3456 : 1 < x 3 * x 4 * x 5 * x 6)
    : ((fiveTriples 2 3 4 5 6).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 2) (x 3) (x 5) := by
    have hp : 1 < x 2 * x 3 * x 4 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 2) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 2) (x 4) (x 5) := by
    have hp : 1 < x 2 * x 5 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 2) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 3) (x 4) (x 5) := by
    have hp : 1 < x 4 * x 5 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 4) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 3) (x 4) (x 5) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : x 3 * x 4 * x 1 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_lt (pos 3) (pos 4) (pos 1) (pos 5) (ord (show (1 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 1) (x 2) (x 3) := by
    have hp : x 1 * x 3 * x 2 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 3) (pos 2) (pos 4) (ord (show (2 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 2) (x 3) (x 6) := by
    have hp : 1 < x 2 * x 3 * x 1 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_gt (pos 2) (pos 3) (pos 1) (pos 6) (ord (show (1 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 2) (x 3) (x 6) < squaredScore (x 2) (x 4) (x 6) := by
    have hp : 1 < x 2 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 2) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 2) (x 4) (x 6) < squaredScore (x 3) (x 4) (x 6) := by
    have hp : 1 < x 4 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 4) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 3) (x 4) (x 6) < squaredScore (x 0) (x 3) (x 6) := by
    have hp : x 3 * x 6 * x 0 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0346
    have hh := swap_lt_of_product_lt (pos 3) (pos 6) (pos 0) (pos 4) (ord (show (0 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 3) (x 6) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : x 0 * x 6 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 2) (x 5) (x 6) := by
    have hp : 1 < x 2 * x 6 * x 0 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0256
    have hh := swap_lt_of_product_gt (pos 2) (pos 6) (pos 0) (pos 5) (ord (show (0 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step11 : squaredScore (x 2) (x 5) (x 6) < squaredScore (x 3) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2356
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step12 : squaredScore (x 3) (x 5) (x 6) < squaredScore (x 4) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h3456
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 3, 4), (2, 3, 5), (2, 4, 5), (3, 4, 5), (2, 3, 6), (2, 4, 6), (3, 4, 6), (2, 5, 6), (3, 5, 6), (4, 5, 6)]
  have perm : (fiveTriples 2 3 4 5 6).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, (lt_trans step3 (lt_trans step4 step5)), step6, step7, (lt_trans step8 (lt_trans step9 step10)), step11, step12⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 0 1 2 4 5. -/
theorem chamber_chain_06 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0124 : x 0 * x 1 * x 2 * x 4 < 1)
    (h0126 : x 0 * x 1 * x 2 * x 6 < 1)
    (h0145 : x 0 * x 1 * x 4 * x 5 < 1)
    (h0156 : x 0 * x 1 * x 5 * x 6 < 1)
    (h0245 : x 0 * x 2 * x 4 * x 5 < 1)
    (h0246 : 1 < x 0 * x 2 * x 4 * x 6)
    (h1245 : 1 < x 1 * x 2 * x 4 * x 5)
    : ((fiveTriples 0 1 2 4 5).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 2) (x 5) := by
    have hp : 1 < x 1 * x 2 * x 4 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 2) (x 5) < squaredScore (x 1) (x 4) (x 5) := by
    have hp : 1 < x 1 * x 5 * x 2 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_gt (pos 1) (pos 5) (pos 2) (pos 4) (ord (show (2 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 4) (x 5) < squaredScore (x 2) (x 4) (x 5) := by
    have hp : 1 < x 4 * x 5 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_gt (pos 4) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 0) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 0 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0245
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 0) (pos 2) (ord (show (0 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 0) (x 4) (x 5) < squaredScore (x 0) (x 2) (x 5) := by
    have hp : x 0 * x 5 * x 2 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0245
    have hh := swap_lt_of_product_lt (pos 0) (pos 5) (pos 2) (pos 4) (ord (show (2 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 0) (x 2) (x 5) < squaredScore (x 0) (x 2) (x 4) := by
    have hp : x 0 * x 2 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0245
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 0) (x 2) (x 4) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : 1 < x 0 * x 2 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0246
    have hh := swap_lt_of_product_gt (pos 0) (pos 2) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0126
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 0) (x 1) (x 5) := by
    have hp : x 0 * x 1 * x 5 * x 6 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0156
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 5) (pos 6) (ord (show (5 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 1) (x 5) < squaredScore (x 0) (x 1) (x 4) := by
    have hp : x 0 * x 1 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0145
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 1) (x 4) < squaredScore (x 0) (x 1) (x 2) := by
    have hp : x 0 * x 1 * x 2 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0124
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 2) (pos 4) (ord (show (2 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(1, 2, 4), (1, 2, 5), (1, 4, 5), (2, 4, 5), (0, 4, 5), (0, 2, 5), (0, 2, 4), (0, 1, 5), (0, 1, 4), (0, 1, 2)]
  have perm : (fiveTriples 0 1 2 4 5).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 0 1 2 3 4. -/
theorem chamber_chain_07 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0123 : x 0 * x 1 * x 2 * x 3 < 1)
    (h0126 : x 0 * x 1 * x 2 * x 6 < 1)
    (h0134 : x 0 * x 1 * x 3 * x 4 < 1)
    (h0135 : x 0 * x 1 * x 3 * x 5 < 1)
    (h0146 : x 0 * x 1 * x 4 * x 6 < 1)
    (h0234 : x 0 * x 2 * x 3 * x 4 < 1)
    (h0236 : 1 < x 0 * x 2 * x 3 * x 6)
    (h0345 : x 0 * x 3 * x 4 * x 5 < 1)
    (h1234 : x 1 * x 2 * x 3 * x 4 < 1)
    (h1235 : 1 < x 1 * x 2 * x 3 * x 5)
    : ((fiveTriples 0 1 2 3 4).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : x 3 * x 4 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 3) (pos 4) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 1) (x 2) (x 4) := by
    have hp : x 1 * x 4 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 2) (x 3) := by
    have hp : x 1 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 1) (x 3) (x 5) := by
    have hp : 1 < x 1 * x 3 * x 2 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_gt (pos 1) (pos 3) (pos 2) (pos 5) (ord (show (2 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 3) (x 5) < squaredScore (x 0) (x 3) (x 5) := by
    have hp : x 3 * x 5 * x 0 * x 1 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0135
    have hh := swap_lt_of_product_lt (pos 3) (pos 5) (pos 0) (pos 1) (ord (show (0 : Fin 7) < 1 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 0) (x 3) (x 5) < squaredScore (x 0) (x 3) (x 4) := by
    have hp : x 0 * x 3 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0345
    have hh := swap_lt_of_product_lt (pos 0) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 0) (x 3) (x 4) < squaredScore (x 0) (x 2) (x 4) := by
    have hp : x 0 * x 4 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 0) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 4) < squaredScore (x 0) (x 2) (x 3) := by
    have hp : x 0 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 2) (x 3) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : 1 < x 0 * x 2 * x 3 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_gt (pos 0) (pos 2) (pos 3) (pos 6) (ord (show (3 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0126
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 0) (x 1) (x 4) := by
    have hp : x 0 * x 1 * x 4 * x 6 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0146
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step11 : squaredScore (x 0) (x 1) (x 4) < squaredScore (x 0) (x 1) (x 3) := by
    have hp : x 0 * x 1 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0134
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step12 : squaredScore (x 0) (x 1) (x 3) < squaredScore (x 0) (x 1) (x 2) := by
    have hp : x 0 * x 1 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0123
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 3, 4), (0, 2, 4), (0, 2, 3), (0, 1, 4), (0, 1, 3), (0, 1, 2)]
  have perm : (fiveTriples 0 1 2 3 4).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, (lt_trans step3 (lt_trans step4 step5)), step6, step7, (lt_trans step8 (lt_trans step9 step10)), step11, step12⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 0 1 2 3 4. -/
theorem chamber_chain_08 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0123 : x 0 * x 1 * x 2 * x 3 < 1)
    (h0126 : x 0 * x 1 * x 2 * x 6 < 1)
    (h0134 : x 0 * x 1 * x 3 * x 4 < 1)
    (h0146 : x 0 * x 1 * x 4 * x 6 < 1)
    (h0234 : x 0 * x 2 * x 3 * x 4 < 1)
    (h0236 : 1 < x 0 * x 2 * x 3 * x 6)
    (h1234 : 1 < x 1 * x 2 * x 3 * x 4)
    : ((fiveTriples 0 1 2 3 4).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 1) (x 2) (x 4) := by
    have hp : 1 < x 1 * x 2 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : 1 < x 1 * x 4 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_gt (pos 1) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 2) (x 3) (x 4) := by
    have hp : 1 < x 3 * x 4 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_gt (pos 3) (pos 4) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 0) (x 3) (x 4) := by
    have hp : x 3 * x 4 * x 0 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 3) (pos 4) (pos 0) (pos 2) (ord (show (0 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 0) (x 3) (x 4) < squaredScore (x 0) (x 2) (x 4) := by
    have hp : x 0 * x 4 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 0) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 0) (x 2) (x 4) < squaredScore (x 0) (x 2) (x 3) := by
    have hp : x 0 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 0) (x 2) (x 3) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : 1 < x 0 * x 2 * x 3 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_gt (pos 0) (pos 2) (pos 3) (pos 6) (ord (show (3 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0126
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 0) (x 1) (x 4) := by
    have hp : x 0 * x 1 * x 4 * x 6 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0146
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 1) (x 4) < squaredScore (x 0) (x 1) (x 3) := by
    have hp : x 0 * x 1 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0134
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 1) (x 3) < squaredScore (x 0) (x 1) (x 2) := by
    have hp : x 0 * x 1 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0123
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4), (0, 3, 4), (0, 2, 4), (0, 2, 3), (0, 1, 4), (0, 1, 3), (0, 1, 2)]
  have perm : (fiveTriples 0 1 2 3 4).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 0 1 2 3 5. -/
theorem chamber_chain_09 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0123 : x 0 * x 1 * x 2 * x 3 < 1)
    (h0126 : x 0 * x 1 * x 2 * x 6 < 1)
    (h0135 : x 0 * x 1 * x 3 * x 5 < 1)
    (h0156 : x 0 * x 1 * x 5 * x 6 < 1)
    (h0235 : x 0 * x 2 * x 3 * x 5 < 1)
    (h0236 : 1 < x 0 * x 2 * x 3 * x 6)
    (h1235 : 1 < x 1 * x 2 * x 3 * x 5)
    : ((fiveTriples 0 1 2 3 5).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 1) (x 2) (x 5) := by
    have hp : 1 < x 1 * x 2 * x 3 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 3) (pos 5) (ord (show (3 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 2) (x 5) < squaredScore (x 1) (x 3) (x 5) := by
    have hp : 1 < x 1 * x 5 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_gt (pos 1) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 3) (x 5) < squaredScore (x 2) (x 3) (x 5) := by
    have hp : 1 < x 3 * x 5 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_gt (pos 3) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 0) (x 3) (x 5) := by
    have hp : x 3 * x 5 * x 0 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0235
    have hh := swap_lt_of_product_lt (pos 3) (pos 5) (pos 0) (pos 2) (ord (show (0 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 0) (x 3) (x 5) < squaredScore (x 0) (x 2) (x 5) := by
    have hp : x 0 * x 5 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0235
    have hh := swap_lt_of_product_lt (pos 0) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 0) (x 2) (x 5) < squaredScore (x 0) (x 2) (x 3) := by
    have hp : x 0 * x 2 * x 3 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0235
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 3) (pos 5) (ord (show (3 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 0) (x 2) (x 3) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : 1 < x 0 * x 2 * x 3 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_gt (pos 0) (pos 2) (pos 3) (pos 6) (ord (show (3 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0126
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 0) (x 1) (x 5) := by
    have hp : x 0 * x 1 * x 5 * x 6 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0156
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 5) (pos 6) (ord (show (5 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 1) (x 5) < squaredScore (x 0) (x 1) (x 3) := by
    have hp : x 0 * x 1 * x 3 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0135
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 3) (pos 5) (ord (show (3 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 1) (x 3) < squaredScore (x 0) (x 1) (x 2) := by
    have hp : x 0 * x 1 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0123
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(1, 2, 3), (1, 2, 5), (1, 3, 5), (2, 3, 5), (0, 3, 5), (0, 2, 5), (0, 2, 3), (0, 1, 5), (0, 1, 3), (0, 1, 2)]
  have perm : (fiveTriples 0 1 2 3 5).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 0 1 2 3 4. -/
theorem chamber_chain_10 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0123 : x 0 * x 1 * x 2 * x 3 < 1)
    (h0125 : x 0 * x 1 * x 2 * x 5 < 1)
    (h0134 : x 0 * x 1 * x 3 * x 4 < 1)
    (h0145 : x 0 * x 1 * x 4 * x 5 < 1)
    (h0234 : x 0 * x 2 * x 3 * x 4 < 1)
    (h0235 : 1 < x 0 * x 2 * x 3 * x 5)
    (h1234 : 1 < x 1 * x 2 * x 3 * x 4)
    : ((fiveTriples 0 1 2 3 4).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 1) (x 2) (x 4) := by
    have hp : 1 < x 1 * x 2 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : 1 < x 1 * x 4 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_gt (pos 1) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 2) (x 3) (x 4) := by
    have hp : 1 < x 3 * x 4 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_gt (pos 3) (pos 4) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 0) (x 3) (x 4) := by
    have hp : x 3 * x 4 * x 0 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 3) (pos 4) (pos 0) (pos 2) (ord (show (0 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 0) (x 3) (x 4) < squaredScore (x 0) (x 2) (x 4) := by
    have hp : x 0 * x 4 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 0) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 0) (x 2) (x 4) < squaredScore (x 0) (x 2) (x 3) := by
    have hp : x 0 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 0) (x 2) (x 3) < squaredScore (x 0) (x 2) (x 5) := by
    have hp : 1 < x 0 * x 2 * x 3 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0235
    have hh := swap_lt_of_product_gt (pos 0) (pos 2) (pos 3) (pos 5) (ord (show (3 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 5) < squaredScore (x 0) (x 1) (x 5) := by
    have hp : x 0 * x 5 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0125
    have hh := swap_lt_of_product_lt (pos 0) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 5) < squaredScore (x 0) (x 1) (x 4) := by
    have hp : x 0 * x 1 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0145
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 1) (x 4) < squaredScore (x 0) (x 1) (x 3) := by
    have hp : x 0 * x 1 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0134
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 1) (x 3) < squaredScore (x 0) (x 1) (x 2) := by
    have hp : x 0 * x 1 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0123
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4), (0, 3, 4), (0, 2, 4), (0, 2, 3), (0, 1, 4), (0, 1, 3), (0, 1, 2)]
  have perm : (fiveTriples 0 1 2 3 4).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 1 3 4 5 6. -/
theorem chamber_chain_11 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0136 : x 0 * x 1 * x 3 * x 6 < 1)
    (h0156 : 1 < x 0 * x 1 * x 5 * x 6)
    (h0346 : x 0 * x 3 * x 4 * x 6 < 1)
    (h1345 : x 1 * x 3 * x 4 * x 5 < 1)
    (h1346 : 1 < x 1 * x 3 * x 4 * x 6)
    (h1356 : 1 < x 1 * x 3 * x 5 * x 6)
    (h3456 : 1 < x 3 * x 4 * x 5 * x 6)
    : ((fiveTriples 1 3 4 5 6).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 3) (x 4) (x 5) < squaredScore (x 1) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 1 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 1) (pos 3) (ord (show (1 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 4) (x 5) < squaredScore (x 1) (x 3) (x 5) := by
    have hp : x 1 * x 5 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_lt (pos 1) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 3) (x 5) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : x 1 * x 3 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_lt (pos 1) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 1) (x 3) (x 6) := by
    have hp : 1 < x 1 * x 3 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1346
    have hh := swap_lt_of_product_gt (pos 1) (pos 3) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 3) (x 6) < squaredScore (x 1) (x 4) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1346
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 1) (x 4) (x 6) < squaredScore (x 3) (x 4) (x 6) := by
    have hp : 1 < x 4 * x 6 * x 1 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1346
    have hh := swap_lt_of_product_gt (pos 4) (pos 6) (pos 1) (pos 3) (ord (show (1 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 3) (x 4) (x 6) < squaredScore (x 0) (x 3) (x 6) := by
    have hp : x 3 * x 6 * x 0 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0346
    have hh := swap_lt_of_product_lt (pos 3) (pos 6) (pos 0) (pos 4) (ord (show (0 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 3) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0136
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 3) (ord (show (1 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 1) (x 5) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 0 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0156
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 0) (pos 5) (ord (show (0 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 1) (x 5) (x 6) < squaredScore (x 3) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 1 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1356
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 1) (pos 3) (ord (show (1 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 3) (x 5) (x 6) < squaredScore (x 4) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h3456
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(3, 4, 5), (1, 4, 5), (1, 3, 5), (1, 3, 4), (1, 3, 6), (1, 4, 6), (3, 4, 6), (1, 5, 6), (3, 5, 6), (4, 5, 6)]
  have perm : (fiveTriples 1 3 4 5 6).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 1 2 4 5 6. -/
theorem chamber_chain_12 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0126 : x 0 * x 1 * x 2 * x 6 < 1)
    (h0156 : 1 < x 0 * x 1 * x 5 * x 6)
    (h0246 : x 0 * x 2 * x 4 * x 6 < 1)
    (h1245 : x 1 * x 2 * x 4 * x 5 < 1)
    (h1246 : 1 < x 1 * x 2 * x 4 * x 6)
    (h1256 : 1 < x 1 * x 2 * x 5 * x 6)
    (h2456 : 1 < x 2 * x 4 * x 5 * x 6)
    : ((fiveTriples 1 2 4 5 6).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 1) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 4) (x 5) < squaredScore (x 1) (x 2) (x 5) := by
    have hp : x 1 * x 5 * x 2 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_lt (pos 1) (pos 5) (pos 2) (pos 4) (ord (show (2 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 2) (x 5) < squaredScore (x 1) (x 2) (x 4) := by
    have hp : x 1 * x 2 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 2) (x 6) := by
    have hp : 1 < x 1 * x 2 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1246
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 2) (x 6) < squaredScore (x 1) (x 4) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 2 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1246
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 2) (pos 4) (ord (show (2 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 1) (x 4) (x 6) < squaredScore (x 2) (x 4) (x 6) := by
    have hp : 1 < x 4 * x 6 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1246
    have hh := swap_lt_of_product_gt (pos 4) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 2) (x 4) (x 6) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : x 2 * x 6 * x 0 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0246
    have hh := swap_lt_of_product_lt (pos 2) (pos 6) (pos 0) (pos 4) (ord (show (0 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0126
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 1) (x 5) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 0 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0156
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 0) (pos 5) (ord (show (0 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 1) (x 5) (x 6) < squaredScore (x 2) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1256
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 2) (x 5) (x 6) < squaredScore (x 4) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 2 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2456
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 2) (pos 4) (ord (show (2 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 4), (1, 2, 6), (1, 4, 6), (2, 4, 6), (1, 5, 6), (2, 5, 6), (4, 5, 6)]
  have perm : (fiveTriples 1 2 4 5 6).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 1 2 3 5 6. -/
theorem chamber_chain_13 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0126 : x 0 * x 1 * x 2 * x 6 < 1)
    (h0156 : 1 < x 0 * x 1 * x 5 * x 6)
    (h0236 : x 0 * x 2 * x 3 * x 6 < 1)
    (h1235 : x 1 * x 2 * x 3 * x 5 < 1)
    (h1236 : 1 < x 1 * x 2 * x 3 * x 6)
    (h1256 : 1 < x 1 * x 2 * x 5 * x 6)
    (h2356 : 1 < x 2 * x 3 * x 5 * x 6)
    : ((fiveTriples 1 2 3 5 6).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 1) (x 3) (x 5) := by
    have hp : x 3 * x 5 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_lt (pos 3) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 3) (x 5) < squaredScore (x 1) (x 2) (x 5) := by
    have hp : x 1 * x 5 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_lt (pos 1) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 2) (x 5) < squaredScore (x 1) (x 2) (x 3) := by
    have hp : x 1 * x 2 * x 3 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 3) (pos 5) (ord (show (3 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 1) (x 2) (x 6) := by
    have hp : 1 < x 1 * x 2 * x 3 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 3) (pos 6) (ord (show (3 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 2) (x 6) < squaredScore (x 1) (x 3) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 1) (x 3) (x 6) < squaredScore (x 2) (x 3) (x 6) := by
    have hp : 1 < x 3 * x 6 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_gt (pos 3) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 2) (x 3) (x 6) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : x 2 * x 6 * x 0 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_lt (pos 2) (pos 6) (pos 0) (pos 3) (ord (show (0 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0126
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 1) (x 5) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 0 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0156
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 0) (pos 5) (ord (show (0 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 1) (x 5) (x 6) < squaredScore (x 2) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1256
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 2) (x 5) (x 6) < squaredScore (x 3) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2356
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 3, 5), (1, 3, 5), (1, 2, 5), (1, 2, 3), (1, 2, 6), (1, 3, 6), (2, 3, 6), (1, 5, 6), (2, 5, 6), (3, 5, 6)]
  have perm : (fiveTriples 1 2 3 5 6).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 1 2 3 4 6. -/
theorem chamber_chain_14 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0126 : x 0 * x 1 * x 2 * x 6 < 1)
    (h0146 : 1 < x 0 * x 1 * x 4 * x 6)
    (h0236 : x 0 * x 2 * x 3 * x 6 < 1)
    (h1234 : x 1 * x 2 * x 3 * x 4 < 1)
    (h1236 : 1 < x 1 * x 2 * x 3 * x 6)
    (h1246 : 1 < x 1 * x 2 * x 4 * x 6)
    (h2346 : 1 < x 2 * x 3 * x 4 * x 6)
    : ((fiveTriples 1 2 3 4 6).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : x 3 * x 4 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 3) (pos 4) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 1) (x 2) (x 4) := by
    have hp : x 1 * x 4 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 2) (x 3) := by
    have hp : x 1 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 1) (x 2) (x 6) := by
    have hp : 1 < x 1 * x 2 * x 3 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 3) (pos 6) (ord (show (3 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 2) (x 6) < squaredScore (x 1) (x 3) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 1) (x 3) (x 6) < squaredScore (x 2) (x 3) (x 6) := by
    have hp : 1 < x 3 * x 6 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_gt (pos 3) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 2) (x 3) (x 6) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : x 2 * x 6 * x 0 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_lt (pos 2) (pos 6) (pos 0) (pos 3) (ord (show (0 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0126
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 1) (x 4) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 0 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0146
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 0) (pos 4) (ord (show (0 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 1) (x 4) (x 6) < squaredScore (x 2) (x 4) (x 6) := by
    have hp : 1 < x 4 * x 6 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1246
    have hh := swap_lt_of_product_gt (pos 4) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 2) (x 4) (x 6) < squaredScore (x 3) (x 4) (x 6) := by
    have hp : 1 < x 4 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 4) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 6), (1, 3, 6), (2, 3, 6), (1, 4, 6), (2, 4, 6), (3, 4, 6)]
  have perm : (fiveTriples 1 2 3 4 6).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 1 2 3 4 5. -/
theorem chamber_chain_15 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0125 : x 0 * x 1 * x 2 * x 5 < 1)
    (h0145 : 1 < x 0 * x 1 * x 4 * x 5)
    (h0235 : x 0 * x 2 * x 3 * x 5 < 1)
    (h1234 : x 1 * x 2 * x 3 * x 4 < 1)
    (h1235 : 1 < x 1 * x 2 * x 3 * x 5)
    (h1245 : 1 < x 1 * x 2 * x 4 * x 5)
    (h2345 : 1 < x 2 * x 3 * x 4 * x 5)
    : ((fiveTriples 1 2 3 4 5).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : x 3 * x 4 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 3) (pos 4) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 1) (x 2) (x 4) := by
    have hp : x 1 * x 4 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 2) (x 3) := by
    have hp : x 1 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 1) (x 2) (x 5) := by
    have hp : 1 < x 1 * x 2 * x 3 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 3) (pos 5) (ord (show (3 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 2) (x 5) < squaredScore (x 1) (x 3) (x 5) := by
    have hp : 1 < x 1 * x 5 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_gt (pos 1) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 1) (x 3) (x 5) < squaredScore (x 2) (x 3) (x 5) := by
    have hp : 1 < x 3 * x 5 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_gt (pos 3) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 0) (x 2) (x 5) := by
    have hp : x 2 * x 5 * x 0 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0235
    have hh := swap_lt_of_product_lt (pos 2) (pos 5) (pos 0) (pos 3) (ord (show (0 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 5) < squaredScore (x 0) (x 1) (x 5) := by
    have hp : x 0 * x 5 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0125
    have hh := swap_lt_of_product_lt (pos 0) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 5) < squaredScore (x 1) (x 4) (x 5) := by
    have hp : 1 < x 1 * x 5 * x 0 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0145
    have hh := swap_lt_of_product_gt (pos 1) (pos 5) (pos 0) (pos 4) (ord (show (0 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 1) (x 4) (x 5) < squaredScore (x 2) (x 4) (x 5) := by
    have hp : 1 < x 4 * x 5 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_gt (pos 4) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 3) (x 4) (x 5) := by
    have hp : 1 < x 4 * x 5 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 4) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 5), (1, 3, 5), (2, 3, 5), (1, 4, 5), (2, 4, 5), (3, 4, 5)]
  have perm : (fiveTriples 1 2 3 4 5).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

end E827Upper
end

section
/- The sixteen order-chain proofs certify distinct scores on exactly 100
of the 352 enumerated upward-closed four-product sign patterns.
The finite computation and the application to positive real data share
the same table of signed hypotheses. -/
namespace E827.CoveredRegions

open SignPatterns E827Upper

/-- A region places strict signs on the indicated quadruple products. -/
structure Region where
  positive : List Quad
  negative : List Quad

/-- Row i gives the positive and negative arguments of chamber_chain_i. -/
def region : Fin 16 → Region := ![
  ⟨[(1,3,4,6), (2,3,4,5)],
   [(1,2,3,4), (1,2,3,6), (1,2,4,5), (1,2,5,6), (1,3,4,5)]⟩, -- 00
  ⟨[(1,2,5,6), (2,3,4,6), (2,3,5,6), (3,4,5,6)],
   [(1,2,3,6), (1,3,4,6), (2,3,4,5)]⟩, -- 01
  ⟨[(0,3,4,6), (2,3,4,5)],
   [(0,2,3,4), (0,2,3,6), (0,2,4,5), (0,2,5,6), (0,3,4,5)]⟩, -- 02
  ⟨[(0,3,4,6), (1,3,4,5)],
   [(0,1,3,4), (0,1,3,6), (0,1,4,5), (0,1,5,6), (0,3,4,5)]⟩, -- 03
  ⟨[(0,2,5,6), (2,3,4,6), (2,3,5,6), (3,4,5,6)],
   [(0,2,3,6), (0,3,4,6), (2,3,4,5)]⟩, -- 04
  ⟨[(0,2,5,6), (1,2,3,6), (2,3,4,5), (2,3,4,6), (2,3,5,6), (3,4,5,6)],
   [(0,2,3,6), (0,3,4,6), (1,2,3,4), (1,3,4,5)]⟩, -- 05
  ⟨[(0,2,4,6), (1,2,4,5)],
   [(0,1,2,4), (0,1,2,6), (0,1,4,5), (0,1,5,6), (0,2,4,5)]⟩, -- 06
  ⟨[(0,2,3,6), (1,2,3,5)],
   [(0,1,2,3), (0,1,2,6), (0,1,3,4), (0,1,3,5), (0,1,4,6), (0,2,3,4), (0,3,4,5), (1,2,3,4)]⟩, -- 07
  ⟨[(0,2,3,6), (1,2,3,4)],
   [(0,1,2,3), (0,1,2,6), (0,1,3,4), (0,1,4,6), (0,2,3,4)]⟩, -- 08
  ⟨[(0,2,3,6), (1,2,3,5)],
   [(0,1,2,3), (0,1,2,6), (0,1,3,5), (0,1,5,6), (0,2,3,5)]⟩, -- 09
  ⟨[(0,2,3,5), (1,2,3,4)],
   [(0,1,2,3), (0,1,2,5), (0,1,3,4), (0,1,4,5), (0,2,3,4)]⟩, -- 10
  ⟨[(0,1,5,6), (1,3,4,6), (1,3,5,6), (3,4,5,6)],
   [(0,1,3,6), (0,3,4,6), (1,3,4,5)]⟩, -- 11
  ⟨[(0,1,5,6), (1,2,4,6), (1,2,5,6), (2,4,5,6)],
   [(0,1,2,6), (0,2,4,6), (1,2,4,5)]⟩, -- 12
  ⟨[(0,1,5,6), (1,2,3,6), (1,2,5,6), (2,3,5,6)],
   [(0,1,2,6), (0,2,3,6), (1,2,3,5)]⟩, -- 13
  ⟨[(0,1,4,6), (1,2,3,6), (1,2,4,6), (2,3,4,6)],
   [(0,1,2,6), (0,2,3,6), (1,2,3,4)]⟩, -- 14
  ⟨[(0,1,4,5), (1,2,3,5), (1,2,4,5), (2,3,4,5)],
   [(0,1,2,5), (0,2,3,5), (1,2,3,4)]⟩] -- 15

/-- An order ideal is represented by the list of its positive quadruples. -/
def accepts (r : Region) (s : List Quad) : Bool :=
  r.positive.all (fun q => s.contains q) && r.negative.all (fun q => !s.contains q)

def coveredPatterns : List (List Quad) :=
  patterns.filter fun s => (List.finRange 16).any fun i => accepts (region i) s

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem coveredPatterns_count : coveredPatterns.length = 100 := by decide

private theorem mem_from_suffix (pre qs s : List Quad) (hs : s ∈ enumerate pre qs) :
    ∀ q ∈ s, q ∈ qs := by
  induction qs generalizing pre s with
  | nil =>
    have he : s = [] := by simpa [enumerate] using hs
    subst s
    simp
  | cons a qs ih =>
    have pos : ∀ t ∈ (enumerate (a :: pre) qs).map (a :: ·), ∀ q ∈ t, q ∈ a :: qs := by
      intro t ht q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
      rcases List.mem_cons.mp hq with h | h
      · simp [h]
      · exact List.mem_cons_of_mem _ (ih _ _ hr q h)
    unfold enumerate at hs
    split at hs
    · exact pos s hs
    · rcases List.mem_append.mp hs with h | h
      · exact fun q hq => List.mem_cons_of_mem _ (ih _ _ h q hq)
      · exact pos s h

private theorem enumerate_nodup (pre qs : List Quad) (hqs : qs.Nodup) :
    (enumerate pre qs).Nodup := by
  induction qs generalizing pre with
  | nil => simp [enumerate]
  | cons a qs ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hqs
    have pos : ((enumerate (a :: pre) qs).map (a :: ·)).Nodup :=
      List.Nodup.map (fun _ _ h => (List.cons.inj h).2) (ih _ hn)
    rw [enumerate]
    split
    · exact pos
    · apply List.Nodup.append (ih _ hn) pos
      intro s hs ht
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
      exact ha (mem_from_suffix pre qs _ hs a (by simp))

/-- Distinct entries of the enumeration are distinct positive sign patterns. -/
theorem coveredPatterns_nodup : coveredPatterns.Nodup :=
  (enumerate_nodup [] quads (by decide)).filter _

/-- Cardinality after forgetting the enumeration order. -/
theorem coveredPatterns_card : coveredPatterns.toFinset.card = 100 :=
  (List.toFinset_card_of_nodup coveredPatterns_nodup).trans coveredPatterns_count

private theorem region_valid : ∀ i : Fin 16,
    ((region i).positive ++ (region i).negative).all (fun q => quads.contains q) = true := by
  decide

/-- Product of the four indexed squared magnitudes. -/
noncomputable def product (x : Fin 7 → ℝ) (q : Quad) : ℝ :=
  x q.1 * x q.2.1 * x q.2.2.1 * x q.2.2.2

private theorem mem_positives_iff {x : Fin 7 → ℝ} (pos : ∀ i, 0 < x i)
    {q : Quad} (hq : q ∈ quads) :
    q ∈ positives (fun i => Real.log (x i)) ↔ 1 < product x q := by
  have log_eq : total (fun i => Real.log (x i)) q = Real.log (product x q) := by
    unfold total product
    simp [Real.log_mul, (pos _).ne']
  have nonneg : 0 ≤ product x q :=
    mul_nonneg (mul_nonneg (mul_nonneg (pos _).le (pos _).le) (pos _).le) (pos _).le
  simp [positives, hq, log_eq, Real.log_pos_iff nonneg]

/-- Every matched row supplies five strictly increasing indices and the
distinctness of all ten triangle scores. -/
theorem five_of_match (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (gp : ∀ q ∈ quads, product x q ≠ 1) (i : Fin 16)
    (hit : accepts (region i) (positives (fun k => Real.log (x k))) = true) :
    ∃ a b c d e : Fin 7, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      ((fiveTriples a b c d e).map (tripleValue x)).Nodup := by
  obtain ⟨above, belowOne⟩ := Bool.and_eq_true_iff.mp hit
  have yes (q : Quad) (hm : q ∈ (region i).positive) : 1 < product x q := by
    have hq := List.contains_iff_mem.mp (List.all_eq_true.mp (region_valid i) q
      (List.mem_append_left _ hm))
    exact (mem_positives_iff pos hq).mp (List.contains_iff_mem.mp (List.all_eq_true.mp above q hm))
  have no (q : Quad) (hm : q ∈ (region i).negative) : product x q < 1 := by
    have hq := List.contains_iff_mem.mp (List.all_eq_true.mp (region_valid i) q
      (List.mem_append_right _ hm))
    apply lt_of_le_of_ne _ (gp q hq)
    apply le_of_not_gt
    intro hp
    have hn := List.all_eq_true.mp belowOne q hm
    simp at hn
    exact hn ((mem_positives_iff pos hq).mpr hp)
  fin_cases i
  · refine ⟨1, 2, 3, 4, 5, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_00 x pos ord
      (no (1,2,3,4) (by decide)) (no (1,2,3,6) (by decide))
      (no (1,2,4,5) (by decide)) (no (1,2,5,6) (by decide))
      (no (1,3,4,5) (by decide)) (yes (1,3,4,6) (by decide))
      (yes (2,3,4,5) (by decide))
  · refine ⟨2, 3, 4, 5, 6, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_01 x pos ord
      (no (1,2,3,6) (by decide)) (yes (1,2,5,6) (by decide))
      (no (1,3,4,6) (by decide)) (no (2,3,4,5) (by decide))
      (yes (2,3,4,6) (by decide)) (yes (2,3,5,6) (by decide))
      (yes (3,4,5,6) (by decide))
  · refine ⟨0, 2, 3, 4, 5, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_02 x pos ord
      (no (0,2,3,4) (by decide)) (no (0,2,3,6) (by decide))
      (no (0,2,4,5) (by decide)) (no (0,2,5,6) (by decide))
      (no (0,3,4,5) (by decide)) (yes (0,3,4,6) (by decide))
      (yes (2,3,4,5) (by decide))
  · refine ⟨0, 1, 3, 4, 5, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_03 x pos ord
      (no (0,1,3,4) (by decide)) (no (0,1,3,6) (by decide))
      (no (0,1,4,5) (by decide)) (no (0,1,5,6) (by decide))
      (no (0,3,4,5) (by decide)) (yes (0,3,4,6) (by decide))
      (yes (1,3,4,5) (by decide))
  · refine ⟨2, 3, 4, 5, 6, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_04 x pos ord
      (no (0,2,3,6) (by decide)) (yes (0,2,5,6) (by decide))
      (no (0,3,4,6) (by decide)) (no (2,3,4,5) (by decide))
      (yes (2,3,4,6) (by decide)) (yes (2,3,5,6) (by decide))
      (yes (3,4,5,6) (by decide))
  · refine ⟨2, 3, 4, 5, 6, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_05 x pos ord
      (no (0,2,3,6) (by decide)) (yes (0,2,5,6) (by decide))
      (no (0,3,4,6) (by decide)) (no (1,2,3,4) (by decide))
      (yes (1,2,3,6) (by decide)) (no (1,3,4,5) (by decide))
      (yes (2,3,4,5) (by decide)) (yes (2,3,4,6) (by decide))
      (yes (2,3,5,6) (by decide)) (yes (3,4,5,6) (by decide))
  · refine ⟨0, 1, 2, 4, 5, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_06 x pos ord
      (no (0,1,2,4) (by decide)) (no (0,1,2,6) (by decide))
      (no (0,1,4,5) (by decide)) (no (0,1,5,6) (by decide))
      (no (0,2,4,5) (by decide)) (yes (0,2,4,6) (by decide))
      (yes (1,2,4,5) (by decide))
  · refine ⟨0, 1, 2, 3, 4, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_07 x pos ord
      (no (0,1,2,3) (by decide)) (no (0,1,2,6) (by decide))
      (no (0,1,3,4) (by decide)) (no (0,1,3,5) (by decide))
      (no (0,1,4,6) (by decide)) (no (0,2,3,4) (by decide))
      (yes (0,2,3,6) (by decide)) (no (0,3,4,5) (by decide))
      (no (1,2,3,4) (by decide)) (yes (1,2,3,5) (by decide))
  · refine ⟨0, 1, 2, 3, 4, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_08 x pos ord
      (no (0,1,2,3) (by decide)) (no (0,1,2,6) (by decide))
      (no (0,1,3,4) (by decide)) (no (0,1,4,6) (by decide))
      (no (0,2,3,4) (by decide)) (yes (0,2,3,6) (by decide))
      (yes (1,2,3,4) (by decide))
  · refine ⟨0, 1, 2, 3, 5, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_09 x pos ord
      (no (0,1,2,3) (by decide)) (no (0,1,2,6) (by decide))
      (no (0,1,3,5) (by decide)) (no (0,1,5,6) (by decide))
      (no (0,2,3,5) (by decide)) (yes (0,2,3,6) (by decide))
      (yes (1,2,3,5) (by decide))
  · refine ⟨0, 1, 2, 3, 4, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_10 x pos ord
      (no (0,1,2,3) (by decide)) (no (0,1,2,5) (by decide))
      (no (0,1,3,4) (by decide)) (no (0,1,4,5) (by decide))
      (no (0,2,3,4) (by decide)) (yes (0,2,3,5) (by decide))
      (yes (1,2,3,4) (by decide))
  · refine ⟨1, 3, 4, 5, 6, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_11 x pos ord
      (no (0,1,3,6) (by decide)) (yes (0,1,5,6) (by decide))
      (no (0,3,4,6) (by decide)) (no (1,3,4,5) (by decide))
      (yes (1,3,4,6) (by decide)) (yes (1,3,5,6) (by decide))
      (yes (3,4,5,6) (by decide))
  · refine ⟨1, 2, 4, 5, 6, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_12 x pos ord
      (no (0,1,2,6) (by decide)) (yes (0,1,5,6) (by decide))
      (no (0,2,4,6) (by decide)) (no (1,2,4,5) (by decide))
      (yes (1,2,4,6) (by decide)) (yes (1,2,5,6) (by decide))
      (yes (2,4,5,6) (by decide))
  · refine ⟨1, 2, 3, 5, 6, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_13 x pos ord
      (no (0,1,2,6) (by decide)) (yes (0,1,5,6) (by decide))
      (no (0,2,3,6) (by decide)) (no (1,2,3,5) (by decide))
      (yes (1,2,3,6) (by decide)) (yes (1,2,5,6) (by decide))
      (yes (2,3,5,6) (by decide))
  · refine ⟨1, 2, 3, 4, 6, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_14 x pos ord
      (no (0,1,2,6) (by decide)) (yes (0,1,4,6) (by decide))
      (no (0,2,3,6) (by decide)) (no (1,2,3,4) (by decide))
      (yes (1,2,3,6) (by decide)) (yes (1,2,4,6) (by decide))
      (yes (2,3,4,6) (by decide))
  · refine ⟨1, 2, 3, 4, 5, by decide, by decide, by decide, by decide, ?_⟩
    exact chamber_chain_15 x pos ord
      (no (0,1,2,5) (by decide)) (yes (0,1,4,5) (by decide))
      (no (0,2,3,5) (by decide)) (no (1,2,3,4) (by decide))
      (yes (1,2,3,5) (by decide)) (yes (1,2,4,5) (by decide))
      (yes (2,3,4,5) (by decide))

/-- Coverage by the enumerated 100 patterns has a concrete geometric-score consequence. -/
theorem five_of_covered (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (gp : ∀ q ∈ quads, product x q ≠ 1)
    (h : positives (fun k => Real.log (x k)) ∈ coveredPatterns) :
    ∃ a b c d e : Fin 7, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      ((fiveTriples a b c d e).map (tripleValue x)).Nodup := by
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp (List.mem_filter.mp h).2
  exact five_of_match x pos ord gp i hi

end E827.CoveredRegions
end

section
/- The one hundred covered four-product sign patterns yield a five-element
order embedding and five actual Euclidean points of distinct circumradii. -/

namespace E827.CoveredRegions

open SignPatterns E827Upper
open scoped EuclideanGeometry

private theorem scores_agree (a b c : ℝ) : squaredScore a b c = score a b c := by
  unfold squaredScore score
  ring

private theorem quad_strict {q : Quad} (h : q ∈ quads) :
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 := by
  have checked : quads.all (fun q => decide
      (q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp checked q h)

/-- The selection conclusion of `SevenScoreSelection` for points whose
observed four-log sign pattern belongs to `coveredPatterns`. -/
theorem selection_of_covered (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (gp : ∀ i j k l, i < j → j < k → k < l →
      Real.log (x i) + Real.log (x j) + Real.log (x k) + Real.log (x l) ≠ 0)
    (covered : positives (fun i => Real.log (x i)) ∈ coveredPatterns) :
    ∃ e : Fin 5 ↪o Fin 7, (fiveScores (fun i => x (e i))).Nodup := by
  have hprod (q : Quad) (hq : q ∈ quads) : product x q ≠ 1 := by
    intro h
    obtain ⟨h₁,h₂,h₃⟩ := quad_strict hq
    apply gp _ _ _ _ h₁ h₂ h₃
    have hlog := congrArg Real.log h
    simpa [product, Real.log_mul, (pos _).ne'] using hlog
  obtain ⟨a,b,c,d,e,hab,hbc,hcd,hde,hn⟩ := five_of_covered x pos ord hprod covered
  let v : Fin 5 → Fin 7 := ![a,b,c,d,e]
  have hv : StrictMono v := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
    · exact hde
  refine ⟨OrderEmbedding.ofStrictMono v hv, ?_⟩
  change (fiveScores (fun i => x (v i))).Nodup
  have v₀ : v 0 = a := rfl
  have v₁ : v 1 = b := rfl
  have v₂ : v 2 = c := rfl
  have v₃ : v 3 = d := rfl
  have v₄ : v 4 = e := rfl
  simpa only [fiveScores, fiveScoreTriples, fiveTriples, List.map_cons, List.map_nil,
    tripleValue, scores_agree, v₀, v₁, v₂, v₃, v₄] using hn

/-- Geometric form on either branch: a covered sign pattern selects a
five-point subset of the seven original points, with ten distinct radii. -/
theorem good_five_of_covered_parameters (u : Fin 7 → ℝ)
    (hsign : (∀ i, 0 < u i) ∨ (∀ i, u i < 0))
    (ord : StrictMono (fun i => (u i)^2))
    (hg : EuclideanGeometry.InGeneralPosition (Set.range (fun i => point (u i))))
    (covered : positives (fun i => Real.log ((u i)^2)) ∈ coveredPatterns) :
    ∃ T ⊆ Finset.univ.image (fun i => point (u i)), T.card = 5 ∧
      Erdos827.HasDistinctCircumradii T := by
  classical
  have hn (i : Fin 7) : u i ≠ 0 := hsign.elim (fun h => (h i).ne') (fun h => (h i).ne)
  have hp (i : Fin 7) : 0 < (u i)^2 := sq_pos_of_ne_zero (hn i)
  have hu : Function.Injective u := fun _ _ h => ord.injective (congrArg (fun a : ℝ => a^2) h)
  have gp (i j k l : Fin 7) (hij : i < j) (hjk : j < k) (hkl : k < l) :
      Real.log ((u i)^2) + Real.log ((u j)^2) + Real.log ((u k)^2) + Real.log ((u l)^2) ≠ 0 := by
    intro hzero
    have ht : 0 < u i * u j * u k * u l := by
      rcases hsign with h | h
      · exact mul_pos (mul_pos (mul_pos (h i) (h j)) (h k)) (h l)
      · rw [mul_assoc (u i * u j)]
        exact mul_pos (mul_pos_of_neg_of_neg (h i) (h j)) (mul_pos_of_neg_of_neg (h k) (h l))
    apply four_square_product_ne_one hg ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨k,rfl⟩ ⟨l,rfl⟩
      (hu.ne hij.ne) (hu.ne (hij.trans hjk).ne) (hu.ne ((hij.trans hjk).trans hkl).ne)
      (hu.ne hjk.ne) (hu.ne (hjk.trans hkl).ne) (hu.ne hkl.ne) ht
    apply Real.eq_one_of_pos_of_log_eq_zero (by positivity [hp i, hp j, hp k, hp l])
    simpa [Real.log_mul, (hp _).ne'] using hzero
  obtain ⟨e,he⟩ := selection_of_covered (fun i => (u i)^2) hp ord gp covered
  let v : Fin 5 → ℝ := fun i => u (e i)
  have hv : Function.Injective v := hu.comp e.injective
  refine ⟨Finset.univ.image (fun i => point (v i)), ?_, ?_,
    hasDistinctCircumradii_of_fiveScores v (fun i => hn (e i)) hv he⟩
  · intro p h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨e i, Finset.mem_univ _, rfl⟩
  · have hpt : Function.Injective (fun i => point (v i)) := point_injective.comp hv
    rw [Finset.card_image_of_injective _ hpt]
    simp

end E827.CoveredRegions
end

#print axioms E827.CoveredRegions.good_five_of_covered_parameters
#print axioms E827.CoveredRegions.coveredPatterns_card
#print axioms E827.good_five_on_hyperbola_of_seven
