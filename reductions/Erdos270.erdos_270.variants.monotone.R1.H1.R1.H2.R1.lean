import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1

/-!
# Finite diagonal bands in the slow branch of Erdős 270

Write D_n=(2n)!/n!. At a lag-two return f(m+2)=m, multiplying the
tail after m+1 by D_m leaves a quantity strictly between zero and one.
The term at m+1 has a denominator dividing D_m by the preceding
lag-two bound, so rationality precludes all sufficiently late returns.

H1 gives a separate restriction for every fixed width H, using polynomial
division over the denominator chain D_n. H2 restricts the remaining
irrationality question both to lag at least three and to functions which
must exit every fixed-width band within a bounded number of steps.

Original question and references: https://www.erdosproblems.com/270 .
The diagonal normalization for f(n)=n appears in V. Kovač's July 2026
forum comment at https://www.erdosproblems.com/forum/thread/270#post-7469 .
-/

namespace OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1_H2_R1
open Finset Filter OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1

/-- Every sufficiently late interval of the specified length contains an
order whose lag exceeds the fixed band width H. -/
def H1 : Prop := ∀ f : ℕ → ℕ, Monotone f → (∀ᶠ n in atTop, f n ≤ n) →
  ∀ a : ℚ, (a:ℝ) = Erdos270.series f → ∀ H : ℕ,
    ∀ᶠ n : ℕ in atTop, ∃ j < (H+1)^H+H+1, f (n+j+1)+H < n+j+1

/-- The remaining orders have lag at least three and exit each fixed band
within the stated interval length. -/
def H2 : Prop := ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop →
  (∀ᶠ n in atTop, f n+3 ≤ n) →
  (∀ H : ℕ, ∀ᶠ n : ℕ in atTop, ∃ j < (H+1)^H+H+1, f (n+j+1)+H < n+j+1) →
  Irrational (Erdos270.series f)

/-- On using the preceding diagonal denominator, a lag-two return has a
strictly positive scaled tail below one. The length is frozen at its value
at the return, with the upper bound tending to one half. -/
lemma shifted_lag_two_bounds {f : ℕ → ℕ} (hm : Monotone f) {m : ℕ} (hm5 : 5 ≤ m)
    (ret : f (m+2)=m) :
    let u (j : ℕ) : ℝ := ((m+1).ascFactorial m : ℝ) *
      (((m+1+j+2).ascFactorial (f (m+1+j+1)) : ℝ)⁻¹)
    Summable u ∧ 0 < (∑' j, u j) ∧ (∑' j, u j) < 1 := by
  let denom := (fun (m k : ℕ) => (m+1).ascFactorial k)
  let term := (fun (f : ℕ → ℕ) (i : ℕ) => (((i+2).ascFactorial (f (i+1)) : ℝ)⁻¹))
  let k := m-1
  have hk : 0<k := by dsimp [k]; omega
  have kl : k+1=m := by dsimp [k]; omega
  have kr : (k:ℝ)+1=m := by exact_mod_cast kl
  have posk : 0<(k:ℝ) := by exact_mod_cast hk
  obtain ⟨sm,le⟩ := frozen_tail_bound hm (denom m m) (m+1) k hk (by simpa [kl] using ret.ge)
  have p0 : 0<(denom m m : ℝ) := by exact_mod_cast denom_pos m m
  have pd : 0<(denom (m+2) k : ℝ) := by exact_mod_cast denom_pos _ _
  have d1 : denom m m = (m+1)*denom (m+1) k := by
    calc denom m m = denom m (k+1) := by rw [kl]
         _ = (m+1)*denom (m+1) k := (Nat.succ_ascFactorial (m+1) k).symm
  have d2 : (m+2)*denom (m+2) k = (2*m+1)*denom (m+1) k := by
    calc (m+2)*denom (m+2) k = denom (m+1) (k+1) := Nat.succ_ascFactorial (m+2) k
         _ = (m+2+k)*denom (m+1) k := rfl
         _ = (2*m+1)*denom (m+1) k := by rw [show m+2+k=2*m+1 by omega]
  have dh : (2*(m:ℝ)+1)*denom m m = (m+1)*(m+2)*denom (m+2) k := by
    exact_mod_cast (show (2*m+1)*denom m m=(m+1)*(m+2)*denom (m+2) k by
      rw [Nat.mul_assoc,d2,d1]; ring)
  have m5 : (5:ℝ) ≤ m := by exact_mod_cast hm5
  have scalar : ((m:ℝ)+1)*(m+2)<k*(2*m+1) := by
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)-5 by linarith) (show 0 ≤ (m:ℝ)+1 by linarith)]
  have strict : (denom m m : ℝ)/k*(denom (m+2) k : ℝ)⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one pd,div_lt_iff₀ posk]
    apply (lt_of_mul_lt_mul_left (a := 2*(m:ℝ)+1) · (by positivity))
    nlinarith [mul_lt_mul_of_pos_right scalar pd]
  refine ⟨sm,sm.tsum_pos (fun j => by positivity) 0 ?_,le.trans_lt strict⟩
  exact mul_pos p0 (inv_pos.mpr (by exact_mod_cast denom_pos _ _))

/-- A monotone function giving a rational series and eventually lagging by
two must eventually lag by at least three. No assumption of divergent
growth is required for this implication. -/
theorem eventually_lag_three_of_lag_two {f : ℕ → ℕ} (hm : Monotone f)
    (slow2 : ∀ᶠ i in atTop, f i+2 ≤ i) (a : ℚ) (ha : (a:ℝ)=Erdos270.series f) :
    ∀ᶠ i in atTop, f i+3 ≤ i := by
  let denom := (fun (m k : ℕ) => (m+1).ascFactorial k)
  let term := (fun (f : ℕ → ℕ) (i : ℕ) => (((i+2).ascFactorial (f (i+1)) : ℝ)⁻¹))
  have slow : ∀ᶠ i in atTop, f i ≤ i := slow2.mono fun i h => by omega
  obtain ⟨K,hK⟩ := eventually_atTop.mp slow2
  have block : ∀ᶠ m in atTop, f (m+2) ≠ m := by
    filter_upwards [eventually_tail_integer slow a ha, eventually_ge_atTop K,
      eventually_ge_atTop (5:ℕ)] with m integral hbig hm5
    intro ret
    obtain ⟨sm,pos,lt⟩ := shifted_lag_two_bounds hm hm5 ret
    change Summable (fun j => (denom m m:ℝ)*term f (m+1+j)) at sm
    change 0 < ∑' j, (denom m m:ℝ)*term f (m+1+j) at pos
    change (∑' j, (denom m m:ℝ)*term f (m+1+j)) < 1 at lt
    have sm' : Summable (fun j => (denom m m:ℝ)*term f (m+j)) := by
      apply (summable_nat_add_iff 1).mp
      simpa only [Nat.add_assoc,Nat.add_comm 1] using sm
    obtain ⟨z,hz⟩ := integral sm'
    have d1 : denom m m = (m+1)*denom (m+1) (m-1) := by
      calc denom m m = denom m ((m-1)+1) := by rw [show m-1+1=m by omega]
           _ = (m+1)*denom (m+1) (m-1) := (Nat.succ_ascFactorial (m+1) (m-1)).symm
    have len := hK (m+1) (by omega)
    have hd : denom (m+1) (f (m+1)) ∣ denom m m := by
      rw [d1]
      exact (denom_length_dvd (m+1) (by omega : f (m+1) ≤ m-1)).trans (dvd_mul_left _ _)
    obtain ⟨q,hq⟩ := hd
    have term0 : (denom m m:ℝ)*term f m=q := by
      change (denom m m : ℝ) * (denom (m+1) (f (m+1)) : ℝ)⁻¹ = q
      rw [hq, Nat.cast_mul]
      field_simp [show (denom (m+1) (f (m+1)) : ℝ) ≠ 0 by exact_mod_cast (denom_pos _ _).ne']
    change (∑' j, (denom m m:ℝ)*term f (m+j)) = (z:ℝ) at hz
    have step := sm'.tsum_eq_zero_add
    simp only [Nat.add_zero] at step
    rw [hz,term0] at step
    have sub : (∑' j, (denom m m : ℝ)*term f (m+1+j)) = ((z-(q:ℤ):ℤ):ℝ) := by
      push_cast
      rw [show (fun j => (denom m m : ℝ)*term f (m+1+j)) =
        (fun j => (denom m m : ℝ)*term f (m+(j+1))) by funext j; rw [Nat.add_assoc,Nat.add_comm 1]]
      linarith
    rw [sub] at pos lt
    have hz0 : 0<z-(q:ℤ) := by exact_mod_cast pos
    have hz1 : z-(q:ℤ)<1 := by exact_mod_cast lt
    omega
  obtain ⟨N,hN⟩ := eventually_atTop.mp block
  filter_upwards [slow2,eventually_ge_atTop (N+2)] with i hi hn
  have ne := hN (i-2) (by omega)
  rw [show i-2+2=i by omega] at ne
  omega

theorem main : H1 → H2 → OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1.H2 := by
  intro band residual f hm unbounded lagTwo
  rintro ⟨a,ha⟩
  have slow : ∀ᶠ n in atTop, f n ≤ n := lagTwo.mono fun n hn => by omega
  exact residual f hm unbounded (eventually_lag_three_of_lag_two hm lagTwo a ha)
    (band f hm slow a ha) ⟨a,ha⟩

end OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1_H2_R1
