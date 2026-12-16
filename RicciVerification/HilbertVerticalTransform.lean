module

public import RicciVerification.HilbertVerticalFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite central Fourier transform intertwines the actual right
translations with the genuine fiber operators. The final pointwise estimate
is stated entirely using Fourier transforms of actual lattice differences. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal

namespace RicciVerification.HilbertVertical

noncomputable section

theorem centralSlices_latticeShift {m : ℕ} (g : Lattice.Point m)
    (f : Lattice.Point m →₀ ℂ) (q : HorizontalIndex m) :
    centralSlices (latticeShift g f) q =
      centralShift (g.z + ∑ j, q.1 j * g.y j) (centralSlices f (q + (g.x, g.y))) := by
  ext z
  simp only [centralSlices_apply, latticeShift_apply, centralShift_apply]
  congr 1
  apply Lattice.Point.ext
  · funext j; simp
  · funext j; simp
  · simp [add_assoc]

theorem trigPolynomial_centralShift (T : ℝ) (c : ℤ) (a : ℤ →₀ ℂ) (x : AddCircle T) :
    trigPolynomial T (centralShift c a) x =
      AddCircle.fourier (T := T) (-c) x * trigPolynomial T a x := by
  classical
  have he (z : ℤ) : (Equiv.addRight c).symm z = z + (-c) := rfl
  simp only [trigPolynomial, centralShift, Finsupp.sum_equivMapDomain]
  simp only [Finsupp.sum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [he, AddCircle.fourier_add]
  ring

theorem character_coe (z : ℤ) (θ : ℝ) :
    AddCircle.fourier (T := circlePeriod) z (θ : FrequencyCircle) = phase ((z : ℝ) * θ) := by
  rw [AddCircle.fourier_coe_apply, phase]
  congr 1
  dsimp [circlePeriod]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp]

theorem character_neg_coe (c : ℤ) (θ : ℝ) :
    AddCircle.fourier (T := circlePeriod) (-c) (θ : FrequencyCircle) = thetaPhase θ c := by
  rw [character_coe, thetaPhase]
  congr 1
  push_cast
  ring

theorem fourierFiber_intertwines {m : ℕ} (g : Lattice.Point m)
    (f : Lattice.Point m →₀ ℂ) (θ : ℝ) :
    fourierFiber (latticeShift g f) (θ : FrequencyCircle) =
      fiberOperator θ g (fourierFiber f (θ : FrequencyCircle)) := by
  ext q
  rw [fourierFiber_apply, centralSlices_latticeShift, trigPolynomial_centralShift,
    character_neg_coe, fiberOperator_apply, fourierFiber_apply]

theorem fourier_difference_intertwines {m : ℕ} (g : Lattice.Point m)
    (f : Lattice.Point m →₀ ℂ) (θ : ℝ) :
    fourierFiber (latticeShift g f - f) (θ : FrequencyCircle) =
      fiberOperator θ g (fourierFiber f (θ : FrequencyCircle)) -
        fourierFiber f (θ : FrequencyCircle) := by
  rw [fourierFiber_sub, ContinuousMap.sub_apply, fourierFiber_intertwines]

theorem norm_phase_neg_sub_one (s : ℝ) : ‖phase (-s) - 1‖ = ‖phase s - 1‖ := by
  simp only [phase, Complex.norm_exp_I_mul_ofReal_sub_one, neg_div, Real.sin_neg, mul_neg,
    norm_neg]

theorem thetaPhase_nat_norm (θ : ℝ) (k : ℕ) :
    ‖thetaPhase θ (k : ℤ) - 1‖ = ‖phase ((k : ℝ) * θ) - 1‖ := by
  simp only [thetaPhase, Int.cast_natCast]
  rw [show -θ * (k : ℝ) = -((k : ℝ) * θ) by ring, norm_phase_neg_sub_one]

theorem fourier_center_difference_sq {m : ℕ} (f : Lattice.Point m →₀ ℂ)
    (θ : ℝ) (k : ℕ) :
    ‖fourierFiber (latticeShift (Z m (k : ℤ)) f - f) (θ : FrequencyCircle)‖^2 =
      ‖phase ((k : ℝ) * θ) - 1‖^2 * ‖fourierFiber f (θ : FrequencyCircle)‖^2 := by
  rw [fourier_difference_intertwines, fiber_center]
  have he : thetaPhase θ (k : ℤ) • fourierFiber f (θ : FrequencyCircle) -
      fourierFiber f (θ : FrequencyCircle) =
        (thetaPhase θ (k : ℤ) - 1) • fourierFiber f (θ : FrequencyCircle) := by
    simp [sub_smul]
  rw [he, norm_smul, mul_pow, thetaPhase_nat_norm]

/-- A pointwise estimate for every circle frequency, written using only
actual finite lattice differences and their constructed Fourier transform. -/
theorem finite_vertical_pointwise {m : ℕ} (f : Lattice.Point m →₀ ℂ)
    (j : Fin m) (K : ℕ) (x : FrequencyCircle) :
    (∑ k ∈ Finset.Ioc 0 K,
      ‖fourierFiber (latticeShift (Z m (k : ℤ)) f - f) x‖^2 / (k : ℝ)^2) ≤
      4608 * (‖fourierFiber (latticeShift (X j 1) f - f) x‖^2 +
        ‖fourierFiber (latticeShift (Y j 1) f - f) x‖^2) := by
  let t := AddCircle.equivIoc circlePeriod (-Real.pi) x
  let θ : ℝ := t
  have hcoe : (θ : FrequencyCircle) = x :=
    AddCircle.coe_equivIoc (p := circlePeriod) (a := -Real.pi)
  have ht := t.property
  have hθ : |θ| ≤ 4 := by
    dsimp [circlePeriod] at ht
    rw [abs_le]
    constructor <;> dsimp [θ] <;> linarith [Real.pi_le_four, ht.1, ht.2]
  rw [← hcoe]
  have hleft : (∑ k ∈ Finset.Ioc 0 K,
      ‖fourierFiber (latticeShift (Z m (k : ℤ)) f - f) (θ : FrequencyCircle)‖^2 / (k : ℝ)^2) =
        (∑ k ∈ Finset.Ioc 0 K, modeTerm θ k) * ‖fourierFiber f (θ : FrequencyCircle)‖^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [fourier_center_difference_sq]
    dsimp [modeTerm]
    ring
  rw [hleft, fourier_difference_intertwines, fourier_difference_intertwines]
  exact fiber_weighted_estimate θ hθ j (fourierFiber f (θ : FrequencyCircle)) K

#print axioms fourierFiber_intertwines
#print axioms finite_vertical_pointwise

end
end RicciVerification.HilbertVertical
