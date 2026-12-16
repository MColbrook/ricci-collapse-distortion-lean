module

public import RicciVerification.HopfBlowup
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Native smoothness and finite-period injectivity of the actual source
Hopf blowup map. This is a geometric map, before any convergence assertion. -/
@[expose] public section
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.HopfBlowup
noncomputable section
attribute [local instance] Compact.hopfDimension

 theorem sphereMap_contMDiff {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) :
    ContMDiff 𝓘(ℝ, Coordinates m) (𝓡 (2*m+1)) ∞ (sphereMap (m := m) κ hκ) := by
  exact (contDiff_ambientMap hκ).contMDiff.codRestrict_sphere
    (fun q : Coordinates m => (sphereMap κ hκ q).property)

@[simp] theorem ambientMap_zero {m : ℕ} (κ : ℝ) (q : Coordinates m) :
    ambientMap κ q 0 = phase κ q.2 * ((denominator κ q.1)⁻¹ : ℝ) := by
  change phase κ q.2 * (((denominator κ q.1)⁻¹ : ℝ) * affineVector κ q.1 0) = _
  rw [affineVector_zero, mul_one]

@[simp] theorem ambientMap_succ {m : ℕ} (κ : ℝ) (q : Coordinates m) (j : Fin m) :
    ambientMap κ q j.succ =
      phase κ q.2 * ((denominator κ q.1)⁻¹ : ℝ) * (Real.sqrt κ : ℂ) * q.1 j := by
  change phase κ q.2 * (((denominator κ q.1)⁻¹ : ℝ) * affineVector κ q.1 j.succ) = _
  rw [affineVector_succ]
  ring

 theorem phase_ne_zero (κ z0 : ℝ) : phase κ z0 ≠ 0 := Complex.exp_ne_zero _

 theorem ambientMap_zero_ne {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (q : Coordinates m) :
    ambientMap κ q 0 ≠ 0 := by
  rw [ambientMap_zero]
  exact mul_ne_zero (phase_ne_zero κ q.2) (by
    simpa only [ne_eq, inv_eq_zero, Complex.ofReal_eq_zero] using (denominator_pos hκ q.1).ne')

/-- The projective affine coordinate recovers exactly sqrt(kappa)*w. -/
 theorem affine_ratio {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (q : Coordinates m) (j : Fin m) :
    ambientMap κ q j.succ / ambientMap κ q 0 = (Real.sqrt κ : ℂ) * q.1 j := by
  rw [ambientMap_succ, ambientMap_zero]
  field_simp [phase_ne_zero κ q.2, (denominator_pos hκ q.1).ne']

 theorem horizontal_of_map_eq {m : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {q r : Coordinates m} (heq : ambientMap κ q = ambientMap κ r) : q.1 = r.1 := by
  ext j
  have h := congrArg (fun z : Compact.HopfAmbient m => z j.succ / z 0) heq
  rw [affine_ratio hκ.le, affine_ratio hκ.le] at h
  exact mul_left_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr hκ).ne') h

 theorem phase_of_map_eq {m : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {q r : Coordinates m} (heq : ambientMap κ q = ambientMap κ r) :
    phase κ q.2 = phase κ r.2 := by
  have hw := horizontal_of_map_eq hκ heq
  have h := congrArg (fun z : Compact.HopfAmbient m => z 0) heq
  rw [ambientMap_zero, ambientMap_zero, hw] at h
  exact mul_right_cancel₀ (by exact_mod_cast (inv_ne_zero (denominator_pos hκ.le r.1).ne')) h

/-- Injectivity on every central interval shorter than the source period
pi/kappa; no bound on the horizontal coordinate is needed. -/
 theorem sphereMap_injOn_central_interval {m : ℕ} {κ a b : ℝ}
    (hκ : 0 < κ) (hperiod : κ * (b-a) < Real.pi) :
    Set.InjOn (sphereMap (m := m) κ hκ.le) {q | q.2 ∈ Set.Icc a b} := by
  intro q hq r hr heq
  have ha : ambientMap κ q = ambientMap κ r := congrArg Subtype.val heq
  have hw := horizontal_of_map_eq hκ ha
  have hphase := phase_of_map_eq hκ ha
  have hc : Circle.exp (2*κ*q.2) = Circle.exp (2*κ*r.2) := by
    apply Subtype.ext
    exact hphase
  have hscaled : 2*κ*q.2 = 2*κ*r.2 :=
    Circle.exp_injOn_Icc (a := 2*κ*a) (b := 2*κ*b) (by nlinarith)
      ⟨by nlinarith [hq.1], by nlinarith [hq.2]⟩
      ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩ hc
  exact Prod.ext hw (by nlinarith)

#print axioms sphereMap_contMDiff
#print axioms affine_ratio
#print axioms sphereMap_injOn_central_interval

end
end RicciVerification.HopfBlowup
