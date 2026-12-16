module

public import RicciVerification.HopfBlowupCharts
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual real Frechet derivatives of the normalized Hopf blowup map. -/
@[expose] public section
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.HopfBlowup
noncomputable section

def horizontalLift {m : ℕ} (κ : ℝ) (v : Horizontal m) : Compact.HopfAmbient m :=
  WithLp.toLp 2 (Fin.cons 0 (fun j => (Real.sqrt κ : ℂ) * v j))

@[simp] theorem horizontalLift_zero {m : ℕ} (κ : ℝ) (v : Horizontal m) :
    horizontalLift κ v 0 = 0 := rfl
@[simp] theorem horizontalLift_succ {m : ℕ} (κ : ℝ) (v : Horizontal m) (j : Fin m) :
    horizontalLift κ v j.succ = (Real.sqrt κ : ℂ) * v j := rfl

def horizontalLinear (m : ℕ) (κ : ℝ) : Horizontal m →L[ℝ] Compact.HopfAmbient m :=
  LinearMap.toContinuousLinearMap {
    toFun := horizontalLift κ
    map_add' := by
      intro u v
      ext j
      refine Fin.cases ?_ (fun i => ?_) j
      · change (0 : ℂ) = 0 + 0
        ring
      · change (Real.sqrt κ : ℂ) * (u i + v i) =
          (Real.sqrt κ : ℂ) * u i + (Real.sqrt κ : ℂ) * v i
        ring
    map_smul' := by
      intro r v
      ext j
      refine Fin.cases ?_ (fun i => ?_) j
      · change (0 : ℂ) = r • (0 : ℂ)
        simp
      · change (Real.sqrt κ : ℂ) * (r • v i) = r • ((Real.sqrt κ : ℂ) * v i)
        simp only [Complex.real_smul]
        ring }

 theorem affineVector_eq_add {m : ℕ} (κ : ℝ) (w : Horizontal m) :
    affineVector κ w = affineVector κ (0 : Horizontal m) + horizontalLinear m κ w := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · change (1 : ℂ) = 1 + 0
    ring
  · change (Real.sqrt κ : ℂ) * w i = (Real.sqrt κ : ℂ) * 0 + (Real.sqrt κ : ℂ) * w i
    ring

 theorem hasFDerivAt_affineVector {m : ℕ} (κ : ℝ) (w : Horizontal m) :
    HasFDerivAt (affineVector κ) (horizontalLinear m κ) w := by
  have h := ((horizontalLinear m κ).hasFDerivAt (x := w)).const_add
    (affineVector κ (0 : Horizontal m))
  convert h using 1
  funext v
  exact affineVector_eq_add κ v

 theorem hasFDerivAt_denominator {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (w : Horizontal m) :
    HasFDerivAt (denominator κ)
      ((κ / denominator κ w) • innerSL ℝ w) w := by
  have hn := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hu := (hn.const_mul κ).const_add 1
  have hs := hu.sqrt (by positivity : 1 + κ * ‖w‖ ^ 2 ≠ 0)
  convert! hs using 1
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, denominator]
  ring

 theorem denominator_fderiv_apply {m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (w v : Horizontal m) :
    fderiv ℝ (denominator κ) w v = κ * inner ℝ w v / denominator κ w := by
  rw [(hasFDerivAt_denominator hκ w).fderiv]
  change (κ / denominator κ w) * inner ℝ w v = _
  ring

 theorem hasDerivAt_phase (κ z0 : ℝ) :
    HasDerivAt (phase κ) (phase κ z0 * ((2*κ : ℝ) : ℂ) * Complex.I) z0 := by
  have h := (((hasDerivAt_id z0).const_mul (2*κ)).ofReal_comp.mul_const Complex.I).cexp
  unfold phase
  simpa only [id_eq, mul_one, mul_assoc] using h

#print axioms hasFDerivAt_affineVector
#print axioms hasFDerivAt_denominator
#print axioms hasDerivAt_phase

end
end RicciVerification.HopfBlowup
