module

public import RicciVerification.CompactMeridian
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual constant Berger metrics on the canonical Hopf sphere

The positive parameters `A` and `B` are squared horizontal and vertical
lengths. The metric is constructed by pulling back a globally positive
ambient metric along the actual sphere inclusion. Its pairing on the
unit sphere is `A * round + (B - A) * eta ⊗ eta`, with the paper's
normalization `eta = Im ⟪z,dz⟫`. No curvature statement is assumed here.

The ambient positive extension and its proof follow the same construction
as `Compact.tensor` and `Compact.ambientMetric` in this project, using
Mathlib's coercivity and Tau Ceti's actual Riemannian pullback.
-/

@[expose] public section

open Bundle TauCeti.Manifold
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Berger

noncomputable section

open Compact
attribute [local instance] Compact.hopfDimension

def ambientEta {m : ℕ} (q : HopfAmbient m) : HopfAmbient m →L[ℝ] ℝ :=
  innerSL ℝ (Complex.I • q)

@[simp] theorem ambientEta_apply {m : ℕ} (q v : HopfAmbient m) :
    ambientEta q v = inner ℝ (Complex.I • q) v := rfl

def ambientHorizontal {m : ℕ} (q v : HopfAmbient m) : HopfAmbient m :=
  v - ambientEta q v • (Complex.I • q)

def ambientRound (m : ℕ) : HopfAmbient m →L[ℝ] HopfAmbient m →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ (HopfAmbient m))
    (ContinuousLinearMap.id ℝ (HopfAmbient m))

def ambientTensor {m : ℕ} (A B : ℝ) (q : HopfAmbient m) :
    HopfAmbient m →L[ℝ] HopfAmbient m →L[ℝ] ℝ :=
  A • ambientRound m +
    (A * (inner ℝ (Complex.I • q) (Complex.I • q) - 2) + B) •
      Cartesian.squareCovector (ambientEta q)

theorem ambientTensor_apply {m : ℕ} (A B : ℝ) (q v w : HopfAmbient m) :
    ambientTensor A B q v w = A * inner ℝ v w +
      (A * (inner ℝ (Complex.I • q) (Complex.I • q) - 2) + B) *
        (ambientEta q v * ambientEta q w) := by
  simp [ambientTensor, ambientRound, ContinuousLinearMap.bilinearComp_apply,
    Cartesian.squareCovector_apply, smul_eq_mul]

theorem ambientTensor_decomposition {m : ℕ} (A B : ℝ) (q v w : HopfAmbient m) :
    ambientTensor A B q v w =
      A * inner ℝ (ambientHorizontal q v) (ambientHorizontal q w) +
        B * (ambientEta q v * ambientEta q w) := by
  rw [ambientTensor_apply]
  simp only [ambientHorizontal, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, ambientEta_apply]
  rw [real_inner_comm v (Complex.I • q)]
  ring

theorem ambientTensor_positive {m : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (q v : HopfAmbient m) (hv : v ≠ 0) : 0 < ambientTensor A B q v v := by
  rw [ambientTensor_decomposition]
  have hn := mul_nonneg hA.le (real_inner_self_nonneg (x := ambientHorizontal q v))
  by_cases hη : ambientEta q v = 0
  · have hh : ambientHorizontal q v = v := by simp [ambientHorizontal, hη]
    rw [hh, hη, mul_zero, mul_zero, add_zero]
    exact mul_pos hA (real_inner_self_pos.mpr hv)
  · have hz := mul_pos hB (mul_self_pos.mpr hη)
    exact add_pos_of_nonneg_of_pos hn hz

theorem ambientTensor_symmetric {m : ℕ} (A B : ℝ) (q v w : HopfAmbient m) :
    ambientTensor A B q v w = ambientTensor A B q w v := by
  rw [ambientTensor_apply, ambientTensor_apply, real_inner_comm v w]
  ring

theorem ambientTensor_contDiff (m : ℕ) (A B : ℝ) :
    ContDiff ℝ ∞ (@ambientTensor m A B) := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_clm_apply_iff]
  intro w
  simp only [ambientTensor_apply]
  have hJ : ContDiff ℝ ∞ (fun q : HopfAmbient m => Complex.I • q) :=
    ContDiff.const_smul Complex.I contDiff_id
  have hJJ := hJ.inner ℝ hJ
  have hηv : ContDiff ℝ ∞ (fun q : HopfAmbient m => ambientEta q v) :=
    hJ.inner ℝ contDiff_const
  have hηw : ContDiff ℝ ∞ (fun q : HopfAmbient m => ambientEta q w) :=
    hJ.inner ℝ contDiff_const
  fun_prop

def ambientMetric (m : ℕ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ContMDiffRiemannianMetric 𝓘(ℝ, HopfAmbient m) ∞ (HopfAmbient m)
      (fun q : HopfAmbient m => TangentSpace 𝓘(ℝ, HopfAmbient m) q) :=
  Cartesian.metricFromCoercive (ambientTensor A B) (ambientTensor_contDiff m A B)
    (ambientTensor_symmetric A B)
    (fun q => Cartesian.positive_isCoercive _ (ambientTensor_positive hA hB q))

theorem ambientMetric_inner {m : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (q : HopfAmbient m) (v w : TangentSpace 𝓘(ℝ, HopfAmbient m) q) :
    (ambientMetric m A B hA hB).inner q v w = ambientTensor A B q
      (tangentSpaceCastModel 𝓘(ℝ, HopfAmbient m) q v)
      (tangentSpaceCastModel 𝓘(ℝ, HopfAmbient m) q w) := rfl

/-- The actual smooth Berger metric on the canonical unit Hopf sphere. -/
def riemannianMetric (m : ℕ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ContMDiffRiemannianMetric (𝓡 (2 * m + 1)) ∞
      (EuclideanSpace ℝ (Fin (2 * m + 1)))
      (fun z : HopfSphere m => TangentSpace (𝓡 (2 * m + 1)) z) :=
  (ambientMetric m A B hA hB).pullback Subtype.val
    (by simpa using (contMDiff_coe_sphere (n := 2 * m + 1) (m := ∞)))
    (fun z => TauCeti.injective_mvfderiv_iff.mp
      (injective_mvfderiv_subtypeVal_sphere (n := 2 * m + 1) z))

theorem riemannianMetric_inner {m : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (z : HopfSphere m) (v w : TangentSpace (𝓡 (2 * m + 1)) z) :
    (riemannianMetric m A B hA hB).inner z v w =
      A * inner ℝ (hopfInclusionTangent z v) (hopfInclusionTangent z w) +
        (B - A) * (hopfOneForm z v * hopfOneForm z w) := by
  rw [riemannianMetric, ContMDiffRiemannianMetric.pullback_inner, ambientMetric_inner]
  change ambientTensor A B (z : HopfAmbient m)
    (hopfInclusionTangent z v) (hopfInclusionTangent z w) = _
  rw [ambientTensor_apply, hopfCircle_inner_self]
  simp only [ambientEta_apply, hopfOneForm]
  ring

theorem riemannianMetric_inner_horizontal {m : ℕ} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (z : HopfSphere m)
    (v w : TangentSpace (𝓡 (2 * m + 1)) z) :
    (riemannianMetric m A B hA hB).inner z v w =
      A * hopfHorizontalForm z v w + B * (hopfOneForm z v * hopfOneForm z w) := by
  rw [riemannianMetric_inner]
  unfold hopfHorizontalForm
  ring

end
end RicciVerification.Berger
