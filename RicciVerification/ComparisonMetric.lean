module

public import RicciVerification.CompactMetricCoordinates
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Genuine global comparison metric k_S of Proposition 5.2.
The first factor has the exact same smooth latitude tensor as g_S;
the second factor is the actual canonical unit round sphere. The product
metric and ambient pullback are canonical checked Riemannian constructions.
No curvature, distance or Euclidean embedding conclusion is assumed. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

namespace RicciVerification.Comparison
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension

abbrev PoleAmbient := Compact.PoleAmbient
abbrev PoleSphere := Compact.PoleSphere
abbrev Manifold := Compact.Manifold
abbrev model := Compact.model

def poleToAmbient (p : ℕ) : PoleAmbient p →L[ℝ] Compact.Ambient p 0 :=
  (ContinuousLinearMap.id ℝ (PoleAmbient p)).prod 0

@[simp] theorem poleToAmbient_apply {p : ℕ} (q : PoleAmbient p) :
    poleToAmbient p q = (q, 0) := rfl

def poleCoordinate (p : ℕ) : PoleAmbient p →L[ℝ] ℝ :=
  (Compact.firstCoordinate p 0 0).comp (poleToAmbient p)

@[simp] theorem poleCoordinate_apply {p : ℕ} (q : PoleAmbient p) :
    poleCoordinate p q = q 0 := rfl

def poleRound (p : ℕ) : PoleAmbient p →L[ℝ] PoleAmbient p →L[ℝ] ℝ :=
  (Compact.poleRound p 0).bilinearComp (poleToAmbient p) (poleToAmbient p)

theorem poleRound_apply {p : ℕ} (v w : PoleAmbient p) :
    poleRound p v w = inner ℝ v w := by
  simp [poleRound, Compact.poleRound, ContinuousLinearMap.bilinearComp_apply]

def poleTensor {p : ℕ} (S : ℝ) (q : PoleAmbient p) :
    PoleAmbient p →L[ℝ] PoleAmbient p →L[ℝ] ℝ :=
  (S^2 * Compact.D S (poleToAmbient p q)) • poleRound p +
    (S^4 * Compact.K S (poleToAmbient p q)) • Cartesian.squareCovector (poleCoordinate p)

theorem poleTensor_apply {p : ℕ} (S : ℝ) (q v w : PoleAmbient p) :
    poleTensor S q v w =
      (S^2 * Compact.D S (q, (0 : Compact.HopfAmbient 0))) * inner ℝ v w +
      (S^4 * Compact.K S (q, (0 : Compact.HopfAmbient 0))) * (v 0 * w 0) := by
  simp [poleTensor, poleRound_apply, Cartesian.squareCovector_apply, smul_eq_mul]

theorem poleTensor_positive {p : ℕ} {S : ℝ} (hS : 0 < S)
    (q v : PoleAmbient p) (hv : v ≠ 0) : 0 < poleTensor S q v v := by
  rw [poleTensor_apply]
  have hp := mul_pos (pow_pos hS 2) (Compact.D_pos S (q, (0 : Compact.HopfAmbient 0)))
  have hk : 0 ≤ S^4 * Compact.K S (q, (0 : Compact.HopfAmbient 0)) :=
    mul_nonneg (pow_nonneg hS.le 4) (Compact.K_pos S (q, (0 : Compact.HopfAmbient 0))).le
  have hfirst := mul_pos hp (real_inner_self_pos.mpr hv)
  have hlast := mul_nonneg hk (mul_self_nonneg (v 0))
  linarith

theorem poleTensor_symmetric {p : ℕ} (S : ℝ) (q v w : PoleAmbient p) :
    poleTensor S q v w = poleTensor S q w v := by
  rw [poleTensor_apply, poleTensor_apply, real_inner_comm]
  ring

theorem poleTensor_contDiff (p : ℕ) (S : ℝ) : ContDiff ℝ ∞ (@poleTensor p S) := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_clm_apply_iff]
  intro w
  simp only [poleTensor_apply]
  have hd := (Compact.D_contDiff p 0 S).comp (poleToAmbient p).contDiff
  have hk := (Compact.K_contDiff p 0 S).comp (poleToAmbient p).contDiff
  convert! ((contDiff_const.mul hd).mul contDiff_const).add
      ((contDiff_const.mul hk).mul contDiff_const) using 1 <;> rfl

def poleAmbientMetric (p : ℕ) (S : ℝ) (hS : 0 < S) :
    ContMDiffRiemannianMetric 𝓘(ℝ, PoleAmbient p) ∞ (PoleAmbient p)
      (fun q : PoleAmbient p => TangentSpace 𝓘(ℝ, PoleAmbient p) q) :=
  Cartesian.metricFromCoercive (poleTensor S) (poleTensor_contDiff p S)
    (poleTensor_symmetric S)
    (fun q => Cartesian.positive_isCoercive (poleTensor S q) (poleTensor_positive hS q))

/-- The actual smooth latitude metric on the whole first sphere, including poles. -/
def poleMetric (p : ℕ) (S : ℝ) (hS : 0 < S) :
    ContMDiffRiemannianMetric (𝓡 (p+1)) ∞ (EuclideanSpace ℝ (Fin (p+1)))
      (fun q : PoleSphere p => TangentSpace (𝓡 (p+1)) q) :=
  (poleAmbientMetric p S hS).pullback (Subtype.val : PoleSphere p → PoleAmbient p)
    (by simpa using (contMDiff_coe_sphere (n := p+1) (m := ∞)))
    (fun q => (TauCeti.injective_mvfderiv_iff.mp (injective_mvfderiv_subtypeVal_sphere q)))

theorem poleMetric_inner {p : ℕ} {S : ℝ} (hS : 0 < S) (q : PoleSphere p)
    (v w : TangentSpace (𝓡 (p+1)) q) :
    (poleMetric p S hS).inner q v w = poleTensor S (q : PoleAmbient p)
      (mvfderiv (𝓡 (p+1)) (Subtype.val : PoleSphere p → PoleAmbient p) q v)
      (mvfderiv (𝓡 (p+1)) (Subtype.val : PoleSphere p → PoleAmbient p) q w) := by
  rw [poleMetric, ContMDiffRiemannianMetric.pullback_inner]
  rfl

def roundMetric (m : ℕ) :
    ContMDiffRiemannianMetric (𝓡 (2*m+1)) ∞ (EuclideanSpace ℝ (Fin (2*m+1)))
      (fun z : Compact.HopfSphere m => TangentSpace (𝓡 (2*m+1)) z) :=
  (TauCeti.sphereRoundMetric (E := Compact.HopfAmbient m) (n := 2*m+1)).ofLE le_top

/-- The genuine source comparison metric, on its fixed canonical sphere product. -/
def riemannianMetric (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    ContMDiffRiemannianMetric (model p m) ∞
      (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1)))
      (fun q : Manifold p m => TangentSpace (model p m) q) :=
  (poleMetric p S hS).prodTangentSpace (roundMetric m)

def tensor {p m : ℕ} (S : ℝ) (q : Compact.Ambient p m) :
    Compact.Ambient p m →L[ℝ] Compact.Ambient p m →L[ℝ] ℝ :=
  (S^2 * Compact.D S q) • Compact.poleRound p m +
    (S^4 * Compact.K S q) • Cartesian.squareCovector (Compact.firstCoordinate p m 0) +
    Compact.hopfRound p m

theorem tensor_apply {p m : ℕ} (S : ℝ) (q v w : Compact.Ambient p m) :
    tensor S q v w = (S^2 * Compact.D S q) * inner ℝ v.1 w.1 +
      (S^4 * Compact.K S q) * (v.1 0 * w.1 0) + inner ℝ v.2 w.2 := by
  simp [tensor, Compact.poleRound, Compact.hopfRound, Cartesian.squareCovector_apply,
    ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]

theorem riemannianMetric_inner {p m : ℕ} {S : ℝ} (hS : 0 < S) (q : Manifold p m)
    (v w : TangentSpace (model p m) q) :
    (riemannianMetric p m S hS).inner q v w =
      tensor S (Compact.inclusion q)
        (mvfderiv (model p m) Compact.inclusion q v)
        (mvfderiv (model p m) Compact.inclusion q w) := by
  rw [riemannianMetric, ContMDiffRiemannianMetric.prodTangentSpace_inner]
  simp only [tangentSpaceProdEquiv_apply, poleMetric_inner, poleTensor_apply,
    tensor_apply, Compact.inclusion_mvfderiv, roundMetric,
    ContMDiffRiemannianMetric.ofLE_inner, TauCeti.sphereRoundMetric_inner]
  rfl

end
end RicciVerification.Comparison
