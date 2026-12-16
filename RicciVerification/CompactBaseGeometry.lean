module

public import RicciVerification.VariableBergerGeometry
public import RicciVerification.CompactBergerSlices
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback

/-! The exact compact positive-meridian base is a genuine local pullback
of the smooth varying Berger metric on the whole real line. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] hopfDimension

def globalHorizontalWeight (S r : ℝ) : ℝ := paperA (meridianRadius S r) ^ 2 / κ S
def globalVerticalWeight (S r : ℝ) : ℝ :=
  (paperB (meridianRadius S r) + κ S) ^ 2 / (4 * κ S ^ 2)

theorem paperA_contDiff : ContDiff ℝ ∞ paperA := by
  have hU : ContDiff ℝ ∞ paperU := contDiff_const.add (contDiff_id.pow 2)
  have hL : ContDiff ℝ ∞ paperL :=
    contDiff_const.add (hU.log (fun r => (paperU_pos r).ne'))
  exact hL.rpow_const_of_ne (fun r => (paperL_pos r).ne')

theorem paperB_contDiff : ContDiff ℝ ∞ paperB := by
  have hU : ContDiff ℝ ∞ paperU := contDiff_const.add (contDiff_id.pow 2)
  have hL : ContDiff ℝ ∞ paperL :=
    contDiff_const.add (hU.log (fun r => (paperU_pos r).ne'))
  exact contDiff_const.mul
    ((hU.rpow_const_of_ne (fun r => (paperU_pos r).ne')).mul
      (hL.rpow_const_of_ne (fun r => (paperL_pos r).ne')))

theorem meridianRadius_contDiff (S : ℝ) : ContDiff ℝ ∞ (meridianRadius S) := by
  unfold meridianRadius θ
  fun_prop

theorem globalHorizontalWeight_contDiff (S : ℝ) : ContDiff ℝ ∞ (globalHorizontalWeight S) :=
  ((paperA_contDiff.comp (meridianRadius_contDiff S)).pow 2).div_const _

theorem globalVerticalWeight_contDiff (S : ℝ) : ContDiff ℝ ∞ (globalVerticalWeight S) :=
  (((paperB_contDiff.comp (meridianRadius_contDiff S)).add contDiff_const).pow 2).div_const _

theorem globalHorizontalWeight_pos {S : ℝ} (hS : 0 < S) (r : ℝ) :
    0 < globalHorizontalWeight S r :=
  div_pos (sq_pos_of_pos (paperA_pos _)) (κ_pos hS)

theorem globalVerticalWeight_pos {S : ℝ} (hS : 0 < S) (r : ℝ) :
    0 < globalVerticalWeight S r :=
  div_pos (sq_pos_of_pos (add_pos (paperB_pos _) (κ_pos hS)))
    (mul_pos (by norm_num) (sq_pos_of_pos (κ_pos hS)))

def globalBaseMetric (S : ℝ) (m : ℕ) (hS : 0 < S) :
    ContMDiffRiemannianMetric (VariableBerger.model m) ∞
      (ℝ × EuclideanSpace ℝ (Fin (2 * m + 1)))
      (fun q : VariableBerger.Space m => TangentSpace (VariableBerger.model m) q) :=
  VariableBerger.riemannianMetric m (globalHorizontalWeight S) (globalVerticalWeight S)
    (globalHorizontalWeight_contDiff S) (globalVerticalWeight_contDiff S)
    (globalHorizontalWeight_pos hS) (globalVerticalWeight_pos hS)

theorem baseInclusion_isInvertible {S : ℝ} {m : ℕ} (a : OpenBase S m) :
    (mfderiv (openBaseModel m) (VariableBerger.model m) baseInclusion a).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.refl ℝ (ℝ × TangentSpace (Hopf.model m) a.2), ?_⟩
  ext v
  exact (baseInclusion_mfderiv a v).symm

def openBasePullbackMetric (S : ℝ) (m : ℕ) (hS : 0 < S) :
    ContMDiffRiemannianMetric (openBaseModel m) ∞
      (ℝ × EuclideanSpace ℝ (Fin (2 * m + 1)))
      (fun a : OpenBase S m => TangentSpace (openBaseModel m) a) :=
  (globalBaseMetric S m hS).pullback baseInclusion
    (by simpa using baseInclusion_contMDiff S m)
    (fun a => (baseInclusion_isInvertible a).injective)

theorem openBasePullbackMetric_eq (S : ℝ) (m : ℕ) (hS : 0 < S) :
    openBasePullbackMetric S m hS = baseMetric S m hS := by
  apply ContMDiffRiemannianMetric.ext
  intro a v w
  rw [openBasePullbackMetric, ContMDiffRiemannianMetric.pullback_inner,
    baseInclusion_mfderiv, baseInclusion_mfderiv, globalBaseMetric,
    VariableBerger.riemannianMetric_inner, baseMetric_inner]
  simp only [baseInclusion, globalHorizontalWeight, globalVerticalWeight,
    hopfHorizontalForm, hopfOneForm, Hopf.roundForm_apply, Hopf.eta_apply,
    Hopf.inclusionTangent]
  ring


@[instance_reducible] def globalBaseRiemannianBundle (S : ℝ) (m : ℕ) (hS : 0 < S) :
    RiemannianBundle
      (fun q : VariableBerger.Space m => TangentSpace (VariableBerger.model m) q) :=
  ⟨(globalBaseMetric S m hS).toRiemannianMetric⟩

theorem baseInclusion_isLocalRiemannianIsometry (S : ℝ) (m : ℕ) (hS : 0 < S) :
    letI := baseRiemannianBundle S m hS
    letI := globalBaseRiemannianBundle S m hS
    TauCeti.IsLocalRiemannianIsometry (openBaseModel m) (VariableBerger.model m)
      (@baseInclusion S m) := by
  letI := baseRiemannianBundle S m hS
  letI := globalBaseRiemannianBundle S m hS
  refine
    { contMDiff := baseInclusion_contMDiff S m
      isInvertible_mfderiv := baseInclusion_isInvertible
      inner_mfderiv := ?_ }
  intro a v w
  change (globalBaseMetric S m hS).inner (baseInclusion a)
    (mfderiv (openBaseModel m) (VariableBerger.model m) baseInclusion a v)
    (mfderiv (openBaseModel m) (VariableBerger.model m) baseInclusion a w) =
      (baseMetric S m hS).inner a v w
  have h := congrArg (fun g => g.inner a v w) (openBasePullbackMetric_eq S m hS)
  rw [openBasePullbackMetric, ContMDiffRiemannianMetric.pullback_inner] at h
  exact h

theorem ricciTensor_openBase_to_global {S : ℝ} {m : ℕ} (hS : 0 < S) (a : OpenBase S m)
    (u v : TangentSpace (openBaseModel m) a) :
    (baseMetric S m hS).ricciTensor a u v =
      (globalBaseMetric S m hS).ricciTensor (baseInclusion a)
        (mfderiv (openBaseModel m) (VariableBerger.model m) baseInclusion a u)
        (mfderiv (openBaseModel m) (VariableBerger.model m) baseInclusion a v) := by
  have h : (openBasePullbackMetric S m hS).ricciTensor a u v =
      (globalBaseMetric S m hS).ricciTensor (baseInclusion a)
        (mfderiv (openBaseModel m) (VariableBerger.model m) baseInclusion a u)
        (mfderiv (openBaseModel m) (VariableBerger.model m) baseInclusion a v) := by
    rw [(openBasePullbackMetric S m hS).ricciTensor_def a,
      (globalBaseMetric S m hS).ricciTensor_def (baseInclusion a)]
    exact (globalBaseMetric S m hS).ricciTensor_pullback_of_isInvertible
      (by simpa using baseInclusion_contMDiff S m) baseInclusion_isInvertible a u v
  rw [openBasePullbackMetric_eq] at h
  exact h
#print axioms globalBaseMetric
#print axioms baseInclusion_isInvertible
#print axioms openBasePullbackMetric_eq
#print axioms baseInclusion_isLocalRiemannianIsometry
#print axioms ricciTensor_openBase_to_global

end
end RicciVerification.Compact
