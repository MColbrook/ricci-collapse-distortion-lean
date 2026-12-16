module

public import RicciVerification.L1FlowJacobian
public import RicciVerification.L1IntrinsicDerivative
public import TauCeti.Analysis.ODE.Nonautonomous
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Genuine scalar nonautonomous presentation of the actual intrinsic
flow. It identifies exactly the scalar ODE used for the vertical
variational equation; the coefficient derivatives are those of the actual
graph, not separately postulated symbolic functions. Reuse: pinned
TauCeti.Analysis.ODE.Nonautonomous, Apache-2.0. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

def scalarCharacteristicField (ψ : ℝ × ℝ → ℝ) (x t z : ℝ) : ℝ := -ψ (x+t,z)

lemma scalarCharacteristicField_time_continuous (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x z : ℝ) :
    Continuous (fun t => scalarCharacteristicField ψ x t z) :=
  ((hψ.continuous.comp ((continuous_const.add continuous_id).prodMk continuous_const)).neg)

lemma scalarCharacteristicField_lipschitz (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x t : ℝ) :
    LipschitzWith K (scalarCharacteristicField ψ x t) := by
  change LipschitzWith K (fun z : ℝ => -ψ (x+t,z))
  simpa only [Function.comp_def,Pi.neg_def,mul_one] using
    (hψ.comp (LipschitzWith.prodMk_left (x+t))).neg

/-- The actual two-dimensional Picard flow has exactly the scalar
nonautonomous vertical component; global uniqueness proves equality. -/
theorem verticalFlow_eq_nonautonomous (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x z t : ℝ) :
    verticalFlow ψ hψ x t z = ODE.nonautonomousSolution (scalarCharacteristicField ψ x)
      (scalarCharacteristicField_time_continuous ψ hψ x)
      (scalarCharacteristicField_lipschitz ψ hψ x) 0 z t := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => verticalFlow ψ hψ x r z)
      (scalarCharacteristicField ψ x s (verticalFlow ψ hψ x s z)) s := by
    have he : ψ (intrinsicFlow ψ hψ (x,z) s) =
        ψ (x+s,(intrinsicFlow ψ hψ (x,z) s).2) := by
      apply congrArg ψ
      exact Prod.ext (intrinsicFlow_fst ψ hψ (x,z) s) rfl
    simpa only [verticalFlow,scalarCharacteristicField,he] using
      intrinsicFlow_snd_hasDerivAt ψ hψ (x,z) s
  have he := congrFun (ODE.eq_nonautonomousSolution (scalarCharacteristicField ψ x)
    (scalarCharacteristicField_time_continuous ψ hψ x)
    (scalarCharacteristicField_lipschitz ψ hψ x) hd 0) t
  simpa only [verticalFlow,intrinsicFlow_zero] using he

lemma scalarCharacteristicField_hasDerivAt (ψ : ℝ × ℝ → ℝ)
    (hSmooth : ContDiff ℝ 1 ψ) (x t z : ℝ) :
    HasDerivAt (scalarCharacteristicField ψ x t) (-graphVerticalDerivative ψ (x+t,z)) z := by
  have hi : HasDerivAt (fun u : ℝ => (x+t,u)) ((0 : ℝ),1) z :=
    (hasDerivAt_const z (x+t)).prodMk (hasDerivAt_id z)
  have hd := (hSmooth.differentiable (by norm_num) (x+t,z)).hasFDerivAt.comp_hasDerivAt z hi
  change HasDerivAt (fun u : ℝ => -ψ (x+t,u))
    (-fderiv ℝ ψ (x+t,z) ((0 : ℝ),1)) z
  simpa only [Function.comp_def,Pi.neg_def] using hd.neg

/-- Exact derivative coefficient of the scalar characteristic equation. -/
lemma scalarCharacteristicField_fderiv (ψ : ℝ × ℝ → ℝ)
    (hSmooth : ContDiff ℝ 1 ψ) (x t z : ℝ) :
    fderiv ℝ (scalarCharacteristicField ψ x t) z =
      (-graphVerticalDerivative ψ (x+t,z)) • (1 : ℝ →L[ℝ] ℝ) := by
  rw [(scalarCharacteristicField_hasDerivAt ψ hSmooth x t z).hasFDerivAt.fderiv]
  apply ContinuousLinearMap.ext
  intro u
  change u*(-graphVerticalDerivative ψ (x+t,z)) =
    (-graphVerticalDerivative ψ (x+t,z))*u
  ring

lemma graphVerticalDerivative_continuous (ψ : ℝ × ℝ → ℝ) (hSmooth : ContDiff ℝ 1 ψ) :
    Continuous (graphVerticalDerivative ψ) := by
  change Continuous (fun q : ℝ × ℝ => fderiv ℝ ψ q ((0 : ℝ),1))
  exact ((hSmooth.contDiff_fderiv_apply (m := 0) (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)).continuous

/-- Joint coefficient continuity required by the actual variational API,
proved from the original C1 graph rather than left as an assumption. -/
lemma scalarCharacteristicField_fderiv_continuous (ψ : ℝ × ℝ → ℝ)
    (hSmooth : ContDiff ℝ 1 ψ) (x : ℝ) :
    Continuous (fun p : ℝ × ℝ => fderiv ℝ (scalarCharacteristicField ψ x p.1) p.2) := by
  have he : (fun p : ℝ × ℝ => fderiv ℝ (scalarCharacteristicField ψ x p.1) p.2) =
      (fun p : ℝ × ℝ => (-graphVerticalDerivative ψ (x+p.1,p.2)) • (1 : ℝ →L[ℝ] ℝ)) :=
    funext fun p => scalarCharacteristicField_fderiv ψ hSmooth x p.1 p.2
  rw [he]
  exact (((graphVerticalDerivative_continuous ψ hSmooth).comp
    ((continuous_const.add continuous_fst).prodMk continuous_snd)).neg).smul continuous_const

#print axioms verticalFlow_eq_nonautonomous
#print axioms scalarCharacteristicField_fderiv
#print axioms scalarCharacteristicField_fderiv_continuous

end
end RicciVerification.L1Endpoint
