module

public import RicciVerification.PointedFamilyCoefficients
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Concrete joint extension of the exact polar/Hopf pullback formula.

This file constructs a continuous bilinear tensor family and proves its
joint smoothness wherever the rational Hopf denominator is nonzero,
including every zero-parameter point. Its zero slice is exactly the
original source Cartesian metric. Identification of positive slices with
the actual compact chart pullback remains a separate proof obligation;
no such identification or geometric convergence is an assumption here. -/
@[expose] public section
open scoped BigOperators ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section

 def polePairing (p m : ℕ) : Cartesian.Space p m →L[ℝ] Cartesian.Space p m →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (firstLinear p m) (firstLinear p m)
 def horizontalPairing (p m : ℕ) : Cartesian.Space p m →L[ℝ] Cartesian.Space p m →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (horizontalLinear p m) (horizontalLinear p m)
 def radialForm {p m : ℕ} (q : Cartesian.Space p m) : Cartesian.Space p m →L[ℝ] ℝ :=
    (innerSL ℝ (firstLinear p m q)).comp (firstLinear p m)
 def complexRadialForm {p m : ℕ} (q : Cartesian.Space p m) : Cartesian.Space p m →L[ℝ] ℂ :=
    ((innerSL ℂ (horizontalLinear p m q)).restrictScalars ℝ).comp (horizontalLinear p m)
 def complexRadialPairing {p m : ℕ} (q : Cartesian.Space p m) :
    Cartesian.Space p m →L[ℝ] Cartesian.Space p m →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (complexRadialForm q) (complexRadialForm q)
 def centralDerivative {p m : ℕ} (q : Cartesian.Space p m) : Cartesian.Space p m →L[ℝ] ℝ :=
    Cartesian.dz p m-(1/2:ℝ) • (∑ i, (q.2.1 i • Cartesian.dy p m i+
      q.2.2.1 i • Cartesian.dx p m i))
 def thetaForm {p m : ℕ} (z : ℝ × Cartesian.Space p m) : Cartesian.Space p m →L[ℝ] ℝ :=
    centralDerivative z.2+(1/(2*hopfQ z)) • Complex.imCLM.comp (complexRadialForm z.2)
 def family {p m : ℕ} (z : ℝ × Cartesian.Space p m) :
    Cartesian.Space p m →L[ℝ] Cartesian.Space p m →L[ℝ] ℝ :=
    capD z • polePairing p m+capK z • Cartesian.squareCovector (radialForm z.2)+
      (capA z^2/hopfQ z) • horizontalPairing p m-
      (capA z^2*z.1/hopfQ z^2) •
        complexRadialPairing z.2+
      (capB z+z.1)^2 • Cartesian.squareCovector (thetaForm z)

 theorem complexRadialForm_apply {p m : ℕ} (q v : Cartesian.Space p m) :
    complexRadialForm q v = inner ℂ (horizontalLinear p m q) (horizontalLinear p m v) := rfl

 theorem family_apply {p m : ℕ} (z : ℝ × Cartesian.Space p m) (v w : Cartesian.Space p m) :
    family z v w = capD z*inner ℝ (firstLinear p m v) (firstLinear p m w)+
      capK z*(inner ℝ (firstLinear p m z.2) (firstLinear p m v)*
        inner ℝ (firstLinear p m z.2) (firstLinear p m w))+
      (capA z^2/hopfQ z)*inner ℝ (horizontalLinear p m v) (horizontalLinear p m w)-
      (capA z^2*z.1/hopfQ z^2)*inner ℝ (complexRadialForm z.2 v) (complexRadialForm z.2 w)+
      (capB z+z.1)^2*(thetaForm z v*thetaForm z w) := by
  simp [family,polePairing,horizontalPairing,radialForm,complexRadialPairing,Cartesian.squareCovector,
    ContinuousLinearMap.bilinearComp_apply]

 theorem centralDerivative_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@centralDerivative p m) := by
  rw [contDiff_clm_apply_iff]
  intro v
  simp [centralDerivative,Cartesian.dx,Cartesian.dy,Cartesian.dz]
  fun_prop

 theorem complexRadialForm_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@complexRadialForm p m) := by
  rw [contDiff_clm_apply_iff]
  intro v
  simp only [complexRadialForm_apply]
  exact (horizontalLinear p m).contDiff.inner ℂ contDiff_const

 theorem thetaForm_contDiffOn (p m : ℕ) :
    ContDiffOn ℝ ∞ (@thetaForm p m) {z | hopfQ z ≠ 0} := by
  have hQ : ContDiffOn ℝ ∞ (fun z : ℝ × Cartesian.Space p m => 1/(2*hopfQ z))
      {z | hopfQ z ≠ 0} :=
    contDiffOn_const.div (contDiffOn_const.mul (hopfQ_contDiff p m).contDiffOn)
      (fun z hz => mul_ne_zero (by norm_num) hz)
  have hC : ContDiff ℝ ∞ (fun z : ℝ × Cartesian.Space p m =>
      Complex.imCLM.comp (complexRadialForm z.2)) := by
    rw [contDiff_clm_apply_iff]
    intro v
    exact Complex.imCLM.contDiff.comp
      (((complexRadialForm_contDiff p m).comp contDiff_snd).clm_apply contDiff_const)
  exact ((centralDerivative_contDiff p m).comp contDiff_snd).contDiffOn.add (hQ.smul hC.contDiffOn)

 theorem family_contDiffOn (p m : ℕ) :
    ContDiffOn ℝ ∞ (@family p m) {z | hopfQ z ≠ 0} := by
  rw [contDiffOn_clm_apply]
  intro v
  rw [contDiffOn_clm_apply]
  intro w
  simp only [family_apply]
  have hQ := (hopfQ_contDiff p m).contDiffOn (s := {z : ℝ × Cartesian.Space p m | hopfQ z ≠ 0})
  have hA := (capA_contDiff p m).contDiffOn (s := {z : ℝ × Cartesian.Space p m | hopfQ z ≠ 0})
  have hB := (capB_contDiff p m).contDiffOn (s := {z : ℝ × Cartesian.Space p m | hopfQ z ≠ 0})
  have hD := (capD_contDiff p m).contDiffOn (s := {z : ℝ × Cartesian.Space p m | hopfQ z ≠ 0})
  have hK := (capK_contDiff p m).contDiffOn (s := {z : ℝ × Cartesian.Space p m | hopfQ z ≠ 0})
  have hu : ContDiff ℝ ∞ (fun z : ℝ × Cartesian.Space p m => firstLinear p m z.2) :=
    (firstLinear p m).contDiff.comp contDiff_snd
  have hrv := (hu.inner ℝ (contDiff_const (c := firstLinear p m v))).contDiffOn (s := {z : ℝ × Cartesian.Space p m | hopfQ z ≠ 0})
  have hrw := (hu.inner ℝ (contDiff_const (c := firstLinear p m w))).contDiffOn (s := {z : ℝ × Cartesian.Space p m | hopfQ z ≠ 0})
  have hcv := (((complexRadialForm_contDiff p m).comp contDiff_snd).clm_apply
    (contDiff_const (c := v))).contDiffOn (s := {z : ℝ × Cartesian.Space p m | hopfQ z ≠ 0})
  have hcw := (((complexRadialForm_contDiff p m).comp contDiff_snd).clm_apply
    (contDiff_const (c := w))).contDiffOn (s := {z : ℝ × Cartesian.Space p m | hopfQ z ≠ 0})
  have htv := (thetaForm_contDiffOn p m).clm_apply (contDiffOn_const (c := v))
  have htw := (thetaForm_contDiffOn p m).clm_apply (contDiffOn_const (c := w))
  exact (((hD.mul contDiffOn_const).add (hK.mul (hrv.mul hrw))).add
    (((hA.pow 2).div hQ (fun z hz => hz)).mul contDiffOn_const)).sub
    ((((hA.pow 2).mul contDiffOn_fst).div (hQ.pow 2)
      (fun z hz => pow_ne_zero 2 hz)).mul (hcv.inner ℝ hcw)) |>.add
      (((hB.add contDiffOn_fst).pow 2).mul (htv.mul htw))

 theorem family_domain_open (p m : ℕ) :
    IsOpen {z : ℝ × Cartesian.Space p m | hopfQ z ≠ 0} :=
  isOpen_ne.preimage (hopfQ_contDiff p m).continuous

 theorem family_contDiffAt_zero {p m : ℕ} (q : Cartesian.Space p m) :
    ContDiffAt ℝ ∞ family (0,q) :=
  (family_contDiffOn p m).contDiffAt ((family_domain_open p m).mem_nhds (by simp))

 theorem horizontalPairing_apply {p m : ℕ} (v w : Cartesian.Space p m) :
    horizontalPairing p m v w =
      (∑ i, v.2.1 i*w.2.1 i)+(∑ i, v.2.2.1 i*w.2.2.1 i) := by
  change inner ℝ (horizontalLinear p m v) (horizontalLinear p m w) = _
  rw [EuclideanSpace.real_inner_eq_re_inner]
  exact HeisenbergHopf.re_inner_horizontal v.2 w.2

 theorem thetaForm_zero {p m : ℕ} (q v : Cartesian.Space p m) :
    thetaForm (0,q) v = v.2.2.2-∑ i, q.2.1 i*v.2.2.1 i := by
  have h := HeisenbergHopf.contact_form_limit q.2 v.2
  rw [HeisenbergHopf.coordinates_fderiv] at h
  simp only [ContinuousLinearMap.prod_apply,HeisenbergHopf.coordinates] at h
  simpa [thetaForm,centralDerivative,complexRadialForm_apply,horizontalLinear,groupLinear,
    HeisenbergHopf.shearDerivative,HeisenbergHopf.xCoordinate,
    HeisenbergHopf.yCoordinate,HeisenbergHopf.zCoordinate,Cartesian.dx,Cartesian.dy,
    Cartesian.dz,div_eq_mul_inv,mul_comm] using h

/-- The extension's zero slice is the exact full source Cartesian tensor,
including `dz-x dot dy` and the rationalized polar-axis correction. -/
 theorem family_zero {p m : ℕ} (q : Cartesian.Space p m) : family (0,q) = Cartesian.metricTensor q := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [family_apply,Cartesian.metricTensor_apply]
  simp only [capD_zero,capK_zero,capA_zero,capB_zero,hopfQ_zero,
    div_one,mul_zero,zero_div,zero_mul,sub_zero,add_zero,firstLinear_inner,
    thetaForm_zero]
  have hH := horizontalPairing_apply v w
  change inner ℝ (horizontalLinear p m v) (horizontalLinear p m w) = _ at hH
  rw [hH]

#print axioms family_contDiffOn
#print axioms family_contDiffAt_zero
#print axioms thetaForm_zero
#print axioms family_zero

end
end RicciVerification.Pointed
