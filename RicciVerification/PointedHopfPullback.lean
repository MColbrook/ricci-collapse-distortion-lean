module

public import RicciVerification.PointedMetricFamily
public import RicciVerification.HopfBlowupHorizontal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual Hopf block of the full pointed pullback in the original real
Heisenberg coordinates. Every derivative is the genuine Frechet
derivative of the concrete ambient sphere map. Exact cap coefficients
are supplied later; no limiting or metric-comparison conclusion is an
assumption in these identities. -/
@[expose] public section
open scoped BigOperators ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section

 theorem hopfCoordinates_hasFDerivAt {p m : ℕ} (q : Cartesian.Space p m) :
    HasFDerivAt hopfCoordinates ((horizontalLinear p m).prod (centralDerivative q)) q := by
  have h := (HeisenbergHopf.hasFDerivAt_coordinates (groupLinear p m q)).comp q
    (groupLinear p m).hasFDerivAt
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · rfl
  · simp [centralDerivative,HeisenbergHopf.shearDerivative,HeisenbergHopf.xCoordinate,
      HeisenbergHopf.yCoordinate,HeisenbergHopf.zCoordinate,Cartesian.dx,Cartesian.dy,
      Cartesian.dz,groupLinear]

 theorem hopfCoordinates_fderiv {p m : ℕ} (q : Cartesian.Space p m) :
    fderiv ℝ hopfCoordinates q = (horizontalLinear p m).prod (centralDerivative q) :=
    (hopfCoordinates_hasFDerivAt q).fderiv

 def hopfAmbientMap {p m : ℕ} (κ : ℝ) (q : Cartesian.Space p m) : Compact.HopfAmbient m :=
    HopfBlowup.ambientMap κ (hopfCoordinates q)

 theorem hopfAmbientMap_contDiff {p m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) :
    ContDiff ℝ ∞ (@hopfAmbientMap p m κ) :=
    (HopfBlowup.contDiff_ambientMap hκ).comp (hopfCoordinates_contDiff p m)

 theorem hopfAmbientMap_fderiv {p m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (q v : Cartesian.Space p m) :
    fderiv ℝ (hopfAmbientMap κ) q v = fderiv ℝ (HopfBlowup.ambientMap κ)
      (hopfCoordinates q) (horizontalLinear p m v,centralDerivative q v) := by
  change fderiv ℝ (HopfBlowup.ambientMap κ ∘ hopfCoordinates) q v = _
  rw [fderiv_comp q
    ((HopfBlowup.contDiff_ambientMap hκ).differentiable (by simp) (hopfCoordinates q))
    ((hopfCoordinates_contDiff p m).differentiable (by simp) q),
    ContinuousLinearMap.comp_apply,hopfCoordinates_fderiv,ContinuousLinearMap.prod_apply]

 theorem hopfQ_pos {p m : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (q : Cartesian.Space p m) :
    0 < hopfQ (κ,q) := by dsimp [hopfQ]; positivity

 theorem hopf_connection_pullback {p m : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (q v : Cartesian.Space p m) :
    (inner ℂ (hopfAmbientMap κ q) (fderiv ℝ (hopfAmbientMap κ) q v)).im/(2*κ) =
      thetaForm (κ,q) v := by
  rw [hopfAmbientMap_fderiv hκ.le]
  change (inner ℂ (HopfBlowup.ambientMap κ (hopfCoordinates q))
    (fderiv ℝ (HopfBlowup.ambientMap κ) (hopfCoordinates q)
      (horizontalLinear p m v,centralDerivative q v))).im/(2*κ) = _
  rw [HopfBlowup.im_inner_ambientMap_differential hκ.le]
  have hd : (HopfBlowup.denominator κ (hopfCoordinates q).1)^2 = hopfQ (κ,q) := by
    exact Real.sq_sqrt (hopfQ_pos hκ.le q).le
  rw [hd]
  simp only [thetaForm,ContinuousLinearMap.comp_apply,complexRadialForm_apply]
  change (2*κ*centralDerivative q v+κ*(complexRadialForm q v).im/hopfQ (κ,q))/(2*κ) =
    centralDerivative q v+(1/(2*hopfQ (κ,q)))*(complexRadialForm q v).im
  field_simp [hκ.ne',(hopfQ_pos hκ.le q).ne']

 theorem hopf_horizontal_pullback {p m : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (q v : Cartesian.Space p m) :
    (‖fderiv ℝ (hopfAmbientMap κ) q v‖^2-
      (inner ℂ (hopfAmbientMap κ q) (fderiv ℝ (hopfAmbientMap κ) q v)).im^2)/κ =
      ‖horizontalLinear p m v‖^2/hopfQ (κ,q)-
        κ*‖complexRadialForm q v‖^2/hopfQ (κ,q)^2 := by
  rw [hopfAmbientMap_fderiv hκ.le]
  exact HopfBlowup.horizontal_pullback_source hκ (hopfCoordinates q)
    (horizontalLinear p m v,centralDerivative q v)

 theorem hopf_group_pairing_diagonal {p m : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (a b : ℝ) (q v : Cartesian.Space p m) :
    (a^2/κ)*(‖fderiv ℝ (hopfAmbientMap κ) q v‖^2-
      (inner ℂ (hopfAmbientMap κ q) (fderiv ℝ (hopfAmbientMap κ) q v)).im^2)+
      ((b+κ)^2/(4*κ^2))*(inner ℂ (hopfAmbientMap κ q) (fderiv ℝ (hopfAmbientMap κ) q v)).im^2 =
      (a^2/hopfQ (κ,q))*‖horizontalLinear p m v‖^2-
        (a^2*κ/hopfQ (κ,q)^2)*‖complexRadialForm q v‖^2+
        (b+κ)^2*(thetaForm (κ,q) v)^2 := by
  calc
    _ = a^2*((‖fderiv ℝ (hopfAmbientMap κ) q v‖^2-
        (inner ℂ (hopfAmbientMap κ q) (fderiv ℝ (hopfAmbientMap κ) q v)).im^2)/κ)+
      (b+κ)^2*((inner ℂ (hopfAmbientMap κ q) (fderiv ℝ (hopfAmbientMap κ) q v)).im/(2*κ))^2 := by
        field_simp [hκ.ne']
        ring
    _ = _ := by
      rw [hopf_horizontal_pullback hκ,hopf_connection_pullback hκ]
      ring

#print axioms hopfCoordinates_hasFDerivAt
#print axioms hopf_connection_pullback
#print axioms hopf_horizontal_pullback
#print axioms hopf_group_pairing_diagonal

end
end RicciVerification.Pointed
