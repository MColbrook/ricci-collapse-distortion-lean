module

public import RicciVerification.GrushinPositiveSquareRay
public import RicciVerification.GrushinReflectedHeightContraction

/-! Exact radial coordinates for the ORIGINAL straight square source
annulus. Radius r(s)=3/7+(18/7)s includes both closed boundaries. The true
Euclidean circle direction is retained, ready to compose with the existing
pi/4-rotated original round-annulus map. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def iShellSourceSquareRadius (s : AngularContractionTime) : ℝ :=
    3/7+(18/7)*(s : ℝ)

 theorem iShellSourceSquareRadius_bounds (s : AngularContractionTime) :
    (3/7 : ℝ)≤ iShellSourceSquareRadius s ∧ iShellSourceSquareRadius s≤3 := by
  unfold iShellSourceSquareRadius
  constructor <;> linarith only [s.property.1,s.property.2]

 theorem iShellSourceSquareRadius_difference (s t : AngularContractionTime) :
    |iShellSourceSquareRadius s-iShellSourceSquareRadius t|=(18/7 : ℝ)*dist s t := by
  unfold iShellSourceSquareRadius
  change |3/7+(18/7)*(s : ℝ)-(3/7+(18/7)*(t : ℝ))|=(18/7 : ℝ)*|(s : ℝ)-(t : ℝ)|
  rw [show (3/7+(18/7)*(s : ℝ))-(3/7+(18/7)*(t : ℝ))=(18/7)*((s : ℝ)-(t : ℝ)) by ring,
    abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<18/7)]

 def iShellSourceSquarePoint (s : AngularContractionTime) (θ : sphere (0 : CrossSpace) 1) : CrossSpace :=
    iShellSourceSquareRadius s • unitSquareDirection θ

 theorem iShellSourceSquarePoint_gauge (s : AngularContractionTime) (θ : sphere (0 : CrossSpace) 1) :
    crossGauge (iShellSourceSquarePoint s θ)=iShellSourceSquareRadius s := by
  have hr : 0< iShellSourceSquareRadius s :=
    (show (0 : ℝ)<3/7 by norm_num).trans_le (iShellSourceSquareRadius_bounds s).1
  unfold iShellSourceSquarePoint
  rw [crossGauge_smul,abs_of_pos hr,unitSquareDirection_crossGauge,mul_one]

 theorem iShellSourceSquarePoint_mem (s : AngularContractionTime) (θ : sphere (0 : CrossSpace) 1) :
    iShellSourceSquarePoint s θ∈squareCrossAnnulus := by
  change crossGauge (iShellSourceSquarePoint s θ)∈Icc (3/7 : ℝ) 3
  rw [iShellSourceSquarePoint_gauge]
  exact iShellSourceSquareRadius_bounds s

 theorem iShellSourceSquarePoint_norm_lower (s : AngularContractionTime) (θ : sphere (0 : CrossSpace) 1) :
    (3/7 : ℝ)≤‖iShellSourceSquarePoint s θ‖ := by
  have hr : 0≤ iShellSourceSquareRadius s :=
    (show (0 : ℝ)≤3/7 by norm_num).trans (iShellSourceSquareRadius_bounds s).1
  exact (iShellSourceSquareRadius_bounds s).1.trans (positiveSquareRay_norm_lower hr θ)

 theorem iShellSourceSquarePoint_normalize (s : AngularContractionTime) (θ : sphere (0 : CrossSpace) 1) :
    NormedSpace.normalize (iShellSourceSquarePoint s θ)=(θ : CrossSpace) := by
  have hr : 0< iShellSourceSquareRadius s :=
    (show (0 : ℝ)<3/7 by norm_num).trans_le (iShellSourceSquareRadius_bounds s).1
  exact positiveSquareRay_normalize hr θ

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareRadius
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareRadius_bounds
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareRadius_difference
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquarePoint
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquarePoint_gauge
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquarePoint_mem
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquarePoint_norm_lower
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquarePoint_normalize
