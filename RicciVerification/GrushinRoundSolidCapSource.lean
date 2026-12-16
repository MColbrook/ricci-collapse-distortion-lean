module

public import RicciVerification.GrushinRoundSolidChildNorms

/-! Actual full solid source caps, including the filled inner disks and
axis. The chosen endpoint cells are uniquely0 and48; their local heights
are0 and1. Thus the actual recursive child inverse retains each cap.
This is source-coordinate data, not a continuity or target-cap assertion. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundSolidCapPoint (x : CrossSpace) (hx : ‖x‖≤1) (top : Bool) : roundSolidCylinder :=
    ⟨joinCrossHeight x (if top then 1 else 0),by
      constructor
      · rw [crossCoordinates_joinCrossHeight]
        exact hx
      · change (if top then 1 else 0 : ℝ)∈Icc (0 : ℝ) 1
        cases top <;> norm_num⟩

 theorem roundSolidCapPoint_apply (x : CrossSpace) (hx : ‖x‖≤1) (top : Bool) :
    (roundSolidCapPoint x hx top : UnitSpace)=joinCrossHeight x (if top then 1 else 0) := rfl

 theorem roundSolidCapPoint_cross (x : CrossSpace) (hx : ‖x‖≤1) (top : Bool) :
    crossCoordinates (roundSolidCapPoint x hx top : UnitSpace)=x := crossCoordinates_joinCrossHeight _ _

 theorem roundHeightCell_zero : roundHeightCell ⟨0,by norm_num⟩=0 := by
  have h := roundHeightCell_bounds (⟨0,by norm_num⟩ : AngularContractionTime)
  have hR : (((roundHeightCell ⟨0,by norm_num⟩).val : ℕ) : ℝ)≤0 := by simpa only [mul_zero] using h.1
  have hN : (roundHeightCell ⟨0,by norm_num⟩).val≤0 := by exact_mod_cast hR
  apply Fin.ext
  change (roundHeightCell ⟨0,by norm_num⟩).val=0
  omega

 theorem roundHeightCell_one : roundHeightCell ⟨1,by norm_num⟩=48 := by
  have h := roundHeightCell_bounds (⟨1,by norm_num⟩ : AngularContractionTime)
  have hR : (49 : ℝ)≤((roundHeightCell ⟨1,by norm_num⟩).val : ℝ)+1 := by simpa only [mul_one] using h.2
  have hN : 48≤(roundHeightCell ⟨1,by norm_num⟩).val := by
    exact_mod_cast (show (48 : ℝ)≤((roundHeightCell ⟨1,by norm_num⟩).val : ℝ) by linarith only [hR])
  have hlt := (roundHeightCell (⟨1,by norm_num⟩ : AngularContractionTime)).isLt
  apply Fin.ext
  change (roundHeightCell ⟨1,by norm_num⟩).val=48
  omega

 theorem roundSolidCapPoint_zero_cell (x : CrossSpace) (hx : ‖x‖≤1) :
    roundHeightCell (roundSolidLevel (roundSolidCapPoint x hx false))=0 := by
  change roundHeightCell (⟨0,by norm_num⟩ : AngularContractionTime)=0
  exact roundHeightCell_zero

 theorem roundSolidCapPoint_one_cell (x : CrossSpace) (hx : ‖x‖≤1) :
    roundHeightCell (roundSolidLevel (roundSolidCapPoint x hx true))=48 := by
  change roundHeightCell (⟨1,by norm_num⟩ : AngularContractionTime)=48
  exact roundHeightCell_one

 theorem roundSolidCapPoint_local_zero (x : CrossSpace) (hx : ‖x‖≤1) :
    (roundHeightCellParameter (roundSolidLevel (roundSolidCapPoint x hx false)) : ℝ)=0 := by
  change 49*(0 : ℝ)-((roundHeightCell (roundSolidLevel (roundSolidCapPoint x hx false))).val : ℝ)=0
  rw [roundSolidCapPoint_zero_cell]
  norm_num

 theorem roundSolidCapPoint_local_one (x : CrossSpace) (hx : ‖x‖≤1) :
    (roundHeightCellParameter (roundSolidLevel (roundSolidCapPoint x hx true)) : ℝ)=1 := by
  change 49*(1 : ℝ)-((roundHeightCell (roundSolidLevel (roundSolidCapPoint x hx true))).val : ℝ)=1
  rw [roundSolidCapPoint_one_cell]
  norm_num

 theorem roundSolidChildPreimage_cap (x : CrossSpace) (hr : ‖x‖≤1/49) (top : Bool) :
    (roundSolidChildPreimage (roundSolidCapPoint x (hr.trans (by norm_num)) top)
      (by rw [roundSolidCapPoint_cross];exact hr) : UnitSpace)=
      joinCrossHeight ((49 : ℝ) • x) (if top then 1 else 0) := by
  change joinCrossHeight ((49 : ℝ) • crossCoordinates (roundSolidCapPoint x _ top : UnitSpace))
    (roundHeightCellParameter (roundSolidLevel (roundSolidCapPoint x _ top)) : ℝ)=_
  rw [roundSolidCapPoint_cross]
  cases top
  · rw [roundSolidCapPoint_local_zero]
    norm_num
  · rw [roundSolidCapPoint_local_one]
    norm_num

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidCapPoint
#print axioms RicciVerification.Grushin.Wu.roundSolidCapPoint_apply
#print axioms RicciVerification.Grushin.Wu.roundSolidCapPoint_cross
#print axioms RicciVerification.Grushin.Wu.roundHeightCell_zero
#print axioms RicciVerification.Grushin.Wu.roundHeightCell_one
#print axioms RicciVerification.Grushin.Wu.roundSolidCapPoint_zero_cell
#print axioms RicciVerification.Grushin.Wu.roundSolidCapPoint_one_cell
#print axioms RicciVerification.Grushin.Wu.roundSolidCapPoint_local_zero
#print axioms RicciVerification.Grushin.Wu.roundSolidCapPoint_local_one
#print axioms RicciVerification.Grushin.Wu.roundSolidChildPreimage_cap
