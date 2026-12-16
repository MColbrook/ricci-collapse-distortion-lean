module

public import RicciVerification.GrushinShellPhysicalMarking

/-! True Euclidean3-space control when adding the ACTUAL moving axis.
The input has the canonical cross-section/height max metric. The proved
upper280000002 and lower280000001 bounds explicitly pay the passage to
and from the Euclidean3-space metric, including height variation. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] originalHorizontalPoint

 def iShellUncenterPoint (q : CrossSpace×HorizontalLevel) : UnitSpace :=
    joinCrossHeight (q.1+originalHorizontalPoint zeroLabelParameter q.2) (q.2 : ℝ)

 theorem iShellUncenterPoint_cross (q : CrossSpace×HorizontalLevel) :
    crossCoordinates (iShellUncenterPoint q)=q.1+originalHorizontalPoint zeroLabelParameter q.2 :=
    crossCoordinates_joinCrossHeight _ _

 theorem iShellUncenterPoint_height (q : CrossSpace×HorizontalLevel) :
    iShellUncenterPoint q 2=(q.2 : ℝ) := rfl

 theorem iShellUncenterPoint_same_height (x y : CrossSpace) (z : HorizontalLevel) :
    dist (iShellUncenterPoint (x,z)) (iShellUncenterPoint (y,z))=dist x y := by
  unfold iShellUncenterPoint
  rw [dist_joinCrossHeight_same_height,dist_add_right]

 theorem iShellUncenterPoint_lipschitz : LipschitzWith 280000002 iShellUncenterPoint := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have ha := originalHorizontalPoint_height_bound zeroLabelParameter x.2 y.2
  have hc : dist (x.1+originalHorizontalPoint zeroLabelParameter x.2)
      (y.1+originalHorizontalPoint zeroLabelParameter y.2)≤
      dist x.1 y.1+dist (originalHorizontalPoint zeroLabelParameter x.2)
        (originalHorizontalPoint zeroLabelParameter y.2) := by
    simp only [dist_eq_norm]
    rw [show (x.1+originalHorizontalPoint zeroLabelParameter x.2)-
      (y.1+originalHorizontalPoint zeroLabelParameter y.2)=
      (x.1-y.1)+(originalHorizontalPoint zeroLabelParameter x.2-originalHorizontalPoint zeroLabelParameter y.2) by abel]
    exact norm_add_le _ _
  have hj := dist_le_cross_add_height (iShellUncenterPoint x) (iShellUncenterPoint y)
  rw [iShellUncenterPoint_cross,iShellUncenterPoint_cross] at hj
  change dist (iShellUncenterPoint x) (iShellUncenterPoint y)≤
    dist (x.1+originalHorizontalPoint zeroLabelParameter x.2)
      (y.1+originalHorizontalPoint zeroLabelParameter y.2)+dist x.2 y.2 at hj
  have hx : dist x.1 y.1≤dist x y := by
    change dist x.1 y.1≤max (dist x.1 y.1) (dist x.2 y.2)
    exact le_max_left _ _
  have hz : dist x.2 y.2≤dist x y := by
    change dist x.2 y.2≤max (dist x.1 y.1) (dist x.2 y.2)
    exact le_max_right _ _
  change dist (iShellUncenterPoint x) (iShellUncenterPoint y)≤(280000002 : ℝ)*dist x y
  linarith only [ha,hc,hj,hx,hz]

 theorem iShellUncenterPoint_lower (x y : CrossSpace×HorizontalLevel) :
    dist x y≤(280000001 : ℝ)*dist (iShellUncenterPoint x) (iShellUncenterPoint y) := by
  have hc := crossCoordinates_dist_le (iShellUncenterPoint x) (iShellUncenterPoint y)
  rw [iShellUncenterPoint_cross,iShellUncenterPoint_cross] at hc
  have hz : dist x.2 y.2≤dist (iShellUncenterPoint x) (iShellUncenterPoint y) := by
    have h := coordinate_abs_sub_le_dist (iShellUncenterPoint x) (iShellUncenterPoint y) 2
    change |(x.2 : ℝ)-(y.2 : ℝ)|≤dist (iShellUncenterPoint x) (iShellUncenterPoint y) at h
    exact h
  have ha := originalHorizontalPoint_height_bound zeroLabelParameter x.2 y.2
  have hp : dist x.1 y.1≤dist (x.1+originalHorizontalPoint zeroLabelParameter x.2)
      (y.1+originalHorizontalPoint zeroLabelParameter y.2)+
      dist (originalHorizontalPoint zeroLabelParameter x.2) (originalHorizontalPoint zeroLabelParameter y.2) := by
    simp only [dist_eq_norm]
    rw [show x.1-y.1=((x.1+originalHorizontalPoint zeroLabelParameter x.2)-
      (y.1+originalHorizontalPoint zeroLabelParameter y.2))-
      (originalHorizontalPoint zeroLabelParameter x.2-originalHorizontalPoint zeroLabelParameter y.2) by abel]
    exact norm_sub_le _ _
  change max (dist x.1 y.1) (dist x.2 y.2)≤_
  apply max_le
  · linarith only [hc,hz,ha,hp]
  · have hd : 0≤dist (iShellUncenterPoint x) (iShellUncenterPoint y) := dist_nonneg
    linarith only [hz,hd]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellUncenterPoint
#print axioms RicciVerification.Grushin.Wu.iShellUncenterPoint_cross
#print axioms RicciVerification.Grushin.Wu.iShellUncenterPoint_height
#print axioms RicciVerification.Grushin.Wu.iShellUncenterPoint_same_height
#print axioms RicciVerification.Grushin.Wu.iShellUncenterPoint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellUncenterPoint_lower
