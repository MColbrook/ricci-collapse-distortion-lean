module

public import RicciVerification.GrushinShellSourceSquareCylinder
public import RicciVerification.GrushinShellSourceSquareBounds

/-! True Euclidean three-dimensional bounds for the ACTUAL source
annulus cylinder coordinates and their ACTUAL inverse. The source
parameter products carry the canonical maximum metric. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem iShellSourceSquareCylinderPoint_lipschitz : LipschitzWith 31 iShellSourceSquareCylinderPoint := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have hc := iShellSourceSquarePoint_lipschitz.dist_le_mul a.1 b.1
  have hj := dist_le_cross_add_height (iShellSourceSquareCylinderPoint a) (iShellSourceSquareCylinderPoint b)
  rw [iShellSourceSquareCylinderPoint_cross,iShellSourceSquareCylinderPoint_cross] at hj
  change dist (iShellSourceSquareCylinderPoint a) (iShellSourceSquareCylinderPoint b)≤
    dist (iShellSourceSquarePoint a.1.1 a.1.2) (iShellSourceSquarePoint b.1.1 b.1.2)+dist a.2 b.2 at hj
  have hp : dist a.1 b.1≤dist a b := by
    change dist a.1 b.1≤max (dist a.1 b.1) (dist a.2 b.2)
    exact le_max_left _ _
  have hz : dist a.2 b.2≤dist a b := by
    change dist a.2 b.2≤max (dist a.1 b.1) (dist a.2 b.2)
    exact le_max_right _ _
  change dist (iShellSourceSquareCylinderPoint a) (iShellSourceSquareCylinderPoint b)≤(31 : ℝ)*dist a b
  change dist (iShellSourceSquarePoint a.1.1 a.1.2) (iShellSourceSquarePoint b.1.1 b.1.2)≤(30 : ℝ)*dist a.1 b.1 at hc
  linarith only [hc,hj,hp,hz]

 theorem iShellSourceSquareCylinderPoint_lower
    (a b : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    dist a b≤5*dist (iShellSourceSquareCylinderPoint a) (iShellSourceSquareCylinderPoint b) := by
  have hp := iShellSourceSquarePoint_pair_lower a.1.1 b.1.1 a.1.2 b.1.2
  have hc := crossCoordinates_dist_le (iShellSourceSquareCylinderPoint a) (iShellSourceSquareCylinderPoint b)
  rw [iShellSourceSquareCylinderPoint_cross,iShellSourceSquareCylinderPoint_cross] at hc
  have hz : dist a.2 b.2≤dist (iShellSourceSquareCylinderPoint a) (iShellSourceSquareCylinderPoint b) := by
    have h := coordinate_abs_sub_le_dist (iShellSourceSquareCylinderPoint a) (iShellSourceSquareCylinderPoint b) 2
    change |(a.2 : ℝ)-(b.2 : ℝ)|≤dist (iShellSourceSquareCylinderPoint a) (iShellSourceSquareCylinderPoint b) at h
    exact h
  have hd : 0≤dist (iShellSourceSquareCylinderPoint a) (iShellSourceSquareCylinderPoint b) := dist_nonneg
  change max (dist a.1 b.1) (dist a.2 b.2)≤_
  apply max_le
  · exact hp.trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  · linarith only [hz,hd]

 theorem iShellSourceSquareCylinderEquiv_lipschitz : LipschitzWith 31 iShellSourceSquareCylinderEquiv := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change dist (iShellSourceSquareCylinderEquiv a : UnitSpace) (iShellSourceSquareCylinderEquiv b : UnitSpace)≤(31 : ℝ)*dist a b
  rw [iShellSourceSquareCylinderEquiv_apply,iShellSourceSquareCylinderEquiv_apply]
  exact iShellSourceSquareCylinderPoint_lipschitz.dist_le_mul a b

 theorem iShellSourceSquareCylinderEquiv_inverse_lipschitz :
    LipschitzWith 5 iShellSourceSquareCylinderEquiv.symm := by
  apply LipschitzWith.of_dist_le_mul
  intro q w
  have h := iShellSourceSquareCylinderPoint_lower (iShellSourceSquareCylinderEquiv.symm q) (iShellSourceSquareCylinderEquiv.symm w)
  rw [←iShellSourceSquareCylinderEquiv_apply,←iShellSourceSquareCylinderEquiv_apply,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
  exact h

 def iShellSourceSquareCylinderHomeomorph :
    ((AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel)≃ₜsquareAnnulusCylinder where
  toEquiv := iShellSourceSquareCylinderEquiv
  continuous_toFun := iShellSourceSquareCylinderEquiv_lipschitz.continuous
  continuous_invFun := iShellSourceSquareCylinderEquiv_inverse_lipschitz.continuous

 theorem iShellSourceSquareCylinderHomeomorph_apply
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    (iShellSourceSquareCylinderHomeomorph a : UnitSpace)=iShellSourceSquareCylinderPoint a :=
    iShellSourceSquareCylinderEquiv_apply a

 theorem iShellSourceSquareCylinderHomeomorph_lipschitz :
    LipschitzWith 31 iShellSourceSquareCylinderHomeomorph := iShellSourceSquareCylinderEquiv_lipschitz

 theorem iShellSourceSquareCylinderHomeomorph_inverse_lipschitz :
    LipschitzWith 5 iShellSourceSquareCylinderHomeomorph.symm := iShellSourceSquareCylinderEquiv_inverse_lipschitz

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderPoint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderPoint_lower
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderEquiv_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderEquiv_inverse_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderHomeomorph
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderHomeomorph_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderHomeomorph_inverse_lipschitz
