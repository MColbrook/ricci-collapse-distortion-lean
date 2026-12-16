module

public import RicciVerification.GrushinShellRadialInverseBounds

/-! A genuine jointly bilipschitz radial homeomorphism onto the actual
centered shell bundle. The target records a true Euclidean cross-section
and a physical height in [0,7]; its ambient product metric is the canonical
max metric. Uncentering and the physical three-dimensional chart remain
separate constructions. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] originalHorizontalPoint

 def iShellCenteredBundle : Set (CrossSpace×HorizontalLevel) :=
    {q | q.1∈iShellCenteredSlice q.2}

 def iShellRadialBundleEquiv :
    ((AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel)≃iShellCenteredBundle where
  toFun := fun a => ⟨((iShellRadialEquiv a.2 a.1 : CrossSpace),a.2),(iShellRadialEquiv a.2 a.1).property⟩
  invFun := fun q => ((iShellRadialEquiv q.val.2).symm ⟨q.val.1,q.property⟩,q.val.2)
  left_inv := by
    intro a
    apply Prod.ext
    · change (iShellRadialEquiv a.2).symm (iShellRadialEquiv a.2 a.1)=a.1
      exact (iShellRadialEquiv a.2).symm_apply_apply a.1
    · rfl
  right_inv := by
    intro q
    apply Subtype.ext
    apply Prod.ext
    · change (iShellRadialEquiv q.val.2 ((iShellRadialEquiv q.val.2).symm ⟨q.val.1,q.property⟩) : CrossSpace)=q.val.1
      exact congrArg (fun x : iShellCenteredSlice q.val.2 => (x : CrossSpace))
        ((iShellRadialEquiv q.val.2).apply_symm_apply ⟨q.val.1,q.property⟩)
    · rfl

 theorem iShellRadialBundleEquiv_apply
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    (iShellRadialBundleEquiv a : CrossSpace×HorizontalLevel)=
      (iShellCenteredRadialPoint a.1.1 a.2 a.1.2,a.2) := by
  apply Prod.ext
  · exact iShellRadialEquiv_apply a.2 a.1
  · rfl

 theorem iShellRadialBundleEquiv_symm_apply (q : iShellCenteredBundle) :
    iShellRadialBundleEquiv.symm q=
      ((iShellRadialEquiv q.val.2).symm ⟨q.val.1,q.property⟩,q.val.2) := rfl

 theorem iShellRadialBundleEquiv_lipschitz : LipschitzWith (10 ^ 45 : NNReal) iShellRadialBundleEquiv := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have hp := iShellCenteredRadialPoint_joint_lipschitz.dist_le_mul a b
  have hz : dist a.2 b.2≤dist a b := by
    change dist a.2 b.2≤max (dist a.1 b.1) (dist a.2 b.2)
    exact le_max_right _ _
  change dist (iShellRadialBundleEquiv a : CrossSpace×HorizontalLevel)
    (iShellRadialBundleEquiv b : CrossSpace×HorizontalLevel)≤((10 : ℝ) ^ 45)*dist a b
  rw [iShellRadialBundleEquiv_apply,iShellRadialBundleEquiv_apply]
  change max (dist (iShellCenteredRadialPoint a.1.1 a.2 a.1.2)
    (iShellCenteredRadialPoint b.1.1 b.2 b.1.2)) (dist a.2 b.2)≤_
  have hd : 0≤dist a b := dist_nonneg
  apply max_le
  · change dist (iShellCenteredRadialPoint a.1.1 a.2 a.1.2)
      (iShellCenteredRadialPoint b.1.1 b.2 b.1.2)≤((10 : ℝ) ^ 45)*dist a b
    norm_num at hp ⊢
    linarith only [hp,hd]
  · norm_num
    linarith only [hz,hd]

 theorem iShellRadialBundleEquiv_inverse_lipschitz :
    LipschitzWith (10 ^ 63 : NNReal) iShellRadialBundleEquiv.symm := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  let a := (iShellRadialEquiv u.val.2).symm ⟨u.val.1,u.property⟩
  let b := (iShellRadialEquiv v.val.2).symm ⟨v.val.1,v.property⟩
  have h := iShellRadialEquiv_inverse_joint u.val.2 v.val.2 ⟨u.val.1,u.property⟩ ⟨v.val.1,v.property⟩
  have hx : dist u.val.1 v.val.1≤dist u v := by
    change dist u.val.1 v.val.1≤max (dist u.val.1 v.val.1) (dist u.val.2 v.val.2)
    exact le_max_left _ _
  have hz : dist u.val.2 v.val.2≤dist u v := by
    change dist u.val.2 v.val.2≤max (dist u.val.1 v.val.1) (dist u.val.2 v.val.2)
    exact le_max_right _ _
  change max (dist a b) (dist u.val.2 v.val.2)≤((10 : ℝ) ^ 63)*dist u v
  have hd : 0≤dist u v := dist_nonneg
  apply max_le
  · norm_num at h ⊢
    linarith only [h,hx,hz,hd]
  · norm_num
    linarith only [hz,hd]

 def iShellRadialBundleHomeomorph :
    ((AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel)≃ₜiShellCenteredBundle where
  toEquiv := iShellRadialBundleEquiv
  continuous_toFun := iShellRadialBundleEquiv_lipschitz.continuous
  continuous_invFun := iShellRadialBundleEquiv_inverse_lipschitz.continuous

 theorem iShellRadialBundleHomeomorph_apply
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    (iShellRadialBundleHomeomorph a : CrossSpace×HorizontalLevel)=
      (iShellCenteredRadialPoint a.1.1 a.2 a.1.2,a.2) := iShellRadialBundleEquiv_apply a

 theorem iShellRadialBundleHomeomorph_lipschitz :
    LipschitzWith (10 ^ 45 : NNReal) iShellRadialBundleHomeomorph := iShellRadialBundleEquiv_lipschitz

 theorem iShellRadialBundleHomeomorph_inverse_lipschitz :
    LipschitzWith (10 ^ 63 : NNReal) iShellRadialBundleHomeomorph.symm := iShellRadialBundleEquiv_inverse_lipschitz

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellCenteredBundle
#print axioms RicciVerification.Grushin.Wu.iShellRadialBundleEquiv
#print axioms RicciVerification.Grushin.Wu.iShellRadialBundleEquiv_apply
#print axioms RicciVerification.Grushin.Wu.iShellRadialBundleEquiv_symm_apply
#print axioms RicciVerification.Grushin.Wu.iShellRadialBundleEquiv_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellRadialBundleEquiv_inverse_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellRadialBundleHomeomorph
#print axioms RicciVerification.Grushin.Wu.iShellRadialBundleHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iShellRadialBundleHomeomorph_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellRadialBundleHomeomorph_inverse_lipschitz
