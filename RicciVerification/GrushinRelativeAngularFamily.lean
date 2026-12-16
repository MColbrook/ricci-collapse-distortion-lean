module

public import RicciVerification.GrushinOriginalAngularInverseBounds
public import RicciVerification.GrushinParentAngularBounds

/-! Actual relative angular marking beta_z = g_z^{-1} alpha_z. Both angular
families are the constructed maps about the SAME moving original axis.
Map-level matching, reflection and closed-stub identity are exact. Uniform
joint bounds in both directions come from the already proved actual family
bounds and canonical Lipschitz product/composition APIs (Mathlib, Apache2).
This family alone is not yet a complementary physical shell. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iOriginalAngularHomeomorph iParentAngularHomeomorph

 def iRelativeAngularHomeomorph {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) (z : HorizontalLevel) :
    sphere (0 : CrossSpace) 1≃ₜsphere (0 : CrossSpace) 1 :=
    (iOriginalAngularHomeomorph hη0 hη z).trans (iParentAngularHomeomorph z).symm

 theorem iRelativeAngularHomeomorph_matches {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    iParentAngularHomeomorph z (iRelativeAngularHomeomorph hη0 hη z x)=iOriginalAngularHomeomorph hη0 hη z x := by
  change iParentAngularHomeomorph z ((iParentAngularHomeomorph z).symm (iOriginalAngularHomeomorph hη0 hη z x))=_
  exact Homeomorph.apply_symm_apply _ _

 theorem iRelativeAngularHomeomorph_reflection {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) (z : HorizontalLevel) :
    iRelativeAngularHomeomorph hη0 hη (horizontalLevelReflection z)=iRelativeAngularHomeomorph hη0 hη z := by
  unfold iRelativeAngularHomeomorph
  rw [iOriginalAngularHomeomorph_reflection,iParentAngularHomeomorph_reflection]

 theorem iRelativeAngularHomeomorph_stub {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) (z : HorizontalLevel)
    (hz : (z : ℝ)≤ iOriginalStubPhysicalHeight ∨ 7-iOriginalStubPhysicalHeight≤(z : ℝ)) :
    iRelativeAngularHomeomorph hη0 hη z=Homeomorph.refl _ := by
  unfold iRelativeAngularHomeomorph
  rw [iOriginalAngularHomeomorph_stub hη0 hη z hz,iParentAngularHomeomorph_stub z hz]
  rfl

 theorem iRelativeAngularHomeomorph_bilateral_joint_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) :
    ∃M : NNReal,1≤M ∧
      LipschitzWith M (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 => iRelativeAngularHomeomorph hη0 hη p.1 p.2) ∧
      LipschitzWith M (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 => (iRelativeAngularHomeomorph hη0 hη p.1).symm p.2) := by
  obtain ⟨C,hC,hforward⟩ := iOriginalAngularHomeomorph_joint_lipschitz hη0 hη
  obtain ⟨D,hD,hinverse⟩ := iOriginalAngularHomeomorph_inverse_joint_lipschitz hη0 hη
  let G : NNReal := 176+176*1120000097
  let H : NNReal := 1120000097
  have hH : (1 : NNReal)≤H := by norm_num [H]
  have hfstC : LipschitzWith C (@Prod.fst HorizontalLevel (sphere (0 : CrossSpace) 1)) :=
    LipschitzWith.prod_fst.weaken hC
  have hfstH : LipschitzWith H (@Prod.fst HorizontalLevel (sphere (0 : CrossSpace) 1)) :=
    LipschitzWith.prod_fst.weaken hH
  have hpC : LipschitzWith C (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 =>
      (p.1,iOriginalAngularHomeomorph hη0 hη p.1 p.2)) := by
    simpa only [max_self] using hfstC.prodMk hforward
  have hpH : LipschitzWith H (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 =>
      (p.1,iParentAngularHomeomorph p.1 p.2)) := by
    simpa only [H,max_self] using hfstH.prodMk iParentAngularHomeomorph_joint_lipschitz
  have hf : LipschitzWith (G*C) (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 =>
      iRelativeAngularHomeomorph hη0 hη p.1 p.2) := by
    change LipschitzWith (G*C) (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 =>
      (iParentAngularHomeomorph p.1).symm (iOriginalAngularHomeomorph hη0 hη p.1 p.2))
    simpa only [G,Function.comp_def] using iParentAngularHomeomorph_inverse_joint_lipschitz.comp hpC
  have hi : LipschitzWith (D*H) (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 =>
      (iRelativeAngularHomeomorph hη0 hη p.1).symm p.2) := by
    change LipschitzWith (D*H) (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 =>
      (iOriginalAngularHomeomorph hη0 hη p.1).symm (iParentAngularHomeomorph p.1 p.2))
    simpa only [H,Function.comp_def] using hinverse.comp hpH
  let M := max 1 (max (G*C) (D*H))
  have hfM : G*C≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hiM : D*H≤M := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨M,le_max_left _ _,hf.weaken hfM,hi.weaken hiM⟩

 theorem iRelativeAngularHomeomorph_joint_continuous {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) :
    Continuous (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 => iRelativeAngularHomeomorph hη0 hη p.1 p.2) ∧
    Continuous (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 => (iRelativeAngularHomeomorph hη0 hη p.1).symm p.2) := by
  obtain ⟨M,hM,hf,hi⟩ := iRelativeAngularHomeomorph_bilateral_joint_lipschitz hη0 hη
  exact ⟨hf.continuous,hi.continuous⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iRelativeAngularHomeomorph
#print axioms RicciVerification.Grushin.Wu.iRelativeAngularHomeomorph_matches
#print axioms RicciVerification.Grushin.Wu.iRelativeAngularHomeomorph_reflection
#print axioms RicciVerification.Grushin.Wu.iRelativeAngularHomeomorph_stub
#print axioms RicciVerification.Grushin.Wu.iRelativeAngularHomeomorph_bilateral_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iRelativeAngularHomeomorph_joint_continuous
