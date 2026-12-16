module

public import RicciVerification.GrushinShellCapPhysical

/-! Pointwise boundary compatibility on the ENTIRE original square source
annulus: all outer lateral points and both full cap annuli are fixed by the
finite map into the ORIGINAL tube complement. Actual source surjectivity
turns the proved parameter identities into these set-wise statements. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iFiniteSquareShellHomeomorph iShellSourceSquareCylinderHomeomorph

 theorem iFiniteSquareShellHomeomorph_fix_outer (q : squareAnnulusCylinder)
    (hq : crossGauge (crossCoordinates (q : UnitSpace))=3) :
    (iFiniteSquareShellHomeomorph q : UnitSpace)=(q : UnitSpace) := by
  obtain ⟨a,ha⟩ := iShellSourceSquareCylinderHomeomorph.surjective q
  rcases a with ⟨⟨s,θ⟩,z⟩
  have hg := hq
  rw [←ha,iShellSourceSquareCylinderHomeomorph_apply,
    iShellSourceSquareCylinderPoint_cross,iShellSourceSquarePoint_gauge] at hg
  have hs : s=(⟨1,by norm_num⟩ : AngularContractionTime) := by
    apply Subtype.ext
    unfold iShellSourceSquareRadius at hg
    linarith only [hg]
  rw [←ha,hs]
  exact iFiniteSquareShellHomeomorph_outer z θ

 theorem iFiniteSquareShellHomeomorph_fix_cap (q : squareAnnulusCylinder)
    (hq : (q : UnitSpace) 2=0 ∨ (q : UnitSpace) 2=7) :
    (iFiniteSquareShellHomeomorph q : UnitSpace)=(q : UnitSpace) := by
  obtain ⟨a,ha⟩ := iShellSourceSquareCylinderHomeomorph.surjective q
  have hz := hq
  rw [←ha,iShellSourceSquareCylinderHomeomorph_apply,iShellSourceSquareCylinderPoint_height] at hz
  rw [←ha]
  exact iFiniteSquareShellHomeomorph_cap a.1.1 a.2 a.1.2 hz

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iFiniteSquareShellHomeomorph_fix_outer
#print axioms RicciVerification.Grushin.Wu.iFiniteSquareShellHomeomorph_fix_cap
