module

public import RicciVerification.GrushinShellSourceSquareBijection

/-! A genuine coordinate equivalence onto the ENTIRE ORIGINAL straight
square source annulus cylinder. The height is source levelz in[0,7], not
an assumed physical output height. Both radial boundaries, all corners and
both cap annuli are included in the actual set-surjectivity proof. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def iShellSourceSquareCylinderPoint
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) : UnitSpace :=
    joinCrossHeight (iShellSourceSquarePoint a.1.1 a.1.2) (a.2 : ℝ)

 theorem iShellSourceSquareCylinderPoint_cross
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    crossCoordinates (iShellSourceSquareCylinderPoint a)=iShellSourceSquarePoint a.1.1 a.1.2 :=
    crossCoordinates_joinCrossHeight _ _

 theorem iShellSourceSquareCylinderPoint_height
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    iShellSourceSquareCylinderPoint a 2=(a.2 : ℝ) := rfl

 theorem iShellSourceSquareCylinderPoint_mem
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    iShellSourceSquareCylinderPoint a∈squareAnnulusCylinder := by
  constructor
  · rw [iShellSourceSquareCylinderPoint_cross]
    exact iShellSourceSquarePoint_mem a.1.1 a.1.2
  · exact a.2.property

 theorem iShellSourceSquareCylinderPoint_injective : Function.Injective iShellSourceSquareCylinderPoint := by
  intro a b h
  have hz := congrArg (fun q : UnitSpace => q 2) h
  change (a.2 : ℝ)=(b.2 : ℝ) at hz
  have hc := congrArg crossCoordinates h
  rw [iShellSourceSquareCylinderPoint_cross,iShellSourceSquareCylinderPoint_cross] at hc
  have hp : a.1=b.1 := iShellSourceSquarePoint_injective hc
  exact Prod.ext hp (Subtype.ext hz)

 theorem iShellSourceSquareCylinderPoint_surjective {q : UnitSpace} (hq : q∈squareAnnulusCylinder) :
    ∃a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel,
      iShellSourceSquareCylinderPoint a=q := by
  change crossCoordinates q∈squareCrossAnnulus ∧ q 2∈Icc (0 : ℝ) 7 at hq
  obtain ⟨p,hp⟩ := iShellSourceSquarePoint_surjective hq.1
  let z : HorizontalLevel := ⟨q 2,hq.2⟩
  refine ⟨(p,z),?_⟩
  change joinCrossHeight (iShellSourceSquarePoint p.1 p.2) (q 2)=q
  rw [hp]
  exact joinCrossHeight_crossCoordinates q

 def iShellSourceSquareCylinderEquiv :
    ((AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel)≃squareAnnulusCylinder :=
    Equiv.ofBijective (fun a => ⟨iShellSourceSquareCylinderPoint a,iShellSourceSquareCylinderPoint_mem a⟩) (by
      constructor
      · intro a b h
        apply iShellSourceSquareCylinderPoint_injective
        exact congrArg (fun q : squareAnnulusCylinder => (q : UnitSpace)) h
      · intro q
        obtain ⟨a,ha⟩ := iShellSourceSquareCylinderPoint_surjective q.property
        exact ⟨a,Subtype.ext ha⟩)

 theorem iShellSourceSquareCylinderEquiv_apply
    (a : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel) :
    (iShellSourceSquareCylinderEquiv a : UnitSpace)=iShellSourceSquareCylinderPoint a := rfl

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderPoint
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderPoint_cross
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderPoint_height
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderPoint_mem
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderPoint_injective
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderPoint_surjective
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderEquiv
#print axioms RicciVerification.Grushin.Wu.iShellSourceSquareCylinderEquiv_apply
