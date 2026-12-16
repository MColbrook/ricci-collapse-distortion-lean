module

public import RicciVerification.GrushinOriginalTaperCoordinates

/-! Exact image of the ACTUAL ambient contraction on the entire ORIGINAL
labelled tube. A source inverse is constructed at every admissible varying
width, retaining parameter time. Both image inclusions are paid using the
actual original full-core homeomorphism. No surjectivity or tapered-image
premise is substituted for this proof. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def iOriginalTaperLabelDomain (η : ℝ) : Set parameterCylinder :=
    {q | |(q : UnitSpace) 0|≤ iTaperedSourceWidth η ((q : UnitSpace) 2) ∧
      |(q : UnitSpace) 1|≤ iTaperedSourceWidth η ((q : UnitSpace) 2)}

 theorem iOriginalTaperedParameter_preimage {ε : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius)
    (q : parameterCylinder) (hq : q∈iOriginalTaperLabelDomain ((25/24)*ε)) :
    ∃p : parameterCylinder,iOriginalTaperedParameter hε hεi p=q := by
  let A := iOriginalTaperScale ε ((q : UnitSpace) 2)
  have hA := iOriginalTaperScale_bounds hε hεi q.property.2.2
  have hAn : A≠0 := hA.1.ne'
  have hw : iTaperedSourceWidth ((25/24)*ε) ((q : UnitSpace) 2)=(3/7)*A := by
    rw [←iOriginalTaperScale_sourceWidth]
    ring
  have htrans (x : ℝ) (hx : |x|≤ iTaperedSourceWidth ((25/24)*ε) ((q : UnitSpace) 2)) :
      x/A∈Icc (-3/7 : ℝ) (3/7) := by
    have hb : |x/A|≤3/7 := by
      rw [abs_div,abs_of_pos hA.1]
      apply (div_le_iff₀ hA.1).2
      exact hx.trans_eq hw
    exact ⟨by linarith only [(abs_le.mp hb).1],(abs_le.mp hb).2⟩
  let p : parameterCylinder := ⟨stripPoint ((q : UnitSpace) 0/A) ((q : UnitSpace) 1/A) ((q : UnitSpace) 2),
    htrans _ hq.1,htrans _ hq.2,q.property.2.2⟩
  refine ⟨p,?_⟩
  apply Subtype.ext
  ext d
  fin_cases d
  · change A*((q : UnitSpace) 0/A)=(q : UnitSpace) 0
    field_simp [hAn]
  · change A*((q : UnitSpace) 1/A)=(q : UnitSpace) 1
    field_simp [hAn]
  · rfl

 theorem iTaperedPhysicalAmbient_image_original_core {ε : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius) :
    iTaperedPhysicalAmbient hε hεi '' iThickCore=
      (fun q : parameterCylinder => (iClosedStripSystem.gluedHomeomorph q : UnitSpace)) ''
        iOriginalTaperLabelDomain ((25/24)*ε) := by
  ext x
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨q,hq⟩ := iClosedStripSystem.gluedHomeomorph.surjective ⟨p,hp⟩
    have he : (iClosedStripSystem.gluedHomeomorph q : UnitSpace)=p := congrArg Subtype.val hq
    have ht : iOriginalTaperedParameter hε hεi q∈iOriginalTaperLabelDomain ((25/24)*ε) := by
      change |(iOriginalTaperedParameter hε hεi q : UnitSpace) 0|≤
          iTaperedSourceWidth ((25/24)*ε) ((iOriginalTaperedParameter hε hεi q : UnitSpace) 2) ∧
        |(iOriginalTaperedParameter hε hεi q : UnitSpace) 1|≤
          iTaperedSourceWidth ((25/24)*ε) ((iOriginalTaperedParameter hε hεi q : UnitSpace) 2)
      rw [iOriginalTaperedParameter_height]
      exact iOriginalTaperedParameter_label_bounds hε hεi q
    refine ⟨iOriginalTaperedParameter hε hεi q,ht,?_⟩
    change (iClosedStripSystem.gluedHomeomorph (iOriginalTaperedParameter hε hεi q) : UnitSpace)=x
    calc
      _ = iTaperedPhysicalAmbient hε hεi (iClosedStripSystem.gluedHomeomorph q : UnitSpace) :=
        (iTaperedPhysicalAmbient_original_core hε hεi q).symm
      _ = iTaperedPhysicalAmbient hε hεi p := congrArg (iTaperedPhysicalAmbient hε hεi) he
      _ = x := hx
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨p,hp⟩ := iOriginalTaperedParameter_preimage hε hεi q hq
    refine ⟨iClosedStripSystem.gluedHomeomorph p,(iClosedStripSystem.gluedHomeomorph p).property,?_⟩
    rw [iTaperedPhysicalAmbient_original_core,hp]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iOriginalTaperedParameter_preimage
#print axioms RicciVerification.Grushin.Wu.iTaperedPhysicalAmbient_image_original_core
