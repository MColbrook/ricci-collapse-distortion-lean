module

public import RicciVerification.GrushinEndpointDisplacement
public import RicciVerification.GrushinOriginalFibreHeight

/-! Exact ORIGINAL straight end stubs, retaining every transverse label.
The whole first and last original strips have literal coordinate formulas.
Their mixed physical heights are label independent, including complete
endcaps. Finite signed frames are ordinary kernel decide. No tapered image
or width profile is inferred without a separate parameter-image proof. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

 theorem source_i_straight_cap_frames : ∀j : Fin 49,(j=0 ∨ j=48) →
    UnitStraight iCoreVertices j ∧ unitAxis iCoreVertices j 2=(0,0,1) ∧
      twistedEntryAxis iCoreVertices j (iChildTwist j) 0=(1,0,0) ∧
      twistedEntryAxis iCoreVertices j (iChildTwist j) 1=(0,1,0) ∧
      unitPoint iCoreVertices j 0=(if j=0 then (0,0,0) else (0,0,12)) := by decide

 theorem iStripMap_straight_parameter_displacement (j : Fin 49) (hj : UnitStraight iCoreVertices j)
    (a b s : ℝ) :
    iStripMap j (stripPoint a b ((j.val : ℝ)+s))=iStripMap j (stripPoint a b (j.val : ℝ))+
      s • gridDirectionVector (unitAxis iCoreVertices j 2) := by
  let Q := stripPoint (7*quarterX (iChildTwist j) a b) (7*quarterY (iChildTwist j) a b) (7*s)
  have h := congrArg (iChildMap j) (unitSpace_entry_displacement Q)
  rw [iChildMap_translate_axis] at h
  have hL : iStripMap j (stripPoint a b ((j.val : ℝ)+s))=iChildMap j Q := by
    simpa only [ite_eq_left hj] using iStripMap_parameter_formula j a b s
  have hR : iChildMap j (stripPoint (Q 0) (Q 1) 0)=iStripMap j (stripPoint a b (j.val : ℝ)) := by
    change iChildMap j (stripPoint (7*quarterX (iChildTwist j) a b) (7*quarterY (iChildTwist j) a b) 0)=_
    simpa only [ite_eq_left hj,mul_zero,add_zero] using (iStripMap_parameter_formula j a b 0).symm
  rw [hR] at h
  have hs : Q 2/7=s := by change (7*s)/7=s;ring
  rw [hs] at h
  exact hL.trans h

 private theorem iStripMap_cap_entry (j : Fin 49) (hj : j=0 ∨ j=48) (a b : ℝ) :
    iStripMap j (stripPoint a b (j.val : ℝ))=stripPoint a b (if j=0 then 0 else 6) := by
  have hc := source_i_straight_cap_frames j hj
  ext d
  have hn := iStripMap_entry_coordinate j a b d
  rw [hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2] at hn
  by_cases hz : j=0 <;> fin_cases d <;>
    norm_num [hz,corePoint,gridCoord,stripPoint] at hn ⊢ <;> exact hn

 theorem iStripMap_first_stub (a b t : ℝ) :
    iStripMap (0 : Fin 49) (stripPoint a b t)=stripPoint a b t := by
  have hc := source_i_straight_cap_frames 0 (Or.inl rfl)
  have h := iStripMap_straight_parameter_displacement 0 hc.1 a b t
  rw [iStripMap_cap_entry 0 (Or.inl rfl),hc.2.1] at h
  norm_num only [Fin.val_zero,Nat.cast_zero,zero_add,ite_true] at h
  exact h.trans (by ext d;fin_cases d <;> simp [gridDirectionVector,gridCoord,stripPoint] <;> ring)

 theorem iStripMap_last_stub (a b t : ℝ) :
    iStripMap (48 : Fin 49) (stripPoint a b t)=stripPoint a b (t-42) := by
  have hc := source_i_straight_cap_frames 48 (Or.inr rfl)
  have h := iStripMap_straight_parameter_displacement 48 hc.1 a b (t-48)
  have ht : (((48 : Fin 49).val : ℝ)+(t-48))=t := by norm_num <;> ring
  rw [ht,iStripMap_cap_entry 48 (Or.inr rfl),hc.2.1] at h
  norm_num only [Fin.reduceEq,ite_false] at h
  exact h.trans (by ext d;fin_cases d <;> simp [gridDirectionVector,gridCoord,stripPoint] <;> ring)

 theorem iOriginalCore_first_stub (q : parameterCylinder) (hq : (q : UnitSpace) 2≤1) :
    (iClosedStripSystem.gluedHomeomorph q : UnitSpace)=stripPoint ((q : UnitSpace) 0) ((q : UnitSpace) 1) ((q : UnitSpace) 2) := by
  have hm : (q : UnitSpace)∈parameterStrip (0 : Fin 49) :=
    ⟨q.property.1,q.property.2.1,by norm_num;exact ⟨q.property.2.2.1,hq⟩⟩
  rw [iClosedStripSystem_glued_apply 0 q hm]
  have he : (q : UnitSpace)=stripPoint ((q : UnitSpace) 0) ((q : UnitSpace) 1) ((q : UnitSpace) 2) := by
    ext d;fin_cases d <;> rfl
  exact (congrArg (iStripMap 0) he).trans (iStripMap_first_stub _ _ _)

 theorem iOriginalCore_last_stub (q : parameterCylinder) (hq : 48≤(q : UnitSpace) 2) :
    (iClosedStripSystem.gluedHomeomorph q : UnitSpace)=stripPoint ((q : UnitSpace) 0) ((q : UnitSpace) 1) ((q : UnitSpace) 2-42) := by
  have hm : (q : UnitSpace)∈parameterStrip (48 : Fin 49) :=
    ⟨q.property.1,q.property.2.1,by norm_num;exact ⟨hq,q.property.2.2.2⟩⟩
  rw [iClosedStripSystem_glued_apply 48 q hm]
  have he : (q : UnitSpace)=stripPoint ((q : UnitSpace) 0) ((q : UnitSpace) 1) ((q : UnitSpace) 2) := by
    ext d;fin_cases d <;> rfl
  exact (congrArg (iStripMap 48) he).trans (iStripMap_last_stub _ _ _)

 theorem iMixedParameterHeight_first_stub {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    (q : parameterCylinder) (hq : (q : UnitSpace) 2≤1) :
    iMixedParameterHeight hδ0 hδ1 q=(1-6*δ/7)*(q : UnitSpace) 2 := by
  rw [iMixedParameterHeight_formula,iOriginalCore_first_stub q hq]
  change (1-δ)*(q : UnitSpace) 2+δ*(q : UnitSpace) 2/7=_
  ring

 theorem iMixedParameterHeight_last_stub {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    (q : parameterCylinder) (hq : 48≤(q : UnitSpace) 2) :
    iMixedParameterHeight hδ0 hδ1 q=7-(1-6*δ/7)*(49-(q : UnitSpace) 2) := by
  rw [iMixedParameterHeight_formula,iOriginalCore_last_stub q hq]
  change (1-δ)*((q : UnitSpace) 2-42)+δ*(q : UnitSpace) 2/7=_
  ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.source_i_straight_cap_frames
#print axioms RicciVerification.Grushin.Wu.iStripMap_straight_parameter_displacement
#print axioms RicciVerification.Grushin.Wu.iStripMap_first_stub
#print axioms RicciVerification.Grushin.Wu.iStripMap_last_stub
#print axioms RicciVerification.Grushin.Wu.iOriginalCore_first_stub
#print axioms RicciVerification.Grushin.Wu.iOriginalCore_last_stub
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_first_stub
#print axioms RicciVerification.Grushin.Wu.iMixedParameterHeight_last_stub
