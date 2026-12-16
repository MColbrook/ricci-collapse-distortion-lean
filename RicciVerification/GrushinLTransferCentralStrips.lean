module

public import RicciVerification.GrushinLTransferCentralNodes
public import RicciVerification.GrushinLTransferCentralGeometry

/-! Universal real central half-strip identities, followed by the ACTUAL
marked transfer on every original closed lower central parameter point.
The original X offset is retained through the actual I entry coordinates;
all source transverse labels and the original source time remain unchanged. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem iCentralStrip_lower (a b s : ℝ) (hs0 : 0≤s) (hs1 : s≤1/2) :
    iStripMap 24 (stripPoint a b (24+s))=
      stripPoint (iStripMap 24 (stripPoint a b 24) 0) (iStripMap 24 (stripPoint a b 24) 1) (3+s) := by
  have h := iStripMap_lower_half_affine (24 : Fin 49) a b (2*s) (by linarith only [hs0]) (by linarith only [hs1])
  rw [show ((24 : Fin 49).val : ℝ)+(2*s)/2=24+s by norm_num <;> ring,
    show ((24 : Fin 49).val : ℝ)+0=24 by norm_num,
    show ((24 : Fin 49).val : ℝ)+1/2=49/2 by norm_num,iCentralStrip_middle] at h
  rw [h]
  ext r
  fin_cases r
  · change (1-2*s)*iStripMap 24 (stripPoint a b 24) 0+(2*s)*iStripMap 24 (stripPoint a b 24) 0=
      iStripMap 24 (stripPoint a b 24) 0
    ring
  · change (1-2*s)*iStripMap 24 (stripPoint a b 24) 1+(2*s)*iStripMap 24 (stripPoint a b 24) 1=
      iStripMap 24 (stripPoint a b 24) 1
    ring
  · change (1-2*s)*iStripMap 24 (stripPoint a b 24) 2+(2*s)*(7/2)=3+s
    rw [iCentralStrip_entry_height]
    ring

 theorem lCentralStrip_lower (a b s : ℝ) (hs0 : 0≤s) (hs1 : s≤1/2) :
    lStripMap 24 (stripPoint a b (24+s))=
      stripPoint (iStripMap 24 (stripPoint a b 24) 0) (iStripMap 24 (stripPoint a b 24) 1)
        (3+(1-2*iStripMap 24 (stripPoint a b 24) 1)*s) := by
  have h := lStripMap_lower_half_affine (24 : Fin 49) a b (2*s) (by linarith only [hs0]) (by linarith only [hs1])
  rw [show ((24 : Fin 49).val : ℝ)+(2*s)/2=24+s by norm_num <;> ring,
    show ((24 : Fin 49).val : ℝ)+0=24 by norm_num,
    show ((24 : Fin 49).val : ℝ)+1/2=49/2 by norm_num,lCentralStrip_entry,lCentralStrip_middle] at h
  rw [h]
  ext r
  fin_cases r
  · change (1-2*s)*iStripMap 24 (stripPoint a b 24) 0+(2*s)*iStripMap 24 (stripPoint a b 24) 0=
      iStripMap 24 (stripPoint a b 24) 0
    ring
  · change (1-2*s)*iStripMap 24 (stripPoint a b 24) 1+(2*s)*iStripMap 24 (stripPoint a b 24) 1=
      iStripMap 24 (stripPoint a b 24) 1
    ring
  · change (1-2*s)*iStripMap 24 (stripPoint a b 24) 2+(2*s)*(7/2-iStripMap 24 (stripPoint a b 24) 1)=
      3+(1-2*iStripMap 24 (stripPoint a b 24) 1)*s
    rw [iCentralStrip_entry_height]
    ring

 theorem lCentralStrip_lower_relative (a b s : ℝ) (hs0 : 0≤s) (hs1 : s≤1/2) :
    lStripMap 24 (stripPoint a b (24+s))=
      stripPoint (iStripMap 24 (stripPoint a b (24+s)) 0) (iStripMap 24 (stripPoint a b (24+s)) 1)
        (3+(1-2*iStripMap 24 (stripPoint a b (24+s)) 1)*(iStripMap 24 (stripPoint a b (24+s)) 2-3)) := by
  simp only [lCentralStrip_lower a b s hs0 hs1,iCentralStrip_lower a b s hs0 hs1]
  ext r
  fin_cases r <;> norm_num [stripPoint] <;> ring

 theorem lMarkedParentHomeomorph_central_piece_lower (q : parameterStrip 24)
    (hq : (q : UnitSpace) 2≤49/2) :
    (lMarkedParentHomeomorph (iStripParentPoint 24 q) : UnitSpace)=lStripMap 24 (q : UnitSpace) := by
  have ht := q.property.2.2
  norm_num at ht
  let s : ℝ := (q : UnitSpace) 2-24
  have hs0 : 0≤s := by dsimp only [s];linarith only [ht.1]
  have hs1 : s≤1/2 := by dsimp only [s];linarith only [hq]
  have he : (q : UnitSpace)=stripPoint ((q : UnitSpace) 0) ((q : UnitSpace) 1) (24+s) := by
    apply eq_stripPoint_of_third
    dsimp only [s]
    ring
  have hz : (iStripParentPoint 24 q : UnitSpace) 2=3+s := by
    rw [iStripParentPoint_apply,he,iCentralStrip_lower _ _ s hs0 hs1]
    rfl
  have hc : (iStripParentPoint 24 q : UnitSpace)∈iChildBlock 24 := iStripMap_mem_child 24 q.property
  rw [lMarkedParentHomeomorph_central_lower (iStripParentPoint 24 q) hc (by linarith only [hz,hs1])]
  have hr := lCentralStrip_lower_relative ((q : UnitSpace) 0) ((q : UnitSpace) 1) s hs0 hs1
  simpa only [←he,iStripParentPoint_apply] using hr.symm

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iCentralStrip_lower
#print axioms RicciVerification.Grushin.Wu.lCentralStrip_lower
#print axioms RicciVerification.Grushin.Wu.lCentralStrip_lower_relative
#print axioms RicciVerification.Grushin.Wu.lMarkedParentHomeomorph_central_piece_lower
