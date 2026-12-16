module

public import RicciVerification.GrushinChildShellMarkedFaces

/-! Actual adjacent source children and target child shell maps agree
on the ENTIRE common closed cap annulus. The original whole-strip seam
proofs are reused at actual marked radial coordinates, not only cardinal
samples. Inner cap disks and infinite gluing are separate obligations. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundAnnulusPointAtHeight (x : roundCrossAnnulus) (s : AngularContractionTime) : roundAnnulusCylinder :=
    ⟨joinCrossHeight (x : CrossSpace) (s : ℝ),by
      constructor
      · rw [crossCoordinates_joinCrossHeight]
        exact x.property
      · exact s.property⟩

 theorem roundAnnulusPointAtHeight_apply (x : roundCrossAnnulus) (s : AngularContractionTime) :
    (roundAnnulusPointAtHeight x s : UnitSpace)=joinCrossHeight (x : CrossSpace) (s : ℝ) := rfl

 theorem roundChartStripParameter_coordinates (j : Fin 49) (q : roundAnnulusCylinder) :
    (roundChartStripParameter j q : UnitSpace)=
      stripPoint (markedCrossMap (crossCoordinates (q : UnitSpace)) 0/7)
        (markedCrossMap (crossCoordinates (q : UnitSpace)) 1/7) ((j.val : ℝ)+(q : UnitSpace) 2) := by
  rw [roundChartStripParameter_apply]
  change sourceToStrip j (joinCrossHeight (markedCrossMap (crossCoordinates (q : UnitSpace))) (7*(q : UnitSpace) 2))=_
  ext k
  fin_cases k
  · rfl
  · rfl
  · change (7*(q : UnitSpace) 2)/7+(j.val : ℝ)=(j.val : ℝ)+(q : UnitSpace) 2
    ring

 theorem roundChartStripParameter_cap_coordinates (j : Fin 49) (x : roundCrossAnnulus)
    (s : AngularContractionTime) :
    (roundChartStripParameter j (roundAnnulusPointAtHeight x s) : UnitSpace)=
      stripPoint (markedCrossMap (x : CrossSpace) 0/7) (markedCrossMap (x : CrossSpace) 1/7)
        ((j.val : ℝ)+(s : ℝ)) := by
  rw [roundChartStripParameter_coordinates,roundAnnulusPointAtHeight_apply,crossCoordinates_joinCrossHeight] <;> rfl

 theorem roundSourceChildMap_cap_seam (j : Fin 48) (x : roundCrossAnnulus) :
    roundSourceChildMap j.castSucc (roundAnnulusPointAtHeight x ⟨1,by norm_num⟩ : UnitSpace)=
      roundSourceChildMap j.succ (roundAnnulusPointAtHeight x ⟨0,by norm_num⟩ : UnitSpace) := by
  have ht : (j.succ.val : ℝ)=(j.val : ℝ)+1 := by norm_num [Fin.val_succ]
  rw [roundAnnulusPointAtHeight_apply,roundAnnulusPointAtHeight_apply]
  unfold roundSourceChildMap
  rw [crossCoordinates_joinCrossHeight,crossCoordinates_joinCrossHeight]
  change joinCrossHeight ((1/49 : ℝ) • (x : CrossSpace)) (((j.val : ℝ)+1)/49)=
    joinCrossHeight ((1/49 : ℝ) • (x : CrossSpace)) (((j.succ.val : ℝ)+0)/49)
  rw [ht,add_zero]

 theorem iChildFiniteRoundShellPoint_cap_seam (j : Fin 48) (x : roundCrossAnnulus) :
    iChildFiniteRoundShellPoint j.castSucc (roundAnnulusPointAtHeight x ⟨1,by norm_num⟩)=
      iChildFiniteRoundShellPoint j.succ (roundAnnulusPointAtHeight x ⟨0,by norm_num⟩) := by
  have ht : (j.succ.val : ℝ)=(j.val : ℝ)+1 := by norm_num [Fin.val_succ]
  rw [iChildFiniteRoundShellPoint_marked_faces j.castSucc (roundAnnulusPointAtHeight x ⟨1,by norm_num⟩) (Or.inr (Or.inr rfl)),
    iChildFiniteRoundShellPoint_marked_faces j.succ (roundAnnulusPointAtHeight x ⟨0,by norm_num⟩) (Or.inr (Or.inl rfl)),
    roundChartStripParameter_cap_coordinates,roundChartStripParameter_cap_coordinates]
  change iStripMap j.castSucc (stripPoint (markedCrossMap (x : CrossSpace) 0/7)
      (markedCrossMap (x : CrossSpace) 1/7) ((j.val : ℝ)+1))=
    iStripMap j.succ (stripPoint (markedCrossMap (x : CrossSpace) 0/7)
      (markedCrossMap (x : CrossSpace) 1/7) ((j.succ.val : ℝ)+0))
  rw [ht,add_zero]
  exact iStripMap_whole_seam j _ _

 theorem lChildFiniteRoundShellPoint_cap_seam (j : Fin 48) (x : roundCrossAnnulus) :
    lChildFiniteRoundShellPoint j.castSucc (roundAnnulusPointAtHeight x ⟨1,by norm_num⟩)=
      lChildFiniteRoundShellPoint j.succ (roundAnnulusPointAtHeight x ⟨0,by norm_num⟩) := by
  have ht : (j.succ.val : ℝ)=(j.val : ℝ)+1 := by norm_num [Fin.val_succ]
  rw [lChildFiniteRoundShellPoint_marked_faces j.castSucc (roundAnnulusPointAtHeight x ⟨1,by norm_num⟩) (Or.inr (Or.inr rfl)),
    lChildFiniteRoundShellPoint_marked_faces j.succ (roundAnnulusPointAtHeight x ⟨0,by norm_num⟩) (Or.inr (Or.inl rfl)),
    roundChartStripParameter_cap_coordinates,roundChartStripParameter_cap_coordinates]
  change lStripMap j.castSucc (stripPoint (markedCrossMap (x : CrossSpace) 0/7)
      (markedCrossMap (x : CrossSpace) 1/7) ((j.val : ℝ)+1))=
    lStripMap j.succ (stripPoint (markedCrossMap (x : CrossSpace) 0/7)
      (markedCrossMap (x : CrossSpace) 1/7) ((j.succ.val : ℝ)+0))
  rw [ht,add_zero]
  exact lStripMap_whole_seam j _ _


end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundAnnulusPointAtHeight
#print axioms RicciVerification.Grushin.Wu.roundAnnulusPointAtHeight_apply
#print axioms RicciVerification.Grushin.Wu.roundChartStripParameter_coordinates
#print axioms RicciVerification.Grushin.Wu.roundChartStripParameter_cap_coordinates
#print axioms RicciVerification.Grushin.Wu.roundSourceChildMap_cap_seam
#print axioms RicciVerification.Grushin.Wu.iChildFiniteRoundShellPoint_cap_seam
#print axioms RicciVerification.Grushin.Wu.lChildFiniteRoundShellPoint_cap_seam
