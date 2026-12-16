module

public import RicciVerification.GrushinChildTwists
public import RicciVerification.GrushinChildContainment

/-! Actual continuous maps on the 49 source parameter strips.
The finite source twist certificates produce exact equality on every whole
common face. These are actual R^3 functions with source bend/similarity
formulas; this module does not assume or assert the later global tube map. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

def stripPoint (a b s : ℝ) : UnitSpace := WithLp.toLp 2 ![a,b,s]

def stripToSource (j : Fin 49) (q : UnitSpace) : UnitSpace :=
  WithLp.toLp 2 ![7*q 0,7*q 1,7*(q 2-(j.val : ℝ))]

def quarterInput (t : Fin 4) (q : UnitSpace) : UnitSpace :=
  WithLp.toLp 2 ![quarterX t (q 0) (q 1),quarterY t (q 0) (q 1),q 2]

theorem continuous_stripToSource (j : Fin 49) : Continuous (stripToSource j) := by
  unfold stripToSource
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro r
  fin_cases r <;> dsimp <;> fun_prop

theorem continuous_quarterInput (t : Fin 4) : Continuous (quarterInput t) := by
  unfold quarterInput
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro r
  fin_cases t <;> fin_cases r <;> dsimp [quarterX,quarterY] <;> fun_prop

theorem quarterInput_strip_entry (j : Fin 49) (t : Fin 4) (a b : ℝ) :
    quarterInput t (stripToSource j (stripPoint a b j.val))=
      stripPoint (7*quarterX t a b) (7*quarterY t a b) 0 := by
  ext r
  fin_cases t <;> fin_cases r <;>
    norm_num [quarterInput,quarterX,quarterY,stripToSource,stripPoint] <;> ring

theorem quarterInput_strip_exit (j : Fin 49) (t : Fin 4) (a b : ℝ) :
    quarterInput t (stripToSource j (stripPoint a b ((j.val : ℝ)+1)))=
      stripPoint (7*quarterX t a b) (7*quarterY t a b) 7 := by
  ext r
  fin_cases t <;> fin_cases r <;>
    norm_num [quarterInput,quarterX,quarterY,stripToSource,stripPoint] <;> ring

theorem lBend_entry_plane (a b : ℝ) : lBend (stripPoint a b 0)=stripPoint a b 0 := by
  ext r
  fin_cases r <;> norm_num [lBend,stripPoint,bendY,bendZ]

theorem lBend_exit_plane (a b : ℝ) : lBend (stripPoint a b 7)=stripPoint a (7/2) (7/2-b) := by
  ext r
  fin_cases r <;> norm_num [lBend,stripPoint,bendY,bendZ] <;> ring

theorem gridCoord_gridNeg (a : GridPoint) (r : Fin 3) :
    gridCoord (gridNeg a) r= -gridCoord a r := by
  fin_cases r <;> rfl

def iStripMap (j : Fin 49) (q : UnitSpace) : UnitSpace :=
  iChildMap j (if UnitStraight iCoreVertices j then quarterInput (iChildTwist j) (stripToSource j q)
    else lBend (quarterInput (iChildTwist j) (stripToSource j q)))

theorem continuous_iStripMap (j : Fin 49) : Continuous (iStripMap j) := by
  have hc : Continuous (iChildMap j) := (unitSimilarityHomeomorph _ _).continuous
  change Continuous (fun q => iChildMap j (if UnitStraight iCoreVertices j then
    quarterInput (iChildTwist j) (stripToSource j q)
    else lBend (quarterInput (iChildTwist j) (stripToSource j q))))
  by_cases h : UnitStraight iCoreVertices j
  · simp only [if_pos h]
    exact hc.comp ((continuous_quarterInput (iChildTwist j)).comp (continuous_stripToSource j))
  · simp only [if_neg h]
    exact hc.comp (continuous_lBend.comp ((continuous_quarterInput (iChildTwist j)).comp (continuous_stripToSource j)))

theorem iStripMap_entry_coordinate (j : Fin 49) (a b : ℝ) (r : Fin 3) :
    iStripMap j (stripPoint a b j.val) r=corePoint (unitPoint iCoreVertices j 0) r+
      a*(gridCoord (twistedEntryAxis iCoreVertices j (iChildTwist j) 0) r : ℝ)+
      b*(gridCoord (twistedEntryAxis iCoreVertices j (iChildTwist j) 1) r : ℝ) := by
  unfold iStripMap
  rw [quarterInput_strip_entry]
  split_ifs with h
  all_goals try rw [lBend_entry_plane]
  all_goals rw [iChildMap_coordinate]
  all_goals have hf := quarterFrame_real (unitAxis iCoreVertices j 0) (unitAxis iCoreVertices j 1) (iChildTwist j) a b r
  all_goals dsimp only [twistedEntryAxis]
  all_goals norm_num [Fin.sum_univ_three,stripPoint]
  all_goals nlinarith [hf]

theorem iStripMap_exit_coordinate (j : Fin 49) (a b : ℝ) (r : Fin 3) :
    iStripMap j (stripPoint a b ((j.val : ℝ)+1)) r=corePoint (unitPoint iCoreVertices j 2) r+
      a*(gridCoord (twistedExitAxis iCoreVertices j (iChildTwist j) 0) r : ℝ)+
      b*(gridCoord (twistedExitAxis iCoreVertices j (iChildTwist j) 1) r : ℝ) := by
  unfold iStripMap
  rw [quarterInput_strip_exit]
  split_ifs with h
  · rw [iChildMap_coordinate]
    have he := congrArg (fun q : UnitSpace => q r) (iChildMap_straight_end j h)
    rw [iChildMap_coordinate] at he
    have hf := quarterFrame_real (unitAxis iCoreVertices j 0) (unitAxis iCoreVertices j 1) (iChildTwist j) a b r
    simp only [twistedExitAxis,h,ite_true]
    norm_num [Fin.sum_univ_three,stripPoint,corePoint,gridCoord] at he hf ⊢
    nlinarith [hf]
  · rw [lBend_exit_plane,iChildMap_coordinate]
    have he := congrArg (fun q : UnitSpace => q r) (iChildMap_bent_end j h)
    rw [iChildMap_coordinate] at he
    have hf := quarterFrame_real (unitAxis iCoreVertices j 0) (gridNeg (unitAxis iCoreVertices j 2)) (iChildTwist j) a b r
    simp only [twistedExitAxis,h,ite_false]
    simp only [gridCoord_gridNeg,Int.cast_neg] at hf
    norm_num [Fin.sum_univ_three,stripPoint,corePoint,gridCoord] at he hf ⊢
    nlinarith [hf]

def lStripMap (j : Fin 49) (q : UnitSpace) : UnitSpace :=
  lChildMap j (if UnitStraight lCoreVertices j then quarterInput (lChildTwist j) (stripToSource j q)
    else lBend (quarterInput (lChildTwist j) (stripToSource j q)))

theorem continuous_lStripMap (j : Fin 49) : Continuous (lStripMap j) := by
  have hc : Continuous (lChildMap j) := (unitSimilarityHomeomorph _ _).continuous
  change Continuous (fun q => lChildMap j (if UnitStraight lCoreVertices j then
    quarterInput (lChildTwist j) (stripToSource j q)
    else lBend (quarterInput (lChildTwist j) (stripToSource j q))))
  by_cases h : UnitStraight lCoreVertices j
  · simp only [if_pos h]
    exact hc.comp ((continuous_quarterInput (lChildTwist j)).comp (continuous_stripToSource j))
  · simp only [if_neg h]
    exact hc.comp (continuous_lBend.comp ((continuous_quarterInput (lChildTwist j)).comp (continuous_stripToSource j)))

theorem lStripMap_entry_coordinate (j : Fin 49) (a b : ℝ) (r : Fin 3) :
    lStripMap j (stripPoint a b j.val) r=corePoint (unitPoint lCoreVertices j 0) r+
      a*(gridCoord (twistedEntryAxis lCoreVertices j (lChildTwist j) 0) r : ℝ)+
      b*(gridCoord (twistedEntryAxis lCoreVertices j (lChildTwist j) 1) r : ℝ) := by
  unfold lStripMap
  rw [quarterInput_strip_entry]
  split_ifs with h
  all_goals try rw [lBend_entry_plane]
  all_goals rw [lChildMap_coordinate]
  all_goals have hf := quarterFrame_real (unitAxis lCoreVertices j 0) (unitAxis lCoreVertices j 1) (lChildTwist j) a b r
  all_goals dsimp only [twistedEntryAxis]
  all_goals norm_num [Fin.sum_univ_three,stripPoint]
  all_goals nlinarith [hf]

theorem lStripMap_exit_coordinate (j : Fin 49) (a b : ℝ) (r : Fin 3) :
    lStripMap j (stripPoint a b ((j.val : ℝ)+1)) r=corePoint (unitPoint lCoreVertices j 2) r+
      a*(gridCoord (twistedExitAxis lCoreVertices j (lChildTwist j) 0) r : ℝ)+
      b*(gridCoord (twistedExitAxis lCoreVertices j (lChildTwist j) 1) r : ℝ) := by
  unfold lStripMap
  rw [quarterInput_strip_exit]
  split_ifs with h
  · rw [lChildMap_coordinate]
    have he := congrArg (fun q : UnitSpace => q r) (lChildMap_straight_end j h)
    rw [lChildMap_coordinate] at he
    have hf := quarterFrame_real (unitAxis lCoreVertices j 0) (unitAxis lCoreVertices j 1) (lChildTwist j) a b r
    simp only [twistedExitAxis,h,ite_true]
    norm_num [Fin.sum_univ_three,stripPoint,corePoint,gridCoord] at he hf ⊢
    nlinarith [hf]
  · rw [lBend_exit_plane,lChildMap_coordinate]
    have he := congrArg (fun q : UnitSpace => q r) (lChildMap_bent_end j h)
    rw [lChildMap_coordinate] at he
    have hf := quarterFrame_real (unitAxis lCoreVertices j 0) (gridNeg (unitAxis lCoreVertices j 2)) (lChildTwist j) a b r
    simp only [twistedExitAxis,h,ite_false]
    simp only [gridCoord_gridNeg,Int.cast_neg] at hf
    norm_num [Fin.sum_univ_three,stripPoint,corePoint,gridCoord] at he hf ⊢
    nlinarith [hf]

/-- The actual maps agree on every entire source strip face, for all transverse inputs. -/
theorem iStripMap_whole_seam (j : Fin 48) (a b : ℝ) :
    iStripMap j.castSucc (stripPoint a b ((j.val : ℝ)+1))=
      iStripMap j.succ (stripPoint a b ((j.val : ℝ)+1)) := by
  have ht : (j.succ.val : ℝ)=(j.val : ℝ)+1 := by norm_num [Fin.val_succ]
  ext r
  have hl := iStripMap_exit_coordinate j.castSucc a b r
  have hr := iStripMap_entry_coordinate j.succ a b r
  simp only [Fin.val_castSucc] at hl
  rw [ht] at hr
  rw [hl,hr]
  rw [source_child_endpoint_match.1 j,source_twisted_child_seams.1 j 0,
    source_twisted_child_seams.1 j 1]

/-- The actual maps agree on every entire source strip face, for all transverse inputs. -/
theorem lStripMap_whole_seam (j : Fin 48) (a b : ℝ) :
    lStripMap j.castSucc (stripPoint a b ((j.val : ℝ)+1))=
      lStripMap j.succ (stripPoint a b ((j.val : ℝ)+1)) := by
  have ht : (j.succ.val : ℝ)=(j.val : ℝ)+1 := by norm_num [Fin.val_succ]
  ext r
  have hl := lStripMap_exit_coordinate j.castSucc a b r
  have hr := lStripMap_entry_coordinate j.succ a b r
  simp only [Fin.val_castSucc] at hl
  rw [ht] at hr
  rw [hl,hr]
  rw [source_child_endpoint_match.2 j,source_twisted_child_seams.2 j 0,
    source_twisted_child_seams.2 j 1]

end RicciVerification.Grushin.Wu
end
