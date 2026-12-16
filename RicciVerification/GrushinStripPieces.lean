module

public import RicciVerification.GrushinStripMaps
public import Mathlib.Topology.Homeomorph.Lemmas

/-! Actual homeomorphisms from the 49 closed parameter strips onto the
literal source child blocks. The maps use the genuine bend and Euclidean
similarities. This supplies local pieces, not the later global tube extension. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

/-- The actual closed source strip, including its whole square end faces. -/
def parameterStrip (j : Fin 49) : Set UnitSpace :=
  {q | q 0∈Icc (-3/7 : ℝ) (3/7) ∧ q 1∈Icc (-3/7 : ℝ) (3/7) ∧
    q 2∈Icc (j.val : ℝ) ((j.val : ℝ)+1)}

def sourceToStrip (j : Fin 49) (q : UnitSpace) : UnitSpace :=
  stripPoint (q 0/7) (q 1/7) (q 2/7+(j.val : ℝ))

theorem continuous_sourceToStrip (j : Fin 49) : Continuous (sourceToStrip j) := by
  unfold sourceToStrip stripPoint
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro r
  fin_cases r <;> dsimp <;> fun_prop

/-- A genuine global affine homeomorphism, scaling every coordinate by seven. -/
def stripCoordinateHomeomorph (j : Fin 49) : UnitSpace≃ₜUnitSpace where
  toFun := stripToSource j
  invFun := sourceToStrip j
  left_inv q := by
    ext r
    fin_cases r <;> norm_num [stripToSource,sourceToStrip,stripPoint]
  right_inv q := by
    ext r
    fin_cases r <;> norm_num [stripToSource,sourceToStrip,stripPoint] <;> ring
  continuous_toFun := continuous_stripToSource j
  continuous_invFun := continuous_sourceToStrip j

theorem mem_parameterStrip_iff (j : Fin 49) (q : UnitSpace) :
    q∈parameterStrip j ↔ stripToSource j q∈iBlock := by
  change (q 0∈Icc (-3/7 : ℝ) (3/7) ∧ q 1∈Icc (-3/7 : ℝ) (3/7) ∧
    q 2∈Icc (j.val : ℝ) ((j.val : ℝ)+1)) ↔
    (7*q 0∈Icc (-3 : ℝ) 3 ∧ 7*q 1∈Icc (-3 : ℝ) 3 ∧
      7*(q 2-(j.val : ℝ))∈Icc (0 : ℝ) 7)
  simp only [Set.mem_Icc]
  constructor <;> rintro ⟨⟨h0,h1⟩,⟨h2,h3⟩,⟨h4,h5⟩⟩ <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def stripSourceHomeomorph (j : Fin 49) : parameterStrip j≃ₜiBlock :=
  (stripCoordinateHomeomorph j).subtype (mem_parameterStrip_iff j)

def quarterInverse (t : Fin 4) : Fin 4 := ![0,3,2,1] t

/-- The exact quarter turn on the entire ambient Euclidean space. -/
def quarterHomeomorph (t : Fin 4) : UnitSpace≃ₜUnitSpace where
  toFun := quarterInput t
  invFun := quarterInput (quarterInverse t)
  left_inv q := by
    ext r
    fin_cases t <;> fin_cases r <;>
      norm_num [quarterInput,quarterInverse,quarterX,quarterY]
  right_inv q := by
    ext r
    fin_cases t <;> fin_cases r <;>
      norm_num [quarterInput,quarterInverse,quarterX,quarterY]
  continuous_toFun := continuous_quarterInput t
  continuous_invFun := continuous_quarterInput (quarterInverse t)

theorem quarterInput_mem_iBlock_iff (t : Fin 4) (q : UnitSpace) :
    q∈iBlock ↔ quarterInput t q∈iBlock := by
  fin_cases t <;>
    norm_num [iBlock,quarterInput,quarterX,quarterY,Set.mem_Icc] <;>
    constructor <;> rintro ⟨⟨h0,h1⟩,⟨h2,h3⟩,⟨h4,h5⟩⟩ <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def quarterBlockHomeomorph (t : Fin 4) : iBlock≃ₜiBlock :=
  (quarterHomeomorph t).subtype (quarterInput_mem_iBlock_iff t)

/-- Actual source bend for a bent child and the identity for a straight child. -/
def kindBlockHomeomorph (straight : Prop) [Decidable straight] :
    iBlock≃ₜ(↑(if straight then iBlock else lBlock : Set UnitSpace)) :=
  if h : straight then
    Homeomorph.setCongr (show iBlock=(if straight then iBlock else lBlock) by simp [h])
  else lBlockHomeomorph.trans
    (Homeomorph.setCongr (show lBlock=(if straight then iBlock else lBlock) by simp [h]))

theorem kindBlockHomeomorph_apply (straight : Prop) [Decidable straight] (q : iBlock) :
    (kindBlockHomeomorph straight q : UnitSpace)=
      if straight then (q : UnitSpace) else lBend q := by
  by_cases h : straight <;> simp [kindBlockHomeomorph,h,Homeomorph.setCongr]

def iSimilarityHomeomorph (j : Fin 49) : UnitSpace≃ₜUnitSpace :=
  unitSimilarityHomeomorph (unitPoint iCoreVertices j 0)
    (signedAxisIsometry (iUnitPermutation j) (unitNeg iCoreVertices j))

def lSimilarityHomeomorph (j : Fin 49) : UnitSpace≃ₜUnitSpace :=
  unitSimilarityHomeomorph (unitPoint lCoreVertices j 0)
    (signedAxisIsometry (lUnitPermutation j) (unitNeg lCoreVertices j))

def iChildSourceHomeomorph (j : Fin 49) : iBlock≃ₜiChildBlock j :=
  (kindBlockHomeomorph (UnitStraight iCoreVertices j)).trans
    ((iSimilarityHomeomorph j).image (if UnitStraight iCoreVertices j then iBlock else lBlock))

def lChildSourceHomeomorph (j : Fin 49) : iBlock≃ₜlChildBlock j :=
  (kindBlockHomeomorph (UnitStraight lCoreVertices j)).trans
    ((lSimilarityHomeomorph j).image (if UnitStraight lCoreVertices j then iBlock else lBlock))

/-- Actual homeomorphism from a closed source strip onto its complete I child. -/
def iStripPieceHomeomorph (j : Fin 49) : parameterStrip j≃ₜiChildBlock j :=
  ((stripSourceHomeomorph j).trans (quarterBlockHomeomorph (iChildTwist j))).trans
    (iChildSourceHomeomorph j)

def lStripPieceHomeomorph (j : Fin 49) : parameterStrip j≃ₜlChildBlock j :=
  ((stripSourceHomeomorph j).trans (quarterBlockHomeomorph (lChildTwist j))).trans
    (lChildSourceHomeomorph j)

/-- Its actual ambient map is exactly the previously checked source formula. -/
theorem iStripPieceHomeomorph_apply (j : Fin 49) (q : parameterStrip j) :
    (iStripPieceHomeomorph j q : UnitSpace)=iStripMap j q := by
  change iChildMap j (kindBlockHomeomorph (UnitStraight iCoreVertices j)
    ((quarterBlockHomeomorph (iChildTwist j)) (stripSourceHomeomorph j q)) : UnitSpace)=_
  rw [kindBlockHomeomorph_apply]
  rfl

theorem lStripPieceHomeomorph_apply (j : Fin 49) (q : parameterStrip j) :
    (lStripPieceHomeomorph j q : UnitSpace)=lStripMap j q := by
  change lChildMap j (kindBlockHomeomorph (UnitStraight lCoreVertices j)
    ((quarterBlockHomeomorph (lChildTwist j)) (stripSourceHomeomorph j q)) : UnitSpace)=_
  rw [kindBlockHomeomorph_apply]
  rfl

end RicciVerification.Grushin.Wu
end
