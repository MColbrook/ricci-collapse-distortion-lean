module

public import RicciVerification.GrushinCollarBoxes
public import RicciVerification.GrushinStripPieces

/-! Genuine closed-strip homeomorphisms onto the widened physical children.
Only transverse coordinates change by25/24. The exact old formulas therefore
still agree on every entire common face. No ambient extension is assumed. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

def collarStretch (q : UnitSpace) : UnitSpace := stripPoint ((25/24)*q 0) ((25/24)*q 1) (q 2)
def collarUnstretch (q : UnitSpace) : UnitSpace := stripPoint ((24/25)*q 0) ((24/25)*q 1) (q 2)

def collarStretchHomeomorph : UnitSpace≃ₜUnitSpace where
  toFun := collarStretch
  invFun := collarUnstretch
  left_inv q := by ext r; fin_cases r <;> norm_num [collarStretch,collarUnstretch,stripPoint] <;> ring
  right_inv q := by ext r; fin_cases r <;> norm_num [collarStretch,collarUnstretch,stripPoint] <;> ring
  continuous_toFun := by
    unfold collarStretch stripPoint
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro r
    fin_cases r <;> dsimp <;> fun_prop
  continuous_invFun := by
    unfold collarUnstretch stripPoint
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro r
    fin_cases r <;> dsimp <;> fun_prop

theorem collarStretch_mem_wideI_iff (q : UnitSpace) : q∈iBlock ↔ collarStretch q∈wideIBlock collarWidth := by
  norm_num [iBlock,wideIBlock,collarWidth,collarStretch,stripPoint,Set.mem_Icc]
  constructor <;> rintro ⟨⟨h0,h1⟩,⟨h2,h3⟩,⟨h4,h5⟩⟩ <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def collarSourceStretch : iBlock≃ₜwideIBlock collarWidth :=
  collarStretchHomeomorph.subtype collarStretch_mem_wideI_iff

theorem collarStretch_quarterInput (t : Fin 4) (q : UnitSpace) :
    collarStretch (quarterInput t q)=quarterInput t (collarStretch q) := by
  ext r
  fin_cases t <;> fin_cases r <;> norm_num [collarStretch,quarterInput,quarterX,quarterY,stripPoint]

theorem collarStretch_stripToSource (j : Fin 49) (q : UnitSpace) :
    collarStretch (stripToSource j q)=stripToSource j (collarStretch q) := by
  ext r
  fin_cases r <;> norm_num [collarStretch,stripToSource,stripPoint] <;> ring

def collarKindHomeomorph (straight : Prop) [Decidable straight] :
    wideIBlock collarWidth≃ₜ(↑(if straight then wideIBlock collarWidth else wideLBlock collarWidth : Set UnitSpace)) :=
  if h : straight then
    Homeomorph.setCongr (show wideIBlock collarWidth=(if straight then wideIBlock collarWidth else wideLBlock collarWidth) by simp [h])
  else (wideLBlockHomeomorph (by norm_num [collarWidth] : collarWidth<7/2)).trans
    (Homeomorph.setCongr (show wideLBlock collarWidth=(if straight then wideIBlock collarWidth else wideLBlock collarWidth) by simp [h]))

theorem collarKindHomeomorph_apply (straight : Prop) [Decidable straight] (q : wideIBlock collarWidth) :
    (collarKindHomeomorph straight q : UnitSpace)=if straight then (q : UnitSpace) else lBend q := by
  by_cases h : straight <;> simp [collarKindHomeomorph,h,wideLBlockHomeomorph,Homeomorph.setCongr]

def iCollarSourceHomeomorph (j : Fin 49) : iBlock≃ₜiCollarChild j :=
  ((collarSourceStretch.trans (collarKindHomeomorph (UnitStraight iCoreVertices j))).trans
    ((iSimilarityHomeomorph j).image (if UnitStraight iCoreVertices j then wideIBlock collarWidth else wideLBlock collarWidth)))

def lCollarSourceHomeomorph (j : Fin 49) : iBlock≃ₜlCollarChild j :=
  ((collarSourceStretch.trans (collarKindHomeomorph (UnitStraight lCoreVertices j))).trans
    ((lSimilarityHomeomorph j).image (if UnitStraight lCoreVertices j then wideIBlock collarWidth else wideLBlock collarWidth)))

def iCollarPieceHomeomorph (j : Fin 49) : parameterStrip j≃ₜiCollarChild j :=
  ((stripSourceHomeomorph j).trans (quarterBlockHomeomorph (iChildTwist j))).trans
    (iCollarSourceHomeomorph j)
def lCollarPieceHomeomorph (j : Fin 49) : parameterStrip j≃ₜlCollarChild j :=
  ((stripSourceHomeomorph j).trans (quarterBlockHomeomorph (lChildTwist j))).trans
    (lCollarSourceHomeomorph j)

def iCollarStripMap (j : Fin 49) (q : UnitSpace) : UnitSpace := iStripMap j (collarStretch q)
def lCollarStripMap (j : Fin 49) (q : UnitSpace) : UnitSpace := lStripMap j (collarStretch q)

theorem iCollarPieceHomeomorph_apply (j : Fin 49) (q : parameterStrip j) :
    (iCollarPieceHomeomorph j q : UnitSpace)=iCollarStripMap j q := by
  change iChildMap j (collarKindHomeomorph (UnitStraight iCoreVertices j)
    (collarSourceStretch ((quarterBlockHomeomorph (iChildTwist j)) (stripSourceHomeomorph j q))) : UnitSpace)=_
  rw [collarKindHomeomorph_apply]
  change iChildMap j (if UnitStraight iCoreVertices j then
    collarStretch (quarterInput (iChildTwist j) (stripToSource j q)) else
    lBend (collarStretch (quarterInput (iChildTwist j) (stripToSource j q))))=_
  rw [collarStretch_quarterInput,collarStretch_stripToSource]
  rfl

theorem lCollarPieceHomeomorph_apply (j : Fin 49) (q : parameterStrip j) :
    (lCollarPieceHomeomorph j q : UnitSpace)=lCollarStripMap j q := by
  change lChildMap j (collarKindHomeomorph (UnitStraight lCoreVertices j)
    (collarSourceStretch ((quarterBlockHomeomorph (lChildTwist j)) (stripSourceHomeomorph j q))) : UnitSpace)=_
  rw [collarKindHomeomorph_apply]
  change lChildMap j (if UnitStraight lCoreVertices j then
    collarStretch (quarterInput (lChildTwist j) (stripToSource j q)) else
    lBend (collarStretch (quarterInput (lChildTwist j) (stripToSource j q))))=_
  rw [collarStretch_quarterInput,collarStretch_stripToSource]
  rfl

theorem continuous_iCollarStripMap (j : Fin 49) : Continuous (iCollarStripMap j) :=
  (continuous_iStripMap j).comp collarStretchHomeomorph.continuous
theorem continuous_lCollarStripMap (j : Fin 49) : Continuous (lCollarStripMap j) :=
  (continuous_lStripMap j).comp collarStretchHomeomorph.continuous

end RicciVerification.Grushin.Wu
end
