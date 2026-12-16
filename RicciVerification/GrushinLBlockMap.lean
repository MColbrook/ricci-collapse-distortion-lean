module

public import RicciVerification.GrushinBlocks
public import RicciVerification.GrushinBendAlgebra

/-! Explicit genuine homeomorphism of the printed I and L blocks.
The y/z bend and its exact inverse are algebraic, using the source miter
plane y+z=7/2. Every map uses literal Euclidean R^3 and the exact printed
closed block sets. Quantitative norm bounds are supplied separately.
No tube-annulus extension or infinite embedding is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

/-- The actual R^3 bend, leaving its first coordinate unchanged. -/
def lBend (q : ThreeSpace) : ThreeSpace :=
  WithLp.toLp 2 ![q 0,bendY (q 1) (q 2),bendZ (q 1) (q 2)]

/-- Its actual R^3 inverse on the L block. -/
def lUnbend (q : ThreeSpace) : ThreeSpace :=
  WithLp.toLp 2 ![q 0,unbendA (q 1) (q 2),unbendS (q 1) (q 2)]

theorem lBlock_mem_rectangle {q : ThreeSpace} (hq : q∈lBlock) : InLRectangle (q 1) (q 2) := by
  rcases hq with ⟨_,⟨hy0,hy1⟩,⟨hz0,hz1⟩⟩ | ⟨_,⟨hy0,hy1⟩,⟨hz0,hz1⟩⟩
  · exact Or.inl ⟨hy0,hy1,hz0,hz1⟩
  · exact Or.inr ⟨hy0,hy1,hz0,hz1⟩

theorem lBend_mem_lBlock {q : ThreeSpace} (hq : q∈iBlock) : lBend q∈lBlock := by
  have h := bend_mem_L hq.2.1.1 hq.2.1.2 hq.2.2.1 hq.2.2.2
  rcases h with ⟨hy0,hy1,hz0,hz1⟩ | ⟨hy0,hy1,hz0,hz1⟩
  · exact Or.inl ⟨hq.1,⟨hy0,hy1⟩,⟨hz0,hz1⟩⟩
  · exact Or.inr ⟨hq.1,⟨hy0,hy1⟩,⟨hz0,hz1⟩⟩

theorem lUnbend_mem_iBlock {q : ThreeSpace} (hq : q∈lBlock) : lUnbend q∈iBlock := by
  obtain ⟨ha0,ha1,hs0,hs1⟩ := unbend_mem_rectangle (lBlock_mem_rectangle hq)
  have hx : q 0∈Icc (-3 : ℝ) 3 := by rcases hq with hq | hq <;> exact hq.1
  exact ⟨hx,⟨ha0,ha1⟩,⟨hs0,hs1⟩⟩

theorem lUnbend_lBend {q : ThreeSpace} (hq : q∈iBlock) : lUnbend (lBend q)=q := by
  have h := unbend_bend hq.2.1.1 hq.2.1.2 hq.2.2.1 hq.2.2.2
  ext j
  fin_cases j
  · rfl
  · exact h.1
  · exact h.2

theorem lBend_lUnbend {q : ThreeSpace} (hq : q∈lBlock) : lBend (lUnbend q)=q := by
  have h := bend_unbend (lBlock_mem_rectangle hq)
  ext j
  fin_cases j
  · rfl
  · exact h.1
  · exact h.2

theorem continuous_lBend : Continuous lBend := by
  unfold lBend
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro j
  fin_cases j <;> dsimp [bendY,bendZ] <;> fun_prop

theorem continuous_lUnbend_restrict : Continuous (fun q : lBlock => lUnbend q) := by
  have hA : Continuous (fun q : lBlock => unbendA (q.1 1) (q.1 2)) := by
    unfold unbendA
    fun_prop
  have hS : Continuous (fun q : lBlock => unbendS (q.1 1) (q.1 2)) := by
    unfold unbendS
    apply Continuous.div
    · fun_prop
    · exact continuous_const.sub hA
    · intro q
      have hd := (unbendA_bounds (lBlock_mem_rectangle q.property)).2.2
      linarith
  unfold lUnbend
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro j
  fin_cases j
  · dsimp
    fun_prop
  · exact hA
  · exact hS

/-- An actual bijection of the two literal source block subtypes. -/
def lBlockEquiv : iBlock≃lBlock where
  toFun q := ⟨lBend q,lBend_mem_lBlock q.property⟩
  invFun q := ⟨lUnbend q,lUnbend_mem_iBlock q.property⟩
  left_inv q := Subtype.ext (lUnbend_lBend q.property)
  right_inv q := Subtype.ext (lBend_lUnbend q.property)

/-- The genuine explicit homeomorphism, with no supplied extension hypothesis. -/
def lBlockHomeomorph : iBlock≃ₜlBlock where
  toEquiv := lBlockEquiv
  continuous_toFun := by
    change Continuous (fun q : iBlock => (⟨lBend q,lBend_mem_lBlock q.property⟩ : lBlock))
    exact (continuous_lBend.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    change Continuous (fun q : lBlock => (⟨lUnbend q,lUnbend_mem_iBlock q.property⟩ : iBlock))
    exact continuous_lUnbend_restrict.subtype_mk _

@[simp] theorem lBlockHomeomorph_apply_coe (q : iBlock) :
    (lBlockHomeomorph q : ThreeSpace)=lBend q := rfl

@[simp] theorem lBlockHomeomorph_symm_apply_coe (q : lBlock) :
    (lBlockHomeomorph.symm q : ThreeSpace)=lUnbend q := rfl

end RicciVerification.Grushin.Wu
end
