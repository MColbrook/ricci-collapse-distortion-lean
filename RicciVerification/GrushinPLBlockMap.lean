module

public import RicciVerification.GrushinLBlockMap
public import RicciVerification.GrushinPLBendAlgebra

/-! Genuine homeomorphism for the new piecewise affine reference bend.
The subtype construction and membership/extensionality proofs reuse the
structure of GrushinLBlockMap (this project), with the new independently
checked scalar formulas. Continuity also holds for the displayed ambient
extensions. No shell map or old whole-boundary equality is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

/-- The actual R^3 bend, leaving its first coordinate unchanged. -/
def plLBend (q : ThreeSpace) : ThreeSpace :=
  WithLp.toLp 2 ![q 0,plBendY (q 1) (q 2),plBendZ (q 1) (q 2)]

/-- Its actual R^3 inverse on the L block. -/
def plLUnbend (q : ThreeSpace) : ThreeSpace :=
  WithLp.toLp 2 ![q 0,unbendA (q 1) (q 2),plUnbendS (q 1) (q 2)]

theorem plLBend_mem_lBlock {q : ThreeSpace} (hq : q∈iBlock) : plLBend q∈lBlock := by
  have h := plBend_mem_L hq.2.1.1 hq.2.1.2 hq.2.2.1 hq.2.2.2
  rcases h with ⟨hy0,hy1,hz0,hz1⟩ | ⟨hy0,hy1,hz0,hz1⟩
  · exact Or.inl ⟨hq.1,⟨hy0,hy1⟩,⟨hz0,hz1⟩⟩
  · exact Or.inr ⟨hq.1,⟨hy0,hy1⟩,⟨hz0,hz1⟩⟩

theorem plLUnbend_mem_iBlock {q : ThreeSpace} (hq : q∈lBlock) : plLUnbend q∈iBlock := by
  obtain ⟨ha0,ha1,hs0,hs1⟩ := plUnbend_mem_rectangle (lBlock_mem_rectangle hq)
  have hx : q 0∈Icc (-3 : ℝ) 3 := by rcases hq with hq | hq <;> exact hq.1
  exact ⟨hx,⟨ha0,ha1⟩,⟨hs0,hs1⟩⟩

theorem plLUnbend_plLBend {q : ThreeSpace} (hq : q∈iBlock) : plLUnbend (plLBend q)=q := by
  have h := plUnbend_plBend hq.2.1.1 hq.2.1.2 hq.2.2.1 hq.2.2.2
  ext j
  fin_cases j
  · rfl
  · exact h.1
  · exact h.2

theorem plLBend_plLUnbend {q : ThreeSpace} (hq : q∈lBlock) : plLBend (plLUnbend q)=q := by
  have h := plBend_plUnbend (lBlock_mem_rectangle hq)
  ext j
  fin_cases j
  · rfl
  · exact h.1
  · exact h.2

theorem continuous_plLBend : Continuous plLBend := by
  unfold plLBend
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro j
  fin_cases j <;> dsimp [plBendY,plBendZ,plWarp] <;> fun_prop

theorem continuous_plLUnbend : Continuous plLUnbend := by
  unfold plLUnbend
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro j
  fin_cases j <;> dsimp [unbendA,plUnbendS,plUnwarp] <;> fun_prop

theorem continuous_plLUnbend_restrict : Continuous (fun q : lBlock => plLUnbend q) :=
  continuous_plLUnbend.comp continuous_subtype_val

/-- An actual bijection of the two literal source block subtypes. -/
def plLBlockEquiv : iBlock≃lBlock where
  toFun q := ⟨plLBend q,plLBend_mem_lBlock q.property⟩
  invFun q := ⟨plLUnbend q,plLUnbend_mem_iBlock q.property⟩
  left_inv q := Subtype.ext (plLUnbend_plLBend q.property)
  right_inv q := Subtype.ext (plLBend_plLUnbend q.property)

/-- The genuine explicit homeomorphism, with no supplied extension hypothesis. -/
def plLBlockHomeomorph : iBlock≃ₜlBlock where
  toEquiv := plLBlockEquiv
  continuous_toFun := by
    change Continuous (fun q : iBlock => (⟨plLBend q,plLBend_mem_lBlock q.property⟩ : lBlock))
    exact (continuous_plLBend.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    change Continuous (fun q : lBlock => (⟨plLUnbend q,plLUnbend_mem_iBlock q.property⟩ : iBlock))
    exact continuous_plLUnbend_restrict.subtype_mk _

@[simp] theorem plLBlockHomeomorph_apply_coe (q : iBlock) :
    (plLBlockHomeomorph q : ThreeSpace)=plLBend q := rfl

@[simp] theorem plLBlockHomeomorph_symm_apply_coe (q : lBlock) :
    (plLBlockHomeomorph.symm q : ThreeSpace)=plLUnbend q := rfl

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.plLBend_mem_lBlock
#print axioms RicciVerification.Grushin.Wu.plLUnbend_mem_iBlock
#print axioms RicciVerification.Grushin.Wu.plLUnbend_plLBend
#print axioms RicciVerification.Grushin.Wu.plLBend_plLUnbend
#print axioms RicciVerification.Grushin.Wu.continuous_plLBend
#print axioms RicciVerification.Grushin.Wu.continuous_plLUnbend
#print axioms RicciVerification.Grushin.Wu.continuous_plLUnbend_restrict
#print axioms RicciVerification.Grushin.Wu.plLBlockEquiv
#print axioms RicciVerification.Grushin.Wu.plLBlockHomeomorph
#print axioms RicciVerification.Grushin.Wu.plLBlockHomeomorph_apply_coe
#print axioms RicciVerification.Grushin.Wu.plLBlockHomeomorph_symm_apply_coe
