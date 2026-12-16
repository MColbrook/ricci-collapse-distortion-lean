module

public import RicciVerification.GrushinLTransferReparamPointBounds
public import Mathlib.Topology.Order.IntermediateValue

/-! A genuine parent-block source reparametrization homeomorphism. The
actual inverse is paid by strict vertical monotonicity and the intermediate
value theorem on the whole closed height interval. Both metric directions
use proved true Euclidean bounds, including the actual inverse. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] lTransferReparamPoint lTransferReparamHeight

 theorem lTransferReparamPoint_subtype_injective : Function.Injective
    (fun q : iBlock => (⟨lTransferReparamPoint q,lTransferReparamPoint_mem q.property⟩ : iBlock)) := by
  intro x y h
  have he := congrArg (fun q : iBlock => (q : UnitSpace)) h
  change lTransferReparamPoint (x : UnitSpace)=lTransferReparamPoint (y : UnitSpace) at he
  have hl := lTransferReparamPoint_lower x.property y.property
  rw [he,dist_self,mul_zero] at hl
  apply Subtype.ext
  exact dist_eq_zero.mp (le_antisymm hl dist_nonneg)

 theorem lTransferReparamPoint_subtype_surjective : Function.Surjective
    (fun q : iBlock => (⟨lTransferReparamPoint q,lTransferReparamPoint_mem q.property⟩ : iBlock)) := by
  intro q
  haveI : Fact ((0 : ℝ)≤7) := ⟨by norm_num⟩
  let z0 : Icc (0 : ℝ) 7 := ⟨0,by norm_num⟩
  let z7 : Icc (0 : ℝ) 7 := ⟨7,by norm_num⟩
  let g : Icc (0 : ℝ) 7 → iBlock := fun t =>
    ⟨stripPoint ((q : UnitSpace) 0) ((q : UnitSpace) 1) (t : ℝ),q.property.1,q.property.2.1,t.property⟩
  have hgr : Continuous (fun t : Icc (0 : ℝ) 7 => stripPoint ((q : UnitSpace) 0) ((q : UnitSpace) 1) (t : ℝ)) := by
    unfold stripPoint
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro j
    fin_cases j <;> dsimp <;> fun_prop
  have hg : Continuous g := hgr.subtype_mk _
  let f : Icc (0 : ℝ) 7 → ℝ := fun t => lTransferReparamHeight ((q : UnitSpace) 0) ((q : UnitSpace) 1) (t : ℝ)
  have hf : Continuous f := by
    have h := continuous_lTransferReparamHeight.comp hg
    exact h
  have hf0 : f z0=0 := lTransferReparamHeight_zero ((q : UnitSpace) 0) q.property.2.1
  have hf7 : f z7=7 := lTransferReparamHeight_top ((q : UnitSpace) 0) q.property.2.1
  have hq : (q : UnitSpace) 2∈Icc (f z0) (f z7) := by rw [hf0,hf7];exact q.property.2.2
  obtain ⟨t,_ht,he⟩ := intermediate_value_Icc
    (show z0≤z7 by change (0 : ℝ)≤7;norm_num) hf.continuousOn hq
  refine ⟨g t,?_⟩
  apply Subtype.ext
  change lTransferReparamPoint (stripPoint ((q : UnitSpace) 0) ((q : UnitSpace) 1) (t : ℝ))=(q : UnitSpace)
  unfold lTransferReparamPoint
  ext j
  fin_cases j
  · rfl
  · rfl
  · exact he

 def lTransferReparamEquiv : iBlock≃iBlock :=
    Equiv.ofBijective
      (fun q => (⟨lTransferReparamPoint q,lTransferReparamPoint_mem q.property⟩ : iBlock))
      ⟨lTransferReparamPoint_subtype_injective,lTransferReparamPoint_subtype_surjective⟩

 theorem lTransferReparamEquiv_apply (q : iBlock) :
    (lTransferReparamEquiv q : UnitSpace)=lTransferReparamPoint (q : UnitSpace) := rfl

 theorem lTransferReparamEquiv_lipschitz : LipschitzWith 25000 lTransferReparamEquiv := by
  apply LipschitzWith.of_dist_le_mul
  intro q w
  change dist (lTransferReparamEquiv q : UnitSpace) (lTransferReparamEquiv w : UnitSpace)≤(25000 : ℝ)*dist (q : UnitSpace) (w : UnitSpace)
  rw [lTransferReparamEquiv_apply,lTransferReparamEquiv_apply]
  exact lTransferReparamPoint_upper q.property w.property

 theorem lTransferReparamEquiv_inverse_lipschitz : LipschitzWith 4000000 lTransferReparamEquiv.symm := by
  apply LipschitzWith.of_dist_le_mul
  intro q w
  have h := lTransferReparamPoint_lower (lTransferReparamEquiv.symm q).property (lTransferReparamEquiv.symm w).property
  rw [←lTransferReparamEquiv_apply,←lTransferReparamEquiv_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
  exact h

 def lTransferReparamHomeomorph : iBlock≃ₜiBlock where
  toEquiv := lTransferReparamEquiv
  continuous_toFun := lTransferReparamEquiv_lipschitz.continuous
  continuous_invFun := lTransferReparamEquiv_inverse_lipschitz.continuous

 theorem lTransferReparamHomeomorph_apply (q : iBlock) :
    (lTransferReparamHomeomorph q : UnitSpace)=lTransferReparamPoint (q : UnitSpace) := lTransferReparamEquiv_apply q

 theorem lTransferReparamHomeomorph_lipschitz : LipschitzWith 25000 lTransferReparamHomeomorph := lTransferReparamEquiv_lipschitz

 theorem lTransferReparamHomeomorph_inverse_lipschitz : LipschitzWith 4000000 lTransferReparamHomeomorph.symm := lTransferReparamEquiv_inverse_lipschitz

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lTransferReparamPoint_subtype_injective
#print axioms RicciVerification.Grushin.Wu.lTransferReparamPoint_subtype_surjective
#print axioms RicciVerification.Grushin.Wu.lTransferReparamEquiv
#print axioms RicciVerification.Grushin.Wu.lTransferReparamEquiv_apply
#print axioms RicciVerification.Grushin.Wu.lTransferReparamEquiv_lipschitz
#print axioms RicciVerification.Grushin.Wu.lTransferReparamEquiv_inverse_lipschitz
#print axioms RicciVerification.Grushin.Wu.lTransferReparamHomeomorph
#print axioms RicciVerification.Grushin.Wu.lTransferReparamHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.lTransferReparamHomeomorph_lipschitz
#print axioms RicciVerification.Grushin.Wu.lTransferReparamHomeomorph_inverse_lipschitz
