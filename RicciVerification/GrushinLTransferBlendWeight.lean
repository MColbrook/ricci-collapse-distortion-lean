module

public import RicciVerification.GrushinLTransferCertificates

/-! An ACTUAL global cutoff for the marked I-to-L transfer. It is one on
every original enlarged child collar, zero on the parent lateral boundary,
and has an explicit joint absolute-value Lipschitz bound3. These facts do
not yet construct the complete marked transfer homeomorphism. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def lTransferBlendWeight (x y : ℝ) : ℝ :=
    max 0 (min 1 (3*min (3-|x|) (3-|y|)))

 theorem lTransferBlendWeight_bounds (x y : ℝ) : 0≤lTransferBlendWeight x y ∧ lTransferBlendWeight x y≤1 := by
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

 theorem lTransferBlendWeight_one {x y : ℝ} (hx : |x|≤8/3) (hy : |y|≤8/3) :
    lTransferBlendWeight x y=1 := by
  have hm : (1/3 : ℝ)≤min (3-|x|) (3-|y|) := le_min (by linarith only [hx]) (by linarith only [hy])
  unfold lTransferBlendWeight
  rw [min_eq_left (by linarith only [hm]),max_eq_right (by norm_num : (0 : ℝ)≤1)]

 theorem lTransferBlendWeight_zero {x y : ℝ} (h : 3≤|x| ∨ 3≤|y|) : lTransferBlendWeight x y=0 := by
  have hm : min (3-|x|) (3-|y|)≤0 := by
    rcases h with hx | hy
    · exact (min_le_left _ _).trans (by linarith only [hx])
    · exact (min_le_right _ _).trans (by linarith only [hy])
  unfold lTransferBlendWeight
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith only [hm])

 theorem lTransferBlendWeight_on_collar (j : Fin 49) {q : UnitSpace} (hq : q∈iCollarChild j) :
    lTransferBlendWeight (q 0) (q 1)=1 := by
  have h := iCollarChild_cross_cutoff j hq
  exact lTransferBlendWeight_one h.1 h.2

 theorem lTransferBlendWeight_on_lateral {q : UnitSpace} (hq : |q 0|=3 ∨ |q 1|=3) :
    lTransferBlendWeight (q 0) (q 1)=0 := by
  apply lTransferBlendWeight_zero
  rcases hq with h | h
  · left
    exact h.ge
  · right
    exact h.ge

 theorem continuous_lTransferBlendWeight : Continuous (fun p : ℝ×ℝ => lTransferBlendWeight p.1 p.2) := by
  unfold lTransferBlendWeight
  fun_prop

 theorem lTransferBlendWeight_difference (x y u v : ℝ) :
    |lTransferBlendWeight x y-lTransferBlendWeight u v|≤3*(|x-u|+|y-v|) := by
  let a := min (3-|x|) (3-|y|)
  let b := min (3-|u|) (3-|v|)
  have hx : |(3-|x|)-(3-|u|)|≤|x-u| := by
    rw [show (3-|x|)-(3-|u|)=-(|x|-|u|) by ring,abs_neg]
    exact abs_abs_sub_abs_le_abs_sub x u
  have hy : |(3-|y|)-(3-|v|)|≤|y-v| := by
    rw [show (3-|y|)-(3-|v|)=-(|y|-|v|) by ring,abs_neg]
    exact abs_abs_sub_abs_le_abs_sub y v
  have hab : |a-b|≤|x-u|+|y-v| := by
    have h := abs_min_sub_min_le_max (3-|x|) (3-|y|) (3-|u|) (3-|v|)
    exact h.trans (max_le (hx.trans (le_add_of_nonneg_right (abs_nonneg _)))
      (hy.trans (le_add_of_nonneg_left (abs_nonneg _))))
  have hi := abs_min_sub_min_le_max (1 : ℝ) (3*a) 1 (3*b)
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),←mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<3)] at hi
  have ho := abs_max_sub_max_le_max (0 : ℝ) (min 1 (3*a)) 0 (min 1 (3*b))
  have hright : max 0 |min 1 (3*a)-min 1 (3*b)|=|min 1 (3*a)-min 1 (3*b)| := max_eq_right (abs_nonneg _)
  rw [sub_self,abs_zero,hright] at ho
  exact ho.trans (hi.trans (mul_le_mul_of_nonneg_left hab (by norm_num)))

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lTransferBlendWeight
#print axioms RicciVerification.Grushin.Wu.lTransferBlendWeight_bounds
#print axioms RicciVerification.Grushin.Wu.lTransferBlendWeight_one
#print axioms RicciVerification.Grushin.Wu.lTransferBlendWeight_zero
#print axioms RicciVerification.Grushin.Wu.lTransferBlendWeight_on_collar
#print axioms RicciVerification.Grushin.Wu.lTransferBlendWeight_on_lateral
#print axioms RicciVerification.Grushin.Wu.continuous_lTransferBlendWeight
#print axioms RicciVerification.Grushin.Wu.lTransferBlendWeight_difference
