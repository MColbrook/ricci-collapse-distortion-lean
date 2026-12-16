module

public import RicciVerification.GrushinLTransferBlendedLower

/-! Reparametrize the canonical lower source height before applying the
ACTUAL parent L bend. This keeps both source endpoints0 and7/2 and has
positive secants1/200..49. Its later composition with the genuine parent
bend will supply parent bijectivity without a presumed ambient extension. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def lTransferLowerReparam (x y z : ℝ) : ℝ :=
    (7/2)*lTransferBlendedLowerHeight x y z/(7/2-y)

 theorem lTransferLowerReparam_zero (x : ℝ) {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) :
    lTransferLowerReparam x y 0=0 := by
  rw [lTransferLowerReparam,lTransferBlendedLowerHeight_zero x hy,mul_zero,zero_div]

 theorem lTransferLowerReparam_top (x : ℝ) {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) :
    lTransferLowerReparam x y (7/2)=7/2 := by
  have hd : 7/2-y≠0 := by linarith only [hy.2]
  rw [lTransferLowerReparam,lTransferBlendedLowerHeight_top x hy,mul_div_cancel_right₀ _ hd]

 theorem lTransferLowerReparam_secant (x : ℝ) {y z w : ℝ}
    (hy : y∈Icc (-3 : ℝ) 3) (hzw : z≤w) :
    (w-z)/200≤lTransferLowerReparam x y w-lTransferLowerReparam x y z ∧
      lTransferLowerReparam x y w-lTransferLowerReparam x y z≤49*(w-z) := by
  have hd0 : (1/2 : ℝ)≤7/2-y := by linarith only [hy.2]
  have hd1 : 7/2-y≤(13/2 : ℝ) := by linarith only [hy.1]
  have hdp : 0<7/2-y := by linarith only [hd0]
  have hf := lTransferBlendedLowerHeight_secant x hy hzw
  have he : lTransferLowerReparam x y w-lTransferLowerReparam x y z=
      (7/2)*(lTransferBlendedLowerHeight x y w-lTransferBlendedLowerHeight x y z)/(7/2-y) := by
    unfold lTransferLowerReparam
    ring
  rw [he]
  constructor
  · apply (le_div_iff₀ hdp).2
    have hm := mul_le_mul_of_nonneg_right hd1 (sub_nonneg.mpr hzw)
    nlinarith only [hf.1,hm,hzw]
  · apply (div_le_iff₀ hdp).2
    have hm := mul_le_mul_of_nonneg_right hd0 (sub_nonneg.mpr hzw)
    nlinarith only [hf.2,hm]

 theorem lTransferLowerReparam_strictMono (x : ℝ) {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) :
    StrictMono (lTransferLowerReparam x y) := by
  intro z w hzw
  have h := (lTransferLowerReparam_secant x hy hzw.le).1
  linarith only [h,hzw]

 theorem lTransferLowerReparam_mem (x : ℝ) {y z : ℝ}
    (hy : y∈Icc (-3 : ℝ) 3) (hz : z∈Icc (0 : ℝ) (7/2)) :
    lTransferLowerReparam x y z∈Icc (0 : ℝ) (7/2) := by
  have hl := (lTransferLowerReparam_strictMono x hy).monotone hz.1
  have hu := (lTransferLowerReparam_strictMono x hy).monotone hz.2
  rw [lTransferLowerReparam_zero x hy] at hl
  rw [lTransferLowerReparam_top x hy] at hu
  exact ⟨hl,hu⟩

 theorem lTransferLowerReparam_on_lateral {q : UnitSpace} (hq : q∈iBlock) (hl : |q 0|=3 ∨ |q 1|=3) :
    lTransferLowerReparam (q 0) (q 1) (q 2)=q 2 := by
  have hd : 7/2-q 1≠0 := by linarith only [hq.2.1.2]
  rw [lTransferLowerReparam,lTransferBlendedLowerHeight_on_lateral hl]
  rw [show (7/2 : ℝ)*((2/7)*(q 2)*(7/2-q 1))=(q 2)*(7/2-q 1) by ring,
    mul_div_cancel_right₀ _ hd]

 theorem lTransferLowerReparam_initial_collar (j : Fin 49) (hj : j.val<24)
    {q : UnitSpace} (hq : q∈iCollarChild j) :
    lTransferLowerReparam (q 0) (q 1) (q 2)=(7/2)*(q 2)/(7/2-q 1) := by
  rw [lTransferLowerReparam,lTransferBlendedLowerHeight_initial_collar j hj hq]

 theorem continuousOn_lTransferLowerReparam :
    ContinuousOn (fun q : UnitSpace => lTransferLowerReparam (q 0) (q 1) (q 2)) iBlock := by
  have hg : Continuous (fun q : UnitSpace => ((q 0,q 1),q 2)) := by fun_prop
  have hf : Continuous (fun q : UnitSpace => lTransferBlendedLowerHeight (q 0) (q 1) (q 2)) :=
    continuous_lTransferBlendedLowerHeight.comp hg
  have hn : Continuous (fun q : UnitSpace => (7/2 : ℝ)*lTransferBlendedLowerHeight (q 0) (q 1) (q 2)) :=
    continuous_const.mul hf
  have hd : Continuous (fun q : UnitSpace => (7/2 : ℝ)-q 1) := by fun_prop
  unfold lTransferLowerReparam
  apply hn.continuousOn.div hd.continuousOn
  intro q hq
  linarith only [hq.2.1.2]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lTransferLowerReparam
#print axioms RicciVerification.Grushin.Wu.lTransferLowerReparam_zero
#print axioms RicciVerification.Grushin.Wu.lTransferLowerReparam_top
#print axioms RicciVerification.Grushin.Wu.lTransferLowerReparam_secant
#print axioms RicciVerification.Grushin.Wu.lTransferLowerReparam_strictMono
#print axioms RicciVerification.Grushin.Wu.lTransferLowerReparam_mem
#print axioms RicciVerification.Grushin.Wu.lTransferLowerReparam_on_lateral
#print axioms RicciVerification.Grushin.Wu.lTransferLowerReparam_initial_collar
#print axioms RicciVerification.Grushin.Wu.continuousOn_lTransferLowerReparam
