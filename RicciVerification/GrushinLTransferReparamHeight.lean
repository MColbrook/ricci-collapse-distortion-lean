module

public import RicciVerification.GrushinLTransferLowerReparam

/-! A genuine whole-height reparametrization, using a sum of two continuous
clipped lower profiles. It fixes0 and7, reflects exactly about7/2 and has
strict vertical secants1/200..49. Parent bijectivity and the marked I/L
strip identity remain separate, rather than supplied as hypotheses. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def lTransferReparamHeight (x y z : ℝ) : ℝ :=
    lTransferLowerReparam x y (min z (7/2))+7/2-lTransferLowerReparam x y (min (7-z) (7/2))

 theorem lTransferReparamHeight_below (x : ℝ) {y z : ℝ} (hy : y∈Icc (-3 : ℝ) 3) (hz : z≤7/2) :
    lTransferReparamHeight x y z=lTransferLowerReparam x y z := by
  unfold lTransferReparamHeight
  rw [min_eq_left hz,min_eq_right (by linarith only [hz]),lTransferLowerReparam_top x hy]
  ring

 theorem lTransferReparamHeight_above (x : ℝ) {y z : ℝ} (hy : y∈Icc (-3 : ℝ) 3) (hz : 7/2≤z) :
    lTransferReparamHeight x y z=7-lTransferLowerReparam x y (7-z) := by
  unfold lTransferReparamHeight
  rw [min_eq_right hz,min_eq_left (by linarith only [hz]),lTransferLowerReparam_top x hy]
  ring

 theorem lTransferReparamHeight_zero (x : ℝ) {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) :
    lTransferReparamHeight x y 0=0 := by
  rw [lTransferReparamHeight_below x hy (by norm_num),lTransferLowerReparam_zero x hy]

 theorem lTransferReparamHeight_top (x : ℝ) {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) :
    lTransferReparamHeight x y 7=7 := by
  rw [lTransferReparamHeight_above x hy (by norm_num)]
  norm_num only [sub_self,lTransferLowerReparam_zero x hy,sub_zero]

 theorem lTransferReparamHeight_reflection (x y z : ℝ) :
    lTransferReparamHeight x y (7-z)=7-lTransferReparamHeight x y z := by
  unfold lTransferReparamHeight
  rw [show (7 : ℝ)-(7-z)=z by ring]
  ring

 theorem lTransferReparamHeight_secant (x : ℝ) {y z w : ℝ}
    (hy : y∈Icc (-3 : ℝ) 3) (hzw : z≤w) :
    (w-z)/200≤lTransferReparamHeight x y w-lTransferReparamHeight x y z ∧
      lTransferReparamHeight x y w-lTransferReparamHeight x y z≤49*(w-z) := by
  by_cases hw : w≤7/2
  · rw [lTransferReparamHeight_below x hy hw,lTransferReparamHeight_below x hy (hzw.trans hw)]
    exact lTransferLowerReparam_secant x hy hzw
  · have hw' : (7/2 : ℝ)≤w := (lt_of_not_ge hw).le
    by_cases hz : (7/2 : ℝ)≤z
    · rw [lTransferReparamHeight_above x hy hw',lTransferReparamHeight_above x hy hz]
      have h := lTransferLowerReparam_secant x hy (by linarith only [hzw] : (7 : ℝ)-w≤7-z)
      constructor <;> linarith only [h.1,h.2]
    · have hz' : z≤(7/2 : ℝ) := (lt_of_not_ge hz).le
      rw [lTransferReparamHeight_above x hy hw',lTransferReparamHeight_below x hy hz']
      have hl := lTransferLowerReparam_secant x hy hz'
      have hu := lTransferLowerReparam_secant x hy (by linarith only [hw'] : (7 : ℝ)-w≤7/2)
      rw [lTransferLowerReparam_top x hy] at hl hu
      constructor <;> linarith only [hl.1,hl.2,hu.1,hu.2]

 theorem lTransferReparamHeight_strictMono (x : ℝ) {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) :
    StrictMono (lTransferReparamHeight x y) := by
  intro z w hzw
  have h := (lTransferReparamHeight_secant x hy hzw.le).1
  linarith only [h,hzw]

 theorem lTransferReparamHeight_mem (x : ℝ) {y z : ℝ}
    (hy : y∈Icc (-3 : ℝ) 3) (hz : z∈Icc (0 : ℝ) 7) :
    lTransferReparamHeight x y z∈Icc (0 : ℝ) 7 := by
  have hl := (lTransferReparamHeight_strictMono x hy).monotone hz.1
  have hu := (lTransferReparamHeight_strictMono x hy).monotone hz.2
  rw [lTransferReparamHeight_zero x hy] at hl
  rw [lTransferReparamHeight_top x hy] at hu
  exact ⟨hl,hu⟩

 theorem continuous_lTransferReparamHeight :
    Continuous (fun q : iBlock => lTransferReparamHeight ((q : UnitSpace) 0) ((q : UnitSpace) 1) ((q : UnitSpace) 2)) := by
  have hg1 : Continuous (fun q : iBlock => (((q : UnitSpace) 0,(q : UnitSpace) 1),min ((q : UnitSpace) 2) (7/2 : ℝ))) := by fun_prop
  have hg2 : Continuous (fun q : iBlock => (((q : UnitSpace) 0,(q : UnitSpace) 1),min (7-(q : UnitSpace) 2) (7/2 : ℝ))) := by fun_prop
  have hf1 := continuous_lTransferBlendedLowerHeight.comp hg1
  have hf2 := continuous_lTransferBlendedLowerHeight.comp hg2
  have hd : Continuous (fun q : iBlock => (7/2 : ℝ)-(q : UnitSpace) 1) := by fun_prop
  have hn : ∀q : iBlock,(7/2 : ℝ)-(q : UnitSpace) 1≠0 := by
    intro q
    linarith only [q.property.2.1.2]
  have h1 : Continuous (fun q : iBlock => lTransferLowerReparam ((q : UnitSpace) 0) ((q : UnitSpace) 1) (min ((q : UnitSpace) 2) (7/2))) := by
    unfold lTransferLowerReparam
    exact (continuous_const.mul hf1).div hd hn
  have h2 : Continuous (fun q : iBlock => lTransferLowerReparam ((q : UnitSpace) 0) ((q : UnitSpace) 1) (min (7-(q : UnitSpace) 2) (7/2))) := by
    unfold lTransferLowerReparam
    exact (continuous_const.mul hf2).div hd hn
  exact (h1.add continuous_const).sub h2

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lTransferReparamHeight
#print axioms RicciVerification.Grushin.Wu.lTransferReparamHeight_below
#print axioms RicciVerification.Grushin.Wu.lTransferReparamHeight_above
#print axioms RicciVerification.Grushin.Wu.lTransferReparamHeight_zero
#print axioms RicciVerification.Grushin.Wu.lTransferReparamHeight_top
#print axioms RicciVerification.Grushin.Wu.lTransferReparamHeight_reflection
#print axioms RicciVerification.Grushin.Wu.lTransferReparamHeight_secant
#print axioms RicciVerification.Grushin.Wu.lTransferReparamHeight_strictMono
#print axioms RicciVerification.Grushin.Wu.lTransferReparamHeight_mem
#print axioms RicciVerification.Grushin.Wu.continuous_lTransferReparamHeight
