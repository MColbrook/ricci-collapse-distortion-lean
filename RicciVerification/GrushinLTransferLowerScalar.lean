module

public import RicciVerification.GrushinLTransferScalar

/-! An ACTUAL scalar transfer on the lower half. It fixes the entire
initial-collar wedge, sends height0 to0 and height7/2 to7/2-y, and has
uniformly positive secants1/85..7 on every vertical line with y in[-3,3].
A whole-block marked transfer and quantitative joint bounds remain separate. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def lTransferLowerHeight (y z : ℝ) : ℝ :=
    z+(lTransferSlope y-1)*max 0 (z-lTransferThreshold y)

 theorem lTransferLowerHeight_below (y z : ℝ) (hz : z≤lTransferThreshold y) :
    lTransferLowerHeight y z=z := by
  unfold lTransferLowerHeight
  rw [max_eq_left (sub_nonpos.mpr hz),mul_zero,add_zero]

 theorem lTransferLowerHeight_above (y z : ℝ) (hz : lTransferThreshold y≤z) :
    lTransferLowerHeight y z=lTransferThreshold y+lTransferSlope y*(z-lTransferThreshold y) := by
  unfold lTransferLowerHeight
  rw [max_eq_right (sub_nonneg.mpr hz)]
  ring

 theorem lTransferLowerHeight_zero {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) :
    lTransferLowerHeight y 0=0 :=
    lTransferLowerHeight_below y 0 ((by norm_num : (0 : ℝ)≤13/28).trans (lTransferThreshold_bounds hy).1)

 theorem lTransferLowerHeight_top {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) :
    lTransferLowerHeight y (7/2)=7/2-y := by
  have ht := lTransferThreshold_bounds hy
  have hd : 7/2-lTransferThreshold y≠0 := by linarith only [ht.2]
  rw [lTransferLowerHeight_above y (7/2) (by linarith only [ht.2]),lTransferSlope,div_mul_cancel₀ _ hd]
  ring

 theorem lTransferLowerHeight_secant {y z w : ℝ} (hy : y∈Icc (-3 : ℝ) 3) (hzw : z≤w) :
    (w-z)/85≤lTransferLowerHeight y w-lTransferLowerHeight y z ∧
      lTransferLowerHeight y w-lTransferLowerHeight y z≤7*(w-z) := by
  have ha := lTransferSlope_bounds hy
  by_cases hw : w≤lTransferThreshold y
  · rw [lTransferLowerHeight_below y w hw,lTransferLowerHeight_below y z (hzw.trans hw)]
    constructor <;> linarith only [hzw]
  · have hw' : lTransferThreshold y≤w := (lt_of_not_ge hw).le
    by_cases hz : z≤lTransferThreshold y
    · rw [lTransferLowerHeight_above y w hw',lTransferLowerHeight_below y z hz]
      have hlo := mul_le_mul_of_nonneg_right ha.1 (sub_nonneg.mpr hw')
      have hhi := mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr hw')
      constructor <;> linarith only [hlo,hhi,hz]
    · have hz' : lTransferThreshold y≤z := (lt_of_not_ge hz).le
      rw [lTransferLowerHeight_above y w hw',lTransferLowerHeight_above y z hz']
      have hlo := mul_le_mul_of_nonneg_right ha.1 (sub_nonneg.mpr hzw)
      have hhi := mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr hzw)
      constructor <;> nlinarith only [hlo,hhi]

 theorem lTransferLowerHeight_strictMono {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) :
    StrictMono (lTransferLowerHeight y) := by
  intro z w hzw
  have h := (lTransferLowerHeight_secant hy hzw.le).1
  linarith only [h,hzw]

 theorem lTransferLowerHeight_mem {y z : ℝ} (hy : y∈Icc (-3 : ℝ) 3) (hz : z∈Icc (0 : ℝ) (7/2)) :
    lTransferLowerHeight y z∈Icc (0 : ℝ) (7/2-y) := by
  have hl := (lTransferLowerHeight_strictMono hy).monotone hz.1
  have hu := (lTransferLowerHeight_strictMono hy).monotone hz.2
  rw [lTransferLowerHeight_zero hy] at hl
  rw [lTransferLowerHeight_top hy] at hu
  exact ⟨hl,hu⟩

 theorem lTransferLowerHeight_initial_wedge (y z : ℝ) (hz : z≤3) (hyz : y+z≤7/2-1/28) :
    lTransferLowerHeight y z=z := by
  apply lTransferLowerHeight_below
  exact le_min hz (by linarith only [hyz])

 theorem lTransferLowerHeight_central {y z : ℝ} (hy : y≤13/28) (hz : 3≤z) :
    lTransferLowerHeight y z=3+(1-2*y)*(z-3) := by
  have ht := lTransferThreshold_eq_three hy
  rw [lTransferLowerHeight_above y z (by rw [ht];exact hz),lTransferSlope,ht]
  ring

 theorem continuous_lTransferLowerHeight : Continuous (fun p : ℝ×ℝ => lTransferLowerHeight p.1 p.2) := by
  unfold lTransferLowerHeight
  have ha : Continuous (fun p : ℝ×ℝ => lTransferSlope p.1) := continuous_lTransferSlope.comp continuous_fst
  have hh : Continuous (fun p : ℝ×ℝ => lTransferThreshold p.1) := continuous_lTransferThreshold.comp continuous_fst
  fun_prop

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lTransferLowerHeight
#print axioms RicciVerification.Grushin.Wu.lTransferLowerHeight_below
#print axioms RicciVerification.Grushin.Wu.lTransferLowerHeight_above
#print axioms RicciVerification.Grushin.Wu.lTransferLowerHeight_zero
#print axioms RicciVerification.Grushin.Wu.lTransferLowerHeight_top
#print axioms RicciVerification.Grushin.Wu.lTransferLowerHeight_secant
#print axioms RicciVerification.Grushin.Wu.lTransferLowerHeight_strictMono
#print axioms RicciVerification.Grushin.Wu.lTransferLowerHeight_mem
#print axioms RicciVerification.Grushin.Wu.lTransferLowerHeight_initial_wedge
#print axioms RicciVerification.Grushin.Wu.lTransferLowerHeight_central
#print axioms RicciVerification.Grushin.Wu.continuous_lTransferLowerHeight
