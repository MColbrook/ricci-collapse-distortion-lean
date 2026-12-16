module

public import RicciVerification.GrushinLTransferLowerScalar
public import RicciVerification.GrushinLTransferBlendWeight

/-! Blend the actual lower scalar with the canonical parent bend near the
lateral boundary. Both endpoint values agree before blending; positive
vertical secants survive with exact lower1/85 and upper7. On the ENTIRE
first24 original enlarged collars the actual map is identity. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def lTransferBlendedLowerHeight (x y z : ℝ) : ℝ :=
    (1-lTransferBlendWeight x y)*((2/7)*z*(7/2-y))+lTransferBlendWeight x y*lTransferLowerHeight y z

 theorem lTransferBlendedLowerHeight_zero (x : ℝ) {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) :
    lTransferBlendedLowerHeight x y 0=0 := by
  rw [lTransferBlendedLowerHeight,lTransferLowerHeight_zero hy]
  ring

 theorem lTransferBlendedLowerHeight_top (x : ℝ) {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) :
    lTransferBlendedLowerHeight x y (7/2)=7/2-y := by
  rw [lTransferBlendedLowerHeight,lTransferLowerHeight_top hy]
  ring

 theorem lTransferBlendedLowerHeight_secant (x : ℝ) {y z w : ℝ}
    (hy : y∈Icc (-3 : ℝ) 3) (hzw : z≤w) :
    (w-z)/85≤lTransferBlendedLowerHeight x y w-lTransferBlendedLowerHeight x y z ∧
      lTransferBlendedLowerHeight x y w-lTransferBlendedLowerHeight x y z≤7*(w-z) := by
  let a := lTransferBlendWeight x y
  let b : ℝ := (2/7)*(7/2-y)
  have ha := lTransferBlendWeight_bounds x y
  have hb : (1/85 : ℝ)≤b ∧ b≤7 := by
    dsimp only [b]
    constructor <;> linarith only [hy.1,hy.2]
  have hf := lTransferLowerHeight_secant hy hzw
  have hb0 := mul_le_mul_of_nonneg_right hb.1 (sub_nonneg.mpr hzw)
  have hb1 := mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.mpr hzw)
  have he : lTransferBlendedLowerHeight x y w-lTransferBlendedLowerHeight x y z=
      (1-a)*(b*(w-z))+a*(lTransferLowerHeight y w-lTransferLowerHeight y z) := by
    unfold lTransferBlendedLowerHeight
    dsimp only [a,b]
    ring
  rw [he]
  constructor
  · calc
      (w-z)/85=(1-a)*((w-z)/85)+a*((w-z)/85) := by ring
      _ ≤ (1-a)*(b*(w-z))+a*(lTransferLowerHeight y w-lTransferLowerHeight y z) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ha.2)
          linarith only [hb0]
        · exact mul_le_mul_of_nonneg_left hf.1 ha.1
  · calc
      _ ≤ (1-a)*(7*(w-z))+a*(7*(w-z)) := add_le_add
        (mul_le_mul_of_nonneg_left hb1 (sub_nonneg.mpr ha.2))
        (mul_le_mul_of_nonneg_left hf.2 ha.1)
      _ = 7*(w-z) := by ring

 theorem lTransferBlendedLowerHeight_strictMono (x : ℝ) {y : ℝ} (hy : y∈Icc (-3 : ℝ) 3) :
    StrictMono (lTransferBlendedLowerHeight x y) := by
  intro z w hzw
  have h := (lTransferBlendedLowerHeight_secant x hy hzw.le).1
  linarith only [h,hzw]

 theorem lTransferBlendedLowerHeight_mem (x : ℝ) {y z : ℝ}
    (hy : y∈Icc (-3 : ℝ) 3) (hz : z∈Icc (0 : ℝ) (7/2)) :
    lTransferBlendedLowerHeight x y z∈Icc (0 : ℝ) (7/2-y) := by
  have hl := (lTransferBlendedLowerHeight_strictMono x hy).monotone hz.1
  have hu := (lTransferBlendedLowerHeight_strictMono x hy).monotone hz.2
  rw [lTransferBlendedLowerHeight_zero x hy] at hl
  rw [lTransferBlendedLowerHeight_top x hy] at hu
  exact ⟨hl,hu⟩

 theorem lTransferBlendedLowerHeight_on_lateral {q : UnitSpace} (hq : |q 0|=3 ∨ |q 1|=3) :
    lTransferBlendedLowerHeight (q 0) (q 1) (q 2)=(2/7)*(q 2)*(7/2-q 1) := by
  simp only [lTransferBlendedLowerHeight,lTransferBlendWeight_on_lateral hq,
    sub_zero,one_mul,zero_mul,add_zero]

 theorem lTransferBlendedLowerHeight_on_collar (j : Fin 49) {q : UnitSpace} (hq : q∈iCollarChild j) :
    lTransferBlendedLowerHeight (q 0) (q 1) (q 2)=lTransferLowerHeight (q 1) (q 2) := by
  simp only [lTransferBlendedLowerHeight,lTransferBlendWeight_on_collar j hq,
    sub_self,zero_mul,zero_add,one_mul]

 theorem lTransferBlendedLowerHeight_initial_collar (j : Fin 49) (hj : j.val<24)
    {q : UnitSpace} (hq : q∈iCollarChild j) :
    lTransferBlendedLowerHeight (q 0) (q 1) (q 2)=q 2 := by
  rw [lTransferBlendedLowerHeight_on_collar j hq]
  have h := iInitialCollar_wedge j hj hq
  exact lTransferLowerHeight_initial_wedge _ _ h.1 h.2

 theorem continuous_lTransferBlendedLowerHeight :
    Continuous (fun p : (ℝ×ℝ)×ℝ => lTransferBlendedLowerHeight p.1.1 p.1.2 p.2) := by
  have ha : Continuous (fun p : (ℝ×ℝ)×ℝ => lTransferBlendWeight p.1.1 p.1.2) :=
    continuous_lTransferBlendWeight.comp continuous_fst
  have hf : Continuous (fun p : (ℝ×ℝ)×ℝ => lTransferLowerHeight p.1.2 p.2) :=
    continuous_lTransferLowerHeight.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  unfold lTransferBlendedLowerHeight
  fun_prop

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lTransferBlendedLowerHeight
#print axioms RicciVerification.Grushin.Wu.lTransferBlendedLowerHeight_zero
#print axioms RicciVerification.Grushin.Wu.lTransferBlendedLowerHeight_top
#print axioms RicciVerification.Grushin.Wu.lTransferBlendedLowerHeight_secant
#print axioms RicciVerification.Grushin.Wu.lTransferBlendedLowerHeight_strictMono
#print axioms RicciVerification.Grushin.Wu.lTransferBlendedLowerHeight_mem
#print axioms RicciVerification.Grushin.Wu.lTransferBlendedLowerHeight_on_lateral
#print axioms RicciVerification.Grushin.Wu.lTransferBlendedLowerHeight_on_collar
#print axioms RicciVerification.Grushin.Wu.lTransferBlendedLowerHeight_initial_collar
#print axioms RicciVerification.Grushin.Wu.continuous_lTransferBlendedLowerHeight
