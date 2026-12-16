module

public import RicciVerification.GrushinGaugePushHomeomorph
public import RicciVerification.GrushinAnnulusBounds

/-! Uniform supported pushes in the literal square cross-section.
The normalized square gauge uses the true Euclidean plane metric.
All reciprocal constants retain the proved positive margin 1-a.
The canonical Tau Ceti isotopy is reused through GrushinGaugePushHomeomorph;
no tube or framed complementary-shell statement is asserted. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

def squarePushGauge (x : CrossSpace) : ℝ := crossGauge x/3

 theorem crossGauge_add_le (x y : CrossSpace) :
    crossGauge (x+y)≤crossGauge x+crossGauge y := by
  apply max_le
  · have h := abs_add_le (x 0) (y 0)
    have hx : |x 0|≤crossGauge x := le_max_left _ _
    have hy : |y 0|≤crossGauge y := le_max_left _ _
    change |x 0+y 0|≤_
    linarith
  · have h := abs_add_le (x 1) (y 1)
    have hx : |x 1|≤crossGauge x := le_max_right _ _
    have hy : |y 1|≤crossGauge y := le_max_right _ _
    change |x 1+y 1|≤_
    linarith

 theorem squarePushGauge_nonneg (x : CrossSpace) : 0≤squarePushGauge x :=
  div_nonneg (crossGauge_nonneg x) (by norm_num)

 theorem squarePushGauge_zero : squarePushGauge 0=0 := by
  norm_num [squarePushGauge,crossGauge]

 theorem squarePushGauge_add_le (x y : CrossSpace) :
    squarePushGauge (x+y)≤squarePushGauge x+squarePushGauge y := by
  unfold squarePushGauge
  linarith [crossGauge_add_le x y]

 theorem squarePushGauge_smul (r : ℝ) (hr : 0≤r) (x : CrossSpace) :
    squarePushGauge (r•x)=r*squarePushGauge x := by
  unfold squarePushGauge
  rw [crossGauge_smul,abs_of_nonneg hr]
  ring

 theorem squarePushGauge_lipschitz : LipschitzWith 1 squarePushGauge := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |crossGauge x/3-crossGauge y/3|≤(1 : ℝ)*dist x y
  rw [show crossGauge x/3-crossGauge y/3=(crossGauge x-crossGauge y)/3 by ring,
    abs_div,abs_of_pos (by norm_num : (0 : ℝ)<3)]
  have h := crossGauge_difference_le_dist x y
  nlinarith [dist_nonneg (x:=x) (y:=y)]

 theorem squarePushGauge_le {v : CrossSpace} {a : ℝ}
    (hv : crossGauge v≤3*a) : squarePushGauge v≤a := by
  unfold squarePushGauge
  linarith

/-- The actual plane homeomorphism fixing the square boundary and exterior. -/
def squarePushHomeomorph (v : CrossSpace) {a : ℝ} (ha : a<1)
    (hv : crossGauge v≤3*a) : CrossSpace≃ₜCrossSpace :=
  gaugePushHomeomorph squarePushGauge squarePushGauge_lipschitz
    squarePushGauge_nonneg squarePushGauge_add_le squarePushGauge_smul v
    ((squarePushGauge_le hv).trans_lt ha)

 theorem squarePushHomeomorph_apply (v : CrossSpace) {a : ℝ} (ha : a<1)
    (hv : crossGauge v≤3*a) (x : CrossSpace) :
    squarePushHomeomorph v ha hv x=push squarePushGauge v x :=
  gaugePushHomeomorph_apply _ _ _ _ _ _ _ _

 theorem squarePushHomeomorph_zero (v : CrossSpace) {a : ℝ} (ha : a<1)
    (hv : crossGauge v≤3*a) : squarePushHomeomorph v ha hv 0=v := by
  exact gaugePushHomeomorph_zero _ _ _ _ _ _ _ squarePushGauge_zero

 theorem squarePushHomeomorph_fixed (v : CrossSpace) {a : ℝ} (ha : a<1)
    (hv : crossGauge v≤3*a) {x : CrossSpace} (hx : 3≤crossGauge x) :
    squarePushHomeomorph v ha hv x=x := by
  apply gaugePushHomeomorph_fixed
  unfold squarePushGauge
  linarith

 theorem squarePush_dist_upper {v : CrossSpace} (hv : ‖v‖≤6) (x y : CrossSpace) :
    dist (push squarePushGauge v x) (push squarePushGauge v y)≤7*dist x y := by
  have h := push_dist_upper squarePushGauge_lipschitz v x y
  norm_num only [NNReal.coe_one,one_mul] at h
  nlinarith [dist_nonneg (x:=x) (y:=y)]

/-- A uniform inverse constant for all displacements within one strict square margin. -/
theorem squarePush_dist_lower {v : CrossSpace} {a : ℝ} (ha : a<1)
    (hv : crossGauge v≤3*a) (hn : ‖v‖≤6) (x y : CrossSpace) :
    dist x y≤(1+6/(1-a))*dist (push squarePushGauge v x) (push squarePushGauge v y) := by
  have hm := squarePushGauge_le hv
  have hpos : 0<1-a := by linarith
  have hdpos : 0<1-squarePushGauge v := by linarith
  have hd : 1-a≤1-squarePushGauge v := by linarith
  have hquot : ‖v‖/(1-squarePushGauge v)≤6/(1-a) := by
    apply (div_le_div_iff₀ hdpos hpos).2
    have h1 := mul_le_mul_of_nonneg_right hn hpos.le
    have h2 := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ)≤6)
    linarith
  have h := push_inverse_dist_bound squarePushGauge_lipschitz squarePushGauge_zero
    squarePushGauge_add_le squarePushGauge_smul v (hm.trans_lt ha) x y
  norm_num only [NNReal.coe_one,one_mul] at h
  have hcoef : 1+‖v‖/(1-squarePushGauge v)≤1+6/(1-a) := by linarith
  have hm' := mul_le_mul_of_nonneg_right hcoef
    (dist_nonneg (x:=push squarePushGauge v x) (y:=push squarePushGauge v y))
  exact h.trans hm'

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.crossGauge_add_le
#print axioms RicciVerification.Grushin.Wu.squarePushGauge_nonneg
#print axioms RicciVerification.Grushin.Wu.squarePushGauge_zero
#print axioms RicciVerification.Grushin.Wu.squarePushGauge_add_le
#print axioms RicciVerification.Grushin.Wu.squarePushGauge_smul
#print axioms RicciVerification.Grushin.Wu.squarePushGauge_lipschitz
#print axioms RicciVerification.Grushin.Wu.squarePushGauge_le
#print axioms RicciVerification.Grushin.Wu.squarePushHomeomorph
#print axioms RicciVerification.Grushin.Wu.squarePushHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.squarePushHomeomorph_zero
#print axioms RicciVerification.Grushin.Wu.squarePushHomeomorph_fixed
#print axioms RicciVerification.Grushin.Wu.squarePush_dist_upper
#print axioms RicciVerification.Grushin.Wu.squarePush_dist_lower
