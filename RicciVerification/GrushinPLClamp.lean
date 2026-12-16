module

public import RicciVerification.GrushinBendAlgebra
public import Mathlib.Tactic.FunProp

/-! A new explicit piecewise affine scalar reference bend.
The constants are exactly those for half-height 7/2 and half-width 3.
This does not identify this reference with the older bilinear lBend on its
whole boundary, and does not assert a complementary-shell extension. -/
@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

/-- The clamped shear with slope ratio 6/7. -/
def plWarp (u t : ℝ) : ℝ :=
  t - max (-(6/7)*max t 0) (min u ((6/7)*max t 0))

/-- Its exact inverse in the second coordinate. -/
def plUnwarp (u z : ℝ) : ℝ :=
  z + max (-(6/13)*max z 0) (min u (6*max z 0))

theorem plWarp_nonpos {u t : ℝ} (ht : t≤0) : plWarp u t=t := by
  simp [plWarp,max_eq_right ht,max_eq_left (min_le_right u 0)]

theorem plUnwarp_nonpos {u z : ℝ} (hz : z≤0) : plUnwarp u z=z := by
  simp [plUnwarp,max_eq_right hz,max_eq_left (min_le_right u 0)]

theorem plWarp_low {u t : ℝ} (ht : 0≤t) (hu : u≤-(6/7)*t) :
    plWarp u t=(13/7)*t := by
  rw [plWarp,max_eq_left ht,max_eq_left ((min_le_left _ _).trans hu)]
  ring

theorem plWarp_high {u t : ℝ} (ht : 0≤t) (hu : (6/7)*t≤u) :
    plWarp u t=(1/7)*t := by
  rw [plWarp,max_eq_left ht,min_eq_right hu,max_eq_right (by nlinarith)]
  ring

theorem plWarp_middle {u t : ℝ} (ht : 0≤t)
    (hu0 : -(6/7)*t≤u) (hu1 : u≤(6/7)*t) : plWarp u t=t-u := by
  rw [plWarp,max_eq_left ht,min_eq_left hu1,max_eq_right hu0]

theorem plUnwarp_low {u z : ℝ} (hz : 0≤z) (hu : u≤-(6/13)*z) :
    plUnwarp u z=(7/13)*z := by
  rw [plUnwarp,max_eq_left hz,max_eq_left ((min_le_left _ _).trans hu)]
  ring

theorem plUnwarp_high {u z : ℝ} (hz : 0≤z) (hu : 6*z≤u) :
    plUnwarp u z=7*z := by
  rw [plUnwarp,max_eq_left hz,min_eq_right hu,max_eq_right (by nlinarith)]
  ring

theorem plUnwarp_middle {u z : ℝ} (hz : 0≤z)
    (hu0 : -(6/13)*z≤u) (hu1 : u≤6*z) : plUnwarp u z=z+u := by
  rw [plUnwarp,max_eq_left hz,min_eq_left hu1,max_eq_right hu0]

/-- No restriction on either scalar coordinate is needed for either inverse. -/
theorem plUnwarp_plWarp (u t : ℝ) : plUnwarp u (plWarp u t)=t := by
  by_cases ht : t≤0
  · rw [plWarp_nonpos ht,plUnwarp_nonpos ht]
  have ht0 : 0≤t := le_of_lt (lt_of_not_ge ht)
  by_cases hlo : u≤-(6/7)*t
  · rw [plWarp_low ht0 hlo,plUnwarp_low (by positivity) (by linarith)]
    ring
  have hlo' : -(6/7)*t≤u := le_of_lt (lt_of_not_ge hlo)
  by_cases hhi : (6/7)*t≤u
  · rw [plWarp_high ht0 hhi,plUnwarp_high (by positivity) (by linarith)]
    ring
  have hhi' : u≤(6/7)*t := le_of_lt (lt_of_not_ge hhi)
  rw [plWarp_middle ht0 hlo' hhi',plUnwarp_middle (by linarith) (by linarith)
    (by linarith)]
  ring

theorem plWarp_plUnwarp (u z : ℝ) : plWarp u (plUnwarp u z)=z := by
  by_cases hz : z≤0
  · rw [plUnwarp_nonpos hz,plWarp_nonpos hz]
  have hz0 : 0≤z := le_of_lt (lt_of_not_ge hz)
  by_cases hlo : u≤-(6/13)*z
  · rw [plUnwarp_low hz0 hlo,plWarp_low (by positivity) (by linarith)]
    ring
  have hlo' : -(6/13)*z≤u := le_of_lt (lt_of_not_ge hlo)
  by_cases hhi : 6*z≤u
  · rw [plUnwarp_high hz0 hhi,plWarp_high (by positivity) (by linarith)]
    ring
  have hhi' : u≤6*z := le_of_lt (lt_of_not_ge hhi)
  rw [plUnwarp_middle hz0 hlo' hhi',plWarp_middle (by linarith) (by linarith)
    (by linarith)]
  ring

theorem continuous_plWarp : Continuous (fun q : ℝ×ℝ => plWarp q.1 q.2) := by
  unfold plWarp
  fun_prop

theorem continuous_plUnwarp : Continuous (fun q : ℝ×ℝ => plUnwarp q.1 q.2) := by
  unfold plUnwarp
  fun_prop

/-- Uniform joint-coordinate estimate, including every clamp interface. -/
theorem plWarp_difference {u v t s D : ℝ} (hD : 0≤D)
    (hu : |u-v|≤D) (ht : |t-s|≤D) : |plWarp u t-plWarp v s|≤2*D := by
  have hm : |max t 0-max s 0|≤D := (abs_max_sub_max_le_abs t s 0).trans ht
  have hp : |(6/7)*max t 0-(6/7)*max s 0|≤D := by
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<6/7)]
    nlinarith
  have hn : |-(6/7)*max t 0-(-(6/7)*max s 0)|≤D := by
    rw [show -(6/7)*max t 0-(-(6/7)*max s 0)=
      -((6/7)*max t 0-(6/7)*max s 0) by ring,abs_neg]
    exact hp
  have hi : |min u ((6/7)*max t 0)-min v ((6/7)*max s 0)|≤D :=
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le hu hp)
  have hc : |max (-(6/7)*max t 0) (min u ((6/7)*max t 0))-
      max (-(6/7)*max s 0) (min v ((6/7)*max s 0))|≤D :=
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le hn hi)
  have hid : plWarp u t-plWarp v s=(t-s)-
      (max (-(6/7)*max t 0) (min u ((6/7)*max t 0))-
       max (-(6/7)*max s 0) (min v ((6/7)*max s 0))) := by
    unfold plWarp
    ring
  rw [hid]
  exact (abs_sub _ _).trans (by linarith)

theorem plUnwarp_difference {u v z w D : ℝ} (hD : 0≤D)
    (hu : |u-v|≤D) (hz : |z-w|≤D) : |plUnwarp u z-plUnwarp v w|≤7*D := by
  have hm : |max z 0-max w 0|≤D := (abs_max_sub_max_le_abs z w 0).trans hz
  have hp : |6*max z 0-6*max w 0|≤6*D := by
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<6)]
    linarith
  have hn : |-(6/13)*max z 0-(-(6/13)*max w 0)|≤6*D := by
    rw [show -(6/13)*max z 0-(-(6/13)*max w 0)=
      -(6/13)*(max z 0-max w 0) by ring,abs_mul]
    norm_num
    nlinarith
  have hi : |min u (6*max z 0)-min v (6*max w 0)|≤6*D :=
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by linarith) hp)
  have hc : |max (-(6/13)*max z 0) (min u (6*max z 0))-
      max (-(6/13)*max w 0) (min v (6*max w 0))|≤6*D :=
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le hn hi)
  have hid : plUnwarp u z-plUnwarp v w=(z-w)+
      (max (-(6/13)*max z 0) (min u (6*max z 0))-
       max (-(6/13)*max w 0) (min v (6*max w 0))) := by
    unfold plUnwarp
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (by linarith)

/-- The global planar clamped shear and its global continuous inverse. -/
def plShearHomeomorph : (ℝ×ℝ)≃ₜ(ℝ×ℝ) where
  toFun q := (q.1,plWarp q.1 q.2)
  invFun q := (q.1,plUnwarp q.1 q.2)
  left_inv q := by ext <;> simp [plUnwarp_plWarp]
  right_inv q := by ext <;> simp [plWarp_plUnwarp]
  continuous_toFun := continuous_fst.prodMk continuous_plWarp
  continuous_invFun := continuous_fst.prodMk continuous_plUnwarp

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.plWarp_nonpos
#print axioms RicciVerification.Grushin.Wu.plUnwarp_nonpos
#print axioms RicciVerification.Grushin.Wu.plWarp_low
#print axioms RicciVerification.Grushin.Wu.plWarp_high
#print axioms RicciVerification.Grushin.Wu.plWarp_middle
#print axioms RicciVerification.Grushin.Wu.plUnwarp_low
#print axioms RicciVerification.Grushin.Wu.plUnwarp_high
#print axioms RicciVerification.Grushin.Wu.plUnwarp_middle
#print axioms RicciVerification.Grushin.Wu.plUnwarp_plWarp
#print axioms RicciVerification.Grushin.Wu.plWarp_plUnwarp
#print axioms RicciVerification.Grushin.Wu.continuous_plWarp
#print axioms RicciVerification.Grushin.Wu.continuous_plUnwarp
#print axioms RicciVerification.Grushin.Wu.plWarp_difference
#print axioms RicciVerification.Grushin.Wu.plUnwarp_difference
#print axioms RicciVerification.Grushin.Wu.plShearHomeomorph