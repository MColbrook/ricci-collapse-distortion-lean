module

public import RicciVerification.GrushinLTransferReparamHeight
public import RicciVerification.GrushinLTransferBlendedBounds

/-! Explicit joint coordinate bounds for the ACTUAL whole source height
reparametrization. The lower quotient bound pays the changing denominator;
the whole profile pays both clipped heights. A full metric inverse will
use these bounds together with the proved vertical lower secant. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem lTransferLowerReparam_difference {x y z u v w : ℝ}
    (hy : y∈Icc (-3 : ℝ) 3) (hv : v∈Icc (-3 : ℝ) 3)
    (hz : z∈Icc (0 : ℝ) (7/2)) (hw : w∈Icc (0 : ℝ) (7/2)) :
    |lTransferLowerReparam x y z-lTransferLowerReparam u v w|≤
      2000*(|x-u|+|y-v|+|z-w|) := by
  have hy0 : (1/2 : ℝ)≤7/2-y := by linarith only [hy.2]
  have hyp : 0<7/2-y := by linarith only [hy0]
  have hvp : 0<7/2-v := by linarith only [hv.2]
  have ht := lTransferLowerReparam_mem u hv hw
  have hf := lTransferBlendedLowerHeight_difference (x:=x) (u:=u) hy hv hz hw
  have hc1 : lTransferLowerReparam x y z*(7/2-y)=(7/2)*lTransferBlendedLowerHeight x y z := by
    rw [lTransferLowerReparam,div_mul_cancel₀ _ hyp.ne']
  have hc2 : lTransferLowerReparam u v w*(7/2-v)=(7/2)*lTransferBlendedLowerHeight u v w := by
    rw [lTransferLowerReparam,div_mul_cancel₀ _ hvp.ne']
  have he : (lTransferLowerReparam x y z-lTransferLowerReparam u v w)*(7/2-y)=
      (7/2)*(lTransferBlendedLowerHeight x y z-lTransferBlendedLowerHeight u v w)+
        lTransferLowerReparam u v w*(y-v) := by
    nlinarith only [hc1,hc2]
  have hb : |lTransferLowerReparam x y z-lTransferLowerReparam u v w| *(7/2-y)≤
      (7/2)* |lTransferBlendedLowerHeight x y z-lTransferBlendedLowerHeight u v w|+
        lTransferLowerReparam u v w* |y-v| := by
    calc
      _ = |(lTransferLowerReparam x y z-lTransferLowerReparam u v w)*(7/2-y)| := by
        rw [abs_mul,abs_of_pos hyp]
      _ = _ := congrArg abs he
      _ ≤ _ := by
        simpa only [abs_mul,abs_of_nonneg ht.1,abs_of_pos (by norm_num : (0 : ℝ)<7/2)] using
          (abs_add_le ((7/2)*(lTransferBlendedLowerHeight x y z-lTransferBlendedLowerHeight u v w))
            (lTransferLowerReparam u v w*(y-v)))
  have hterm := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg (y-v))
  have hhalf := mul_le_mul_of_nonneg_left hy0
    (abs_nonneg (lTransferLowerReparam x y z-lTransferLowerReparam u v w))
  have hscaled := mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ)≤7/2)
  linarith only [hb,hterm,hhalf,hscaled,abs_nonneg (x-u),abs_nonneg (y-v),abs_nonneg (z-w)]

 theorem lTransferReparamHeight_difference {x y z u v w : ℝ}
    (hy : y∈Icc (-3 : ℝ) 3) (hv : v∈Icc (-3 : ℝ) 3)
    (hz : z∈Icc (0 : ℝ) 7) (hw : w∈Icc (0 : ℝ) 7) :
    |lTransferReparamHeight x y z-lTransferReparamHeight u v w|≤
      8192*(|x-u|+|y-v|+|z-w|) := by
  have hzlo : min z (7/2 : ℝ)∈Icc (0 : ℝ) (7/2) :=
    ⟨le_min hz.1 (by norm_num),min_le_right _ _⟩
  have hwlo : min w (7/2 : ℝ)∈Icc (0 : ℝ) (7/2) :=
    ⟨le_min hw.1 (by norm_num),min_le_right _ _⟩
  have hzhi : min (7-z) (7/2 : ℝ)∈Icc (0 : ℝ) (7/2) :=
    ⟨le_min (by linarith only [hz.2]) (by norm_num),min_le_right _ _⟩
  have hwhi : min (7-w) (7/2 : ℝ)∈Icc (0 : ℝ) (7/2) :=
    ⟨le_min (by linarith only [hw.2]) (by norm_num),min_le_right _ _⟩
  have hlo := lTransferLowerReparam_difference (x:=x) (u:=u) hy hv hzlo hwlo
  have hhi := lTransferLowerReparam_difference (x:=x) (u:=u) hy hv hzhi hwhi
  have hmlo : |min z (7/2 : ℝ)-min w (7/2)|≤|z-w| := by
    have h := abs_min_sub_min_le_max z (7/2 : ℝ) w (7/2)
    rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)] at h
    exact h
  have hmhi : |min (7-z) (7/2 : ℝ)-min (7-w) (7/2)|≤|z-w| := by
    have h := abs_min_sub_min_le_max (7-z) (7/2 : ℝ) (7-w) (7/2)
    rw [sub_self,abs_zero,max_eq_left (abs_nonneg _),show (7-z)-(7-w)=-(z-w) by ring,abs_neg] at h
    exact h
  have he : lTransferReparamHeight x y z-lTransferReparamHeight u v w=
      (lTransferLowerReparam x y (min z (7/2))-lTransferLowerReparam u v (min w (7/2)))-
        (lTransferLowerReparam x y (min (7-z) (7/2))-lTransferLowerReparam u v (min (7-w) (7/2))) := by
    unfold lTransferReparamHeight
    ring
  rw [he]
  have ht := abs_sub_le
    (lTransferLowerReparam x y (min z (7/2))-lTransferLowerReparam u v (min w (7/2))) 0
    (lTransferLowerReparam x y (min (7-z) (7/2))-lTransferLowerReparam u v (min (7-w) (7/2)))
  simp only [sub_zero,zero_sub,abs_neg] at ht
  linarith only [ht,hlo,hhi,hmlo,hmhi,abs_nonneg (x-u),abs_nonneg (y-v),abs_nonneg (z-w)]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.lTransferLowerReparam_difference
#print axioms RicciVerification.Grushin.Wu.lTransferReparamHeight_difference
