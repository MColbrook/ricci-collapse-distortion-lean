module

public import RicciVerification.GrushinCurveAddresses
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! Genuine square-root upper endpoint bounds for the constructed source curves.
The exact49/7 functional equation and an Archimedean power scale close the
induction; no Hölder conclusion is assumed of the fixed curves. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

theorem sourceCurveLimit_start_dist_le (k : CurveKind) (t : CurveTime) :
    dist (sourceCurveLimit.val k t) 0 ≤ 20 := by
  have h0 := sourceCurveLimit_mem_parent k 0
  rw [sourceCurveLimit_start] at h0
  exact curveParent_dist_le k (sourceCurveLimit_mem_parent k t) h0

theorem sourceCurveLimit_end_dist_le (k : CurveKind) (t : CurveTime) :
    dist (sourceCurveLimit.val k t) (curveEndpoint k) ≤ 20 := by
  have h1 := sourceCurveLimit_mem_parent k 1
  rw [sourceCurveLimit_end] at h1
  exact curveParent_dist_le k (sourceCurveLimit_mem_parent k t) h1

theorem curveTime_mem_first_band {t : CurveTime} (ht : (t : ℝ) ≤ 1/49) : t∈curveBand 0 := by
  simp only [curveBand, Set.mem_setOf_eq, Fin.val_zero, Nat.cast_zero, zero_add]
  constructor <;> linarith [t.property.1]

theorem curveTime_mem_last_band {t : CurveTime} (ht : (48/49 : ℝ) ≤ (t : ℝ)) : t∈curveBand 48 := by
  simp only [curveBand, Set.mem_setOf_eq]
  norm_num
  constructor <;> linarith [t.property.2]

theorem sourceCurveLimit_start_scaled (k : CurveKind) (t : CurveTime) (ht : t∈curveBand 0) :
    dist (sourceCurveLimit.val k t) 0=
      dist (sourceCurveLimit.val (curveChildKind k 0) (curveBandTime 0 ⟨t,ht⟩)) 0/7 := by
  rw [sourceCurveLimit_selfsimilar k 0 t ht]
  conv_lhs => arg 2; rw [←curveChild_first_start k]
  exact curveChild_dist k 0 _ _

theorem sourceCurveLimit_end_scaled (k : CurveKind) (t : CurveTime) (ht : t∈curveBand 48) :
    dist (sourceCurveLimit.val k t) (curveEndpoint k)=
      dist (sourceCurveLimit.val (curveChildKind k 48) (curveBandTime 48 ⟨t,ht⟩))
        (curveEndpoint (curveChildKind k 48))/7 := by
  rw [sourceCurveLimit_selfsimilar k 48 t ht]
  conv_lhs => arg 2; rw [←curveChild_last_end k]
  exact curveChild_dist k 48 _ _

private theorem geometric_threshold_scaled (n : ℕ) {a : ℝ}
    (ha : (1 : ℝ)/(49 : ℝ)^(n+1+1) ≤ a) : (1 : ℝ)/(49 : ℝ)^(n+1) ≤ 49*a := by
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(49:ℝ)^(n+1))).mpr
  have hm : 1 ≤ a*((49 : ℝ)^(n+1)*49) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(49:ℝ)^(n+1)*49)).mp
    simpa only [pow_succ] using ha
  nlinarith

private theorem start_dist_sq_large (k : CurveKind) (t : CurveTime) (ht : (1/49 : ℝ) ≤ (t : ℝ)) :
    (dist (sourceCurveLimit.val k t) 0)^2 ≤ 19600*(t : ℝ) := by
  have hd := sourceCurveLimit_start_dist_le k t
  have hdsq : (dist (sourceCurveLimit.val k t) 0)^2 ≤ (20 : ℝ)^2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  nlinarith

private theorem end_dist_sq_large (k : CurveKind) (t : CurveTime) (ht : (1/49 : ℝ) ≤ 1-(t : ℝ)) :
    (dist (sourceCurveLimit.val k t) (curveEndpoint k))^2 ≤ 19600*(1-(t : ℝ)) := by
  have hd := sourceCurveLimit_end_dist_le k t
  have hdsq : (dist (sourceCurveLimit.val k t) (curveEndpoint k))^2 ≤ (20 : ℝ)^2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  nlinarith

theorem sourceCurveLimit_start_sq_of_scale (n : ℕ) (k : CurveKind) (t : CurveTime)
    (ht : (1 : ℝ)/(49 : ℝ)^(n+1) ≤ (t : ℝ)) :
    (dist (sourceCurveLimit.val k t) 0)^2 ≤ 19600*(t : ℝ) := by
  induction n generalizing k t with
  | zero =>
    apply start_dist_sq_large k t
    simpa only [zero_add,pow_one] using ht
  | succ n ih =>
    by_cases hlarge : (1/49 : ℝ) ≤ (t : ℝ)
    · exact start_dist_sq_large k t hlarge
    · have hsmall : (t : ℝ) ≤ 1/49 := le_of_not_ge hlarge
      have hb := curveTime_mem_first_band hsmall
      let τ := curveBandTime 0 ⟨t,hb⟩
      have hτ : (τ : ℝ)=49*(t : ℝ) := by simp [τ,curveBandTime]
      have hτscale : (1 : ℝ)/(49 : ℝ)^(n+1) ≤ (τ : ℝ) := by
        rw [hτ]
        exact geometric_threshold_scaled n ht
      have hi := ih (curveChildKind k 0) τ hτscale
      rw [hτ] at hi
      rw [sourceCurveLimit_start_scaled k t hb,div_pow]
      change (dist (sourceCurveLimit.val (curveChildKind k 0) τ) 0)^2/7^2 ≤ _
      norm_num only [show (7 : ℝ)^2=49 by norm_num]
      nlinarith

theorem sourceCurveLimit_end_sq_of_scale (n : ℕ) (k : CurveKind) (t : CurveTime)
    (ht : (1 : ℝ)/(49 : ℝ)^(n+1) ≤ 1-(t : ℝ)) :
    (dist (sourceCurveLimit.val k t) (curveEndpoint k))^2 ≤ 19600*(1-(t : ℝ)) := by
  induction n generalizing k t with
  | zero =>
    apply end_dist_sq_large k t
    simpa only [zero_add,pow_one] using ht
  | succ n ih =>
    by_cases hlarge : (1/49 : ℝ) ≤ 1-(t : ℝ)
    · exact end_dist_sq_large k t hlarge
    · have hsmall : (48/49 : ℝ) ≤ (t : ℝ) := by linarith
      have hb := curveTime_mem_last_band hsmall
      let τ := curveBandTime 48 ⟨t,hb⟩
      have hτ : 1-(τ : ℝ)=49*(1-(t : ℝ)) := by
        dsimp [τ,curveBandTime]
        norm_num
        ring
      have hτscale : (1 : ℝ)/(49 : ℝ)^(n+1) ≤ 1-(τ : ℝ) := by
        rw [hτ]
        exact geometric_threshold_scaled n ht
      have hi := ih (curveChildKind k 48) τ hτscale
      rw [hτ] at hi
      rw [sourceCurveLimit_end_scaled k t hb,div_pow]
      change (dist (sourceCurveLimit.val (curveChildKind k 48) τ)
        (curveEndpoint (curveChildKind k 48)))^2/7^2 ≤ _
      norm_num
      nlinarith

/-- Actual square-root upper endpoint bound, including the zero endpoint. -/
theorem sourceCurveLimit_start_sq_upper (k : CurveKind) (t : CurveTime) :
    (dist (sourceCurveLimit.val k t) 0)^2 ≤ 19600*(t : ℝ) := by
  by_cases hz : (t : ℝ)=0
  · have ht : t=0 := Subtype.ext hz
    subst t
    simp [sourceCurveLimit_start]
  · have ht : 0<(t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm hz)
    obtain ⟨n,hn,_⟩ := exists_nat_pow_near_of_lt_one ht t.property.2
      (by norm_num : (0:ℝ)<1/49) (by norm_num : (1/49:ℝ)<1)
    apply sourceCurveLimit_start_sq_of_scale n k t
    simpa only [one_div_pow] using hn.le

/-- Actual square-root upper endpoint bound at the other end. -/
theorem sourceCurveLimit_end_sq_upper (k : CurveKind) (t : CurveTime) :
    (dist (sourceCurveLimit.val k t) (curveEndpoint k))^2 ≤ 19600*(1-(t : ℝ)) := by
  by_cases hz : (t : ℝ)=1
  · have ht : t=1 := Subtype.ext hz
    subst t
    simp [sourceCurveLimit_end]
  · have ht : 0<1-(t : ℝ) := by
      have hh := lt_of_le_of_ne t.property.2 hz
      linarith
    obtain ⟨n,hn,_⟩ := exists_nat_pow_near_of_lt_one ht (by linarith [t.property.1])
      (by norm_num : (0:ℝ)<1/49) (by norm_num : (1/49:ℝ)<1)
    apply sourceCurveLimit_end_sq_of_scale n k t
    simpa only [one_div_pow] using hn.le

end RicciVerification.Grushin.Wu
end
