module

public import RicciVerification.GrushinCurveNormals

/-! Genuine lower square-root endpoint bounds in the physical face normals.
Integer box clearance and exact endpoint similarities prove the estimate for
the actual fixed curves, including both endpoints. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

private theorem entry_sq_large (k : CurveKind) (t : CurveTime)
    (ht : (1/49 : ℝ) ≤ (t : ℝ)) :
    (t : ℝ)/196 ≤ (curveEntry (sourceCurveLimit.val k t))^2 := by
  obtain ⟨j,hj⟩ := Set.iUnion_eq_univ_iff.1 curveBand_cover t
  by_cases hz : j=0
  · subst j
    have he : 49*(t : ℝ)=1 := by
      have hh := hj.2
      norm_num only [Fin.val_zero,Nat.cast_zero,zero_add] at hh
      linarith
    have heq : curveBandTime 0 ⟨t,hj⟩=1 :=
      curveBandTime_eq_one 0 ⟨t,hj⟩ (by simpa using he)
    rw [sourceCurveLimit_selfsimilar k 0 t hj,heq,sourceCurveLimit_end,
      curveChild_first_entry,curveChildKind_first]
    have hp : curveEntry (curveEndpoint 0)=7 := by
      norm_num [curveEntry,curveEndpoint,stripPoint]
    rw [hp]
    nlinarith [t.property.2]
  · have hpos : 0<j.val := by
      have hne : j.val≠0 := fun h => hz (Fin.ext h)
      omega
    have hc := curveChild_entry_clearance k j hpos (sourceCurveLimit_mem_child k j t hj)
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/14) hc 2
    nlinarith [t.property.2]

private theorem exit_sq_large (k : CurveKind) (t : CurveTime)
    (ht : (1/49 : ℝ) ≤ 1-(t : ℝ)) :
    (1-(t : ℝ))/196 ≤ (curveExit k (sourceCurveLimit.val k t))^2 := by
  obtain ⟨j,hj⟩ := Set.iUnion_eq_univ_iff.1 curveBand_cover t
  by_cases hz : j=48
  · subst j
    have he : 49*(t : ℝ)=48 := by
      have hh := hj.1
      norm_num at hh
      linarith
    have heq : curveBandTime 48 ⟨t,hj⟩=0 :=
      curveBandTime_eq_zero 48 ⟨t,hj⟩ (by simpa using he)
    rw [sourceCurveLimit_selfsimilar k 48 t hj,heq,sourceCurveLimit_start,
      curveChild_last_exit]
    have hp : curveExit 0 0=7 := by norm_num [curveExit]
    rw [hp]
    nlinarith [t.property.1]
  · have hlt : j.val<48 := by
      have hne : j.val≠48 := fun h => hz (Fin.ext h)
      omega
    have hc := curveChild_exit_clearance k j hlt (sourceCurveLimit_mem_child k j t hj)
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/14) hc 2
    nlinarith [t.property.1]

private theorem normal_threshold_scaled (n : ℕ) {a : ℝ}
    (ha : (1 : ℝ)/(49 : ℝ)^(n+1+1) ≤ a) : (1 : ℝ)/(49 : ℝ)^(n+1) ≤ 49*a := by
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(49:ℝ)^(n+1))).mpr
  have hm : 1 ≤ a*((49 : ℝ)^(n+1)*49) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(49:ℝ)^(n+1)*49)).mp
    simpa only [pow_succ] using ha
  nlinarith

theorem sourceCurveLimit_entry_sq_of_scale (n : ℕ) (k : CurveKind) (t : CurveTime)
    (ht : (1 : ℝ)/(49 : ℝ)^(n+1) ≤ (t : ℝ)) :
    (t : ℝ)/196 ≤ (curveEntry (sourceCurveLimit.val k t))^2 := by
  induction n generalizing k t with
  | zero =>
    apply entry_sq_large k t
    simpa only [zero_add,pow_one] using ht
  | succ n ih =>
    by_cases hlarge : (1/49 : ℝ) ≤ (t : ℝ)
    · exact entry_sq_large k t hlarge
    · have hsmall : (t : ℝ) ≤ 1/49 := le_of_not_ge hlarge
      have hb := curveTime_mem_first_band hsmall
      let τ := curveBandTime 0 ⟨t,hb⟩
      have hτ : (τ : ℝ)=49*(t : ℝ) := by simp [τ,curveBandTime]
      have hτscale : (1 : ℝ)/(49 : ℝ)^(n+1) ≤ (τ : ℝ) := by
        rw [hτ]
        exact normal_threshold_scaled n ht
      have hi := ih (curveChildKind k 0) τ hτscale
      rw [hτ] at hi
      rw [sourceCurveLimit_selfsimilar k 0 t hb,curveChild_first_entry,div_pow]
      change _ ≤ (curveEntry (sourceCurveLimit.val (curveChildKind k 0) τ))^2/7^2
      norm_num only [show (7 : ℝ)^2=49 by norm_num]
      nlinarith

theorem sourceCurveLimit_exit_sq_of_scale (n : ℕ) (k : CurveKind) (t : CurveTime)
    (ht : (1 : ℝ)/(49 : ℝ)^(n+1) ≤ 1-(t : ℝ)) :
    (1-(t : ℝ))/196 ≤ (curveExit k (sourceCurveLimit.val k t))^2 := by
  induction n generalizing k t with
  | zero =>
    apply exit_sq_large k t
    simpa only [zero_add,pow_one] using ht
  | succ n ih =>
    by_cases hlarge : (1/49 : ℝ) ≤ 1-(t : ℝ)
    · exact exit_sq_large k t hlarge
    · have hsmall : (48/49 : ℝ) ≤ (t : ℝ) := by linarith
      have hb := curveTime_mem_last_band hsmall
      let τ := curveBandTime 48 ⟨t,hb⟩
      have hτ : 1-(τ : ℝ)=49*(1-(t : ℝ)) := by
        dsimp [τ,curveBandTime]
        ring
      have hτscale : (1 : ℝ)/(49 : ℝ)^(n+1) ≤ 1-(τ : ℝ) := by
        rw [hτ]
        exact normal_threshold_scaled n ht
      have hi := ih 0 τ hτscale
      rw [hτ] at hi
      rw [sourceCurveLimit_selfsimilar k 48 t hb,curveChild_last_exit,
        curveChildKind_last,div_pow]
      change _ ≤ (curveExit 0 (sourceCurveLimit.val 0 τ))^2/7^2
      norm_num only [show (7 : ℝ)^2=49 by norm_num]
      nlinarith

/-- Actual physical entry-face normal grows at least as the square root. -/
theorem sourceCurveLimit_entry_sq_lower (k : CurveKind) (t : CurveTime) :
    (t : ℝ)/196 ≤ (curveEntry (sourceCurveLimit.val k t))^2 := by
  by_cases hz : (t : ℝ)=0
  · rw [hz]
    norm_num only [zero_div]
    exact sq_nonneg _
  · have ht : 0<(t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm hz)
    obtain ⟨n,hn,_⟩ := exists_nat_pow_near_of_lt_one ht t.property.2
      (by norm_num : (0:ℝ)<1/49) (by norm_num : (1/49:ℝ)<1)
    apply sourceCurveLimit_entry_sq_of_scale n k t
    simpa only [one_div_pow] using hn.le

/-- Actual physical exit-face normal has the symmetric lower bound. -/
theorem sourceCurveLimit_exit_sq_lower (k : CurveKind) (t : CurveTime) :
    (1-(t : ℝ))/196 ≤ (curveExit k (sourceCurveLimit.val k t))^2 := by
  by_cases hz : (t : ℝ)=1
  · rw [hz]
    norm_num only [sub_self,zero_div]
    exact sq_nonneg _
  · have ht : 0<1-(t : ℝ) := by
      have hh := lt_of_le_of_ne t.property.2 hz
      linarith
    obtain ⟨n,hn,_⟩ := exists_nat_pow_near_of_lt_one ht (by linarith [t.property.1])
      (by norm_num : (0:ℝ)<1/49) (by norm_num : (1/49:ℝ)<1)
    apply sourceCurveLimit_exit_sq_of_scale n k t
    simpa only [one_div_pow] using hn.le

end RicciVerification.Grushin.Wu
end
