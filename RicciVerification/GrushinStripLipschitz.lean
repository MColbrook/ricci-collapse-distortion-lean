module

public import RicciVerification.GrushinCoreTube

/-! Genuine L2 distance estimates for the actual closed child-strip maps.
The scale-seven parameter coordinates and scale-one-seventh physical child
similarities cancel exactly. No global or infinite embedding is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
namespace RicciVerification.Grushin.Wu

theorem quarterInput_dist (t : Fin 4) (q q' : UnitSpace) :
    dist (quarterInput t q) (quarterInput t q')=dist q q' := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
  fin_cases t <;> norm_num [quarterInput,quarterX,quarterY] <;> ring

theorem stripToSource_dist (j : Fin 49) (q q' : UnitSpace) :
    dist (stripToSource j q) (stripToSource j q')=7*dist q q' := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  simp only [dist_eq_norm,mul_pow,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
  norm_num [stripToSource]
  ring

theorem lBend_dist_lower {q q' : UnitSpace} (hq : q∈iBlock) (hq' : q'∈iBlock) :
    dist q q' ≤ 212*dist (lBend q) (lBend q') := by
  have h := lUnbend_dist_le (lBend_mem_lBlock hq) (lBend_mem_lBlock hq')
  simpa only [lUnbend_lBend hq,lUnbend_lBend hq'] using h

/-- Exact absolute upper and inverse bounds on each actual closed strip. -/
theorem iStripMap_dist_bounds (j : Fin 49) {q q' : UnitSpace}
    (hq : q∈parameterStrip j) (hq' : q'∈parameterStrip j) :
    dist (iStripMap j q) (iStripMap j q') ≤ 8*dist q q' ∧
      dist q q' ≤ 212*dist (iStripMap j q) (iStripMap j q') := by
  have hsource : quarterInput (iChildTwist j) (stripToSource j q)∈iBlock :=
    (quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q).mp hq)
  have hsource' : quarterInput (iChildTwist j) (stripToSource j q')∈iBlock :=
    (quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q').mp hq')
  have hd : dist (quarterInput (iChildTwist j) (stripToSource j q))
      (quarterInput (iChildTwist j) (stripToSource j q'))=7*dist q q' := by
    rw [quarterInput_dist,stripToSource_dist]
  unfold iStripMap
  rw [iChildMap_dist]
  by_cases h : UnitStraight iCoreVertices j
  · simp only [if_pos h,hd]
    constructor <;> nlinarith [dist_nonneg (x:=q) (y:=q')]
  · simp only [if_neg h]
    have hf := lBend_dist_le hsource hsource'
    have hb := lBend_dist_lower hsource hsource'
    rw [hd] at hf hb
    constructor <;> linarith

/-- Exact absolute upper and inverse bounds on each actual closed strip. -/
theorem lStripMap_dist_bounds (j : Fin 49) {q q' : UnitSpace}
    (hq : q∈parameterStrip j) (hq' : q'∈parameterStrip j) :
    dist (lStripMap j q) (lStripMap j q') ≤ 8*dist q q' ∧
      dist q q' ≤ 212*dist (lStripMap j q) (lStripMap j q') := by
  have hsource : quarterInput (lChildTwist j) (stripToSource j q)∈iBlock :=
    (quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q).mp hq)
  have hsource' : quarterInput (lChildTwist j) (stripToSource j q')∈iBlock :=
    (quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q').mp hq')
  have hd : dist (quarterInput (lChildTwist j) (stripToSource j q))
      (quarterInput (lChildTwist j) (stripToSource j q'))=7*dist q q' := by
    rw [quarterInput_dist,stripToSource_dist]
  unfold lStripMap
  rw [lChildMap_dist]
  by_cases h : UnitStraight lCoreVertices j
  · simp only [if_pos h,hd]
    constructor <;> nlinarith [dist_nonneg (x:=q) (y:=q')]
  · simp only [if_neg h]
    have hf := lBend_dist_le hsource hsource'
    have hb := lBend_dist_lower hsource hsource'
    rw [hd] at hf hb
    constructor <;> linarith

end RicciVerification.Grushin.Wu
end
