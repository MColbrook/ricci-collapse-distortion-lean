module

public import RicciVerification.GrushinCollarBendBounds
public import RicciVerification.GrushinStripLipschitz

/-! Genuine absolute forward/inverse metric bounds on each actual wider
physical child chart. Transverse rescaling and actual similarity factors
are included; no Lipschitz inverse is inferred from compactness. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

theorem collarStretch_dist_le (q q' : UnitSpace) :
    dist (collarStretch q) (collarStretch q') ≤ 4*dist q q' := by
  have hd := dist_le_coordinate_abs_sum (collarStretch q) (collarStretch q')
  change dist (collarStretch q) (collarStretch q') ≤
    |(25/24)*q 0-(25/24)*q' 0|+|(25/24)*q 1-(25/24)*q' 1|+|q 2-q' 2| at hd
  have he (a b : ℝ) : |(25/24)*a-(25/24)*b|=(25/24)*|a-b| := by
    rw [←mul_sub,abs_mul]
    norm_num
  rw [he,he] at hd
  linarith [coordinate_abs_sub_le_dist q q' 0,coordinate_abs_sub_le_dist q q' 1,
    coordinate_abs_sub_le_dist q q' 2,dist_nonneg (x:=q) (y:=q')]

theorem collarUnstretch_dist_le (q q' : UnitSpace) :
    dist (collarUnstretch q) (collarUnstretch q') ≤ 3*dist q q' := by
  have hd := dist_le_coordinate_abs_sum (collarUnstretch q) (collarUnstretch q')
  change dist (collarUnstretch q) (collarUnstretch q') ≤
    |(24/25)*q 0-(24/25)*q' 0|+|(24/25)*q 1-(24/25)*q' 1|+|q 2-q' 2| at hd
  have he (a b : ℝ) : |(24/25)*a-(24/25)*b|=(24/25)*|a-b| := by
    rw [←mul_sub,abs_mul]
    norm_num
  rw [he,he] at hd
  linarith [coordinate_abs_sub_le_dist q q' 0,coordinate_abs_sub_le_dist q q' 1,
    coordinate_abs_sub_le_dist q q' 2,dist_nonneg (x:=q) (y:=q')]

theorem collarStretch_dist_lower (q q' : UnitSpace) :
    dist q q' ≤ 3*dist (collarStretch q) (collarStretch q') := by
  have h := collarUnstretch_dist_le (collarStretch q) (collarStretch q')
  have he (v : UnitSpace) : collarUnstretch (collarStretch v)=v :=
    collarStretchHomeomorph.symm_apply_apply v
  simpa only [he] using h

theorem lBend_dist_lower_collar {q q' : UnitSpace}
    (hq : q∈wideIBlock collarWidth) (hq' : q'∈wideIBlock collarWidth) :
    dist q q' ≤ 1024*dist (lBend q) (lBend q') := by
  have hR : collarWidth<7/2 := by norm_num [collarWidth]
  have h := lUnbend_dist_le_collar (lBend_mem_wideLBlock hR hq) (lBend_mem_wideLBlock hR hq')
  simpa only [lUnbend_lBend_wide hR hq,lUnbend_lBend_wide hR hq'] using h

theorem iCollarStripMap_dist_bounds (j : Fin 49) {q q' : UnitSpace}
    (hq : q∈parameterStrip j) (hq' : q'∈parameterStrip j) :
    dist (iCollarStripMap j q) (iCollarStripMap j q') ≤ 40*dist q q' ∧
      dist q q' ≤ 4096*dist (iCollarStripMap j q) (iCollarStripMap j q') := by
  have hsource : quarterInput (iChildTwist j) (stripToSource j (collarStretch q))∈wideIBlock collarWidth := by
    rw [←collarStretch_stripToSource,←collarStretch_quarterInput]
    exact (collarStretch_mem_wideI_iff _).mp
      ((quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q).mp hq))
  have hsource' : quarterInput (iChildTwist j) (stripToSource j (collarStretch q'))∈wideIBlock collarWidth := by
    rw [←collarStretch_stripToSource,←collarStretch_quarterInput]
    exact (collarStretch_mem_wideI_iff _).mp
      ((quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q').mp hq'))
  have hd : dist (quarterInput (iChildTwist j) (stripToSource j (collarStretch q)))
      (quarterInput (iChildTwist j) (stripToSource j (collarStretch q')))=
      7*dist (collarStretch q) (collarStretch q') := by rw [quarterInput_dist,stripToSource_dist]
  have hfS := collarStretch_dist_le q q'
  have hbS := collarStretch_dist_lower q q'
  unfold iCollarStripMap iStripMap
  rw [iChildMap_dist]
  by_cases h : UnitStraight iCoreVertices j
  · simp only [if_pos h,hd]
    constructor <;> nlinarith [dist_nonneg (x:=q) (y:=q'),
      dist_nonneg (x:=collarStretch q) (y:=collarStretch q')]
  · simp only [if_neg h]
    have hf := lBend_dist_le_collar hsource hsource'
    have hb := lBend_dist_lower_collar hsource hsource'
    rw [hd] at hf hb
    constructor <;> linarith [dist_nonneg (x:=lBend (quarterInput (iChildTwist j) (stripToSource j (collarStretch q)) ))
      (y:=lBend (quarterInput (iChildTwist j) (stripToSource j (collarStretch q'))))]

theorem lCollarStripMap_dist_bounds (j : Fin 49) {q q' : UnitSpace}
    (hq : q∈parameterStrip j) (hq' : q'∈parameterStrip j) :
    dist (lCollarStripMap j q) (lCollarStripMap j q') ≤ 40*dist q q' ∧
      dist q q' ≤ 4096*dist (lCollarStripMap j q) (lCollarStripMap j q') := by
  have hsource : quarterInput (lChildTwist j) (stripToSource j (collarStretch q))∈wideIBlock collarWidth := by
    rw [←collarStretch_stripToSource,←collarStretch_quarterInput]
    exact (collarStretch_mem_wideI_iff _).mp
      ((quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q).mp hq))
  have hsource' : quarterInput (lChildTwist j) (stripToSource j (collarStretch q'))∈wideIBlock collarWidth := by
    rw [←collarStretch_stripToSource,←collarStretch_quarterInput]
    exact (collarStretch_mem_wideI_iff _).mp
      ((quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q').mp hq'))
  have hd : dist (quarterInput (lChildTwist j) (stripToSource j (collarStretch q)))
      (quarterInput (lChildTwist j) (stripToSource j (collarStretch q')))=
      7*dist (collarStretch q) (collarStretch q') := by rw [quarterInput_dist,stripToSource_dist]
  have hfS := collarStretch_dist_le q q'
  have hbS := collarStretch_dist_lower q q'
  unfold lCollarStripMap lStripMap
  rw [lChildMap_dist]
  by_cases h : UnitStraight lCoreVertices j
  · simp only [if_pos h,hd]
    constructor <;> nlinarith [dist_nonneg (x:=q) (y:=q'),
      dist_nonneg (x:=collarStretch q) (y:=collarStretch q')]
  · simp only [if_neg h]
    have hf := lBend_dist_le_collar hsource hsource'
    have hb := lBend_dist_lower_collar hsource hsource'
    rw [hd] at hf hb
    constructor <;> linarith [dist_nonneg (x:=lBend (quarterInput (lChildTwist j) (stripToSource j (collarStretch q)) ))
      (y:=lBend (quarterInput (lChildTwist j) (stripToSource j (collarStretch q'))))]

end RicciVerification.Grushin.Wu
end
