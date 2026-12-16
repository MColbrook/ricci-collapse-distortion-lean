module

public import RicciVerification.GrushinAnnulusBounds
public import RicciVerification.GrushinReflectedCores

/-! A genuine bilipschitz three-dimensional straight annulus building map.
The round cylinder has height one and the literal I block has height seven,
so the actual height coordinate is multiplied by seven. The physical core
annulus extension is a separate obligation, not assumed in this module. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

def crossCoordinates (q : UnitSpace) : CrossSpace := WithLp.toLp 2 ![q 0,q 1]
def joinCrossHeight (x : CrossSpace) (t : ℝ) : UnitSpace := WithLp.toLp 2 ![x 0,x 1,t]

@[simp] theorem crossCoordinates_joinCrossHeight (x : CrossSpace) (t : ℝ) :
    crossCoordinates (joinCrossHeight x t)=x := by
  ext r
  fin_cases r <;> rfl

@[simp] theorem joinCrossHeight_crossCoordinates (q : UnitSpace) :
    joinCrossHeight (crossCoordinates q) (q 2)=q := by
  ext r
  fin_cases r <;> rfl

theorem continuous_crossCoordinates : Continuous crossCoordinates := by
  unfold crossCoordinates
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro r
  fin_cases r <;> dsimp <;> fun_prop

theorem dist_sq_cross_height (q q' : UnitSpace) :
    (dist q q')^2=(dist (crossCoordinates q) (crossCoordinates q'))^2+(q 2-q' 2)^2 := by
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_two,PiLp.sub_apply]
  norm_num [crossCoordinates]

theorem crossCoordinates_dist_le (q q' : UnitSpace) :
    dist (crossCoordinates q) (crossCoordinates q') ≤ dist q q' := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  nlinarith [dist_sq_cross_height q q',sq_nonneg (q 2-q' 2)]

theorem dist_le_cross_add_height (q q' : UnitSpace) :
    dist q q' ≤ dist (crossCoordinates q) (crossCoordinates q')+|q 2-q' 2| := by
  apply (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg (abs_nonneg _))).mp
  nlinarith [dist_sq_cross_height q q',sq_abs (q 2-q' 2),
    mul_nonneg (dist_nonneg (x:=crossCoordinates q) (y:=crossCoordinates q')) (abs_nonneg (q 2-q' 2))]

def roundAnnulusCylinder : Set UnitSpace :=
  {q | crossCoordinates q∈roundCrossAnnulus ∧ q 2∈Icc (0 : ℝ) 1}

def squareAnnulusCylinder : Set UnitSpace :=
  {q | crossCoordinates q∈squareCrossAnnulus ∧ q 2∈Icc (0 : ℝ) 7}

def straightAnnulusMap (q : UnitSpace) : UnitSpace :=
  joinCrossHeight (roundToSquare (crossCoordinates q)) (7*q 2)

def straightAnnulusInverse (q : UnitSpace) : UnitSpace :=
  joinCrossHeight (squareToRound (crossCoordinates q)) (q 2/7)

theorem straightAnnulusMap_mem {q : UnitSpace} (hq : q∈roundAnnulusCylinder) :
    straightAnnulusMap q∈squareAnnulusCylinder := by
  refine ⟨?_,?_,?_⟩
  · simpa only [straightAnnulusMap,crossCoordinates_joinCrossHeight] using roundToSquare_mem hq.1
  · change 0 ≤ 7*q 2
    linarith [hq.2.1]
  · change 7*q 2 ≤ 7
    linarith [hq.2.2]

theorem straightAnnulusInverse_mem {q : UnitSpace} (hq : q∈squareAnnulusCylinder) :
    straightAnnulusInverse q∈roundAnnulusCylinder := by
  refine ⟨?_,?_,?_⟩
  · simpa only [straightAnnulusInverse,crossCoordinates_joinCrossHeight] using squareToRound_mem hq.1
  · change 0 ≤ q 2/7
    linarith [hq.2.1]
  · change q 2/7 ≤ 1
    linarith [hq.2.2]

theorem straightAnnulusInverse_map {q : UnitSpace} (hq : q∈roundAnnulusCylinder) :
    straightAnnulusInverse (straightAnnulusMap q)=q := by
  unfold straightAnnulusInverse straightAnnulusMap
  rw [crossCoordinates_joinCrossHeight,squareToRound_roundToSquare hq.1]
  change joinCrossHeight (crossCoordinates q) (7*q 2/7)=q
  rw [mul_div_cancel_left₀ (q 2) (by norm_num : (7:ℝ)≠0)]
  exact joinCrossHeight_crossCoordinates q

theorem straightAnnulusMap_inverse {q : UnitSpace} (hq : q∈squareAnnulusCylinder) :
    straightAnnulusMap (straightAnnulusInverse q)=q := by
  unfold straightAnnulusMap straightAnnulusInverse
  rw [crossCoordinates_joinCrossHeight,roundToSquare_squareToRound hq.1]
  change joinCrossHeight (crossCoordinates q) (7*(q 2/7))=q
  have he : 7*(q 2/7)=q 2 := by ring
  rw [he]
  exact joinCrossHeight_crossCoordinates q

theorem continuous_straightAnnulusMap :
    Continuous (fun q : roundAnnulusCylinder => straightAnnulusMap q) := by
  have hc : Continuous (fun q : roundAnnulusCylinder =>
      (⟨crossCoordinates q,q.property.1⟩ : roundCrossAnnulus)) :=
    (continuous_crossCoordinates.comp continuous_subtype_val).subtype_mk _
  have hf := continuous_roundToSquare.comp hc
  unfold straightAnnulusMap joinCrossHeight
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro r
  fin_cases r
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp hf
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp hf
  · dsimp
    fun_prop

theorem continuous_straightAnnulusInverse :
    Continuous (fun q : squareAnnulusCylinder => straightAnnulusInverse q) := by
  have hc : Continuous (fun q : squareAnnulusCylinder =>
      (⟨crossCoordinates q,q.property.1⟩ : squareCrossAnnulus)) :=
    (continuous_crossCoordinates.comp continuous_subtype_val).subtype_mk _
  have hf := continuous_squareToRound.comp hc
  unfold straightAnnulusInverse joinCrossHeight
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro r
  fin_cases r
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp hf
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp hf
  · dsimp
    fun_prop

def straightAnnulusHomeomorph : roundAnnulusCylinder≃ₜsquareAnnulusCylinder where
  toFun q := ⟨straightAnnulusMap q,straightAnnulusMap_mem q.property⟩
  invFun q := ⟨straightAnnulusInverse q,straightAnnulusInverse_mem q.property⟩
  left_inv q := Subtype.ext (straightAnnulusInverse_map q.property)
  right_inv q := Subtype.ext (straightAnnulusMap_inverse q.property)
  continuous_toFun := continuous_straightAnnulusMap.subtype_mk _
  continuous_invFun := continuous_straightAnnulusInverse.subtype_mk _

/-- Genuine Euclidean upper bound, using the actual L2 ambient metric. -/
theorem straightAnnulusMap_dist_le {q q' : UnitSpace}
    (hq : q∈roundAnnulusCylinder) (hq' : q'∈roundAnnulusCylinder) :
    dist (straightAnnulusMap q) (straightAnnulusMap q') ≤ 30000*dist q q' := by
  have h := dist_le_cross_add_height (straightAnnulusMap q) (straightAnnulusMap q')
  have hf := roundToSquare_dist_le hq.1 hq'.1
  have hc := crossCoordinates_dist_le q q'
  have hz := coordinate_abs_sub_le_dist q q' 2
  simp only [straightAnnulusMap,crossCoordinates_joinCrossHeight] at h
  change dist (straightAnnulusMap q) (straightAnnulusMap q') ≤
    dist (roundToSquare (crossCoordinates q)) (roundToSquare (crossCoordinates q'))+|7*q 2-7*q' 2| at h
  rw [show 7*q 2-7*q' 2=7*(q 2-q' 2) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7)] at h
  nlinarith [dist_nonneg (x:=q) (y:=q')]

theorem straightAnnulusInverse_dist_le {q q' : UnitSpace}
    (hq : q∈squareAnnulusCylinder) (hq' : q'∈squareAnnulusCylinder) :
    dist (straightAnnulusInverse q) (straightAnnulusInverse q') ≤ 76*dist q q' := by
  have h := dist_le_cross_add_height (straightAnnulusInverse q) (straightAnnulusInverse q')
  have hf := squareToRound_dist_le hq.1 hq'.1
  have hc := crossCoordinates_dist_le q q'
  have hz := coordinate_abs_sub_le_dist q q' 2
  simp only [straightAnnulusInverse,crossCoordinates_joinCrossHeight] at h
  change dist (straightAnnulusInverse q) (straightAnnulusInverse q') ≤
    dist (squareToRound (crossCoordinates q)) (squareToRound (crossCoordinates q'))+|q 2/7-q' 2/7| at h
  rw [show q 2/7-q' 2/7=(q 2-q' 2)/7 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<7)] at h
  nlinarith [dist_nonneg (x:=q) (y:=q')]

theorem straightAnnulusHomeomorph_bilipschitz (q q' : roundAnnulusCylinder) :
    dist (straightAnnulusHomeomorph q) (straightAnnulusHomeomorph q') ≤ 30000*dist q q' ∧
      dist q q' ≤ 30000*dist (straightAnnulusHomeomorph q) (straightAnnulusHomeomorph q') := by
  constructor
  · exact straightAnnulusMap_dist_le q.property q'.property
  · have h := straightAnnulusInverse_dist_le (straightAnnulusMap_mem q.property) (straightAnnulusMap_mem q'.property)
    rw [straightAnnulusInverse_map q.property,straightAnnulusInverse_map q'.property] at h
    change dist (q : UnitSpace) (q' : UnitSpace) ≤
      30000*dist (straightAnnulusMap q) (straightAnnulusMap q')
    nlinarith [dist_nonneg (x:=straightAnnulusMap q) (y:=straightAnnulusMap q')]

def roundHeightReflection (q : UnitSpace) : UnitSpace := stripPoint (q 0) (q 1) (1-q 2)

/-- Exact source-height/target-height reflection compatibility. -/
theorem straightAnnulusMap_reflection (q : UnitSpace) :
    straightAnnulusMap (roundHeightReflection q)=iBlockReflection (straightAnnulusMap q) := by
  have hc : crossCoordinates (roundHeightReflection q)=crossCoordinates q := by
    ext r
    fin_cases r <;> rfl
  unfold straightAnnulusMap
  rw [hc]
  ext r
  fin_cases r <;> norm_num [roundHeightReflection,stripPoint,joinCrossHeight,iBlockReflection] <;> ring

end RicciVerification.Grushin.Wu
end
