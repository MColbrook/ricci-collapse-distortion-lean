module

public import RicciVerification.GrushinAnnulusCylinder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The exact marked π/4 rotation in Wu's radial annulus construction.
The four cardinal outer points map to the four printed square corners;
the actual three-dimensional map scales height from one to seven and
intertwines the source involutions. The physical core-tube extension
is not supplied or assumed here. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

def cornerCoefficient : ℝ := Real.sqrt 2/2

theorem cornerCoefficient_pos : 0<cornerCoefficient := by
  unfold cornerCoefficient
  positivity

theorem cornerCoefficient_sq : cornerCoefficient^2=(1/2 : ℝ) := by
  norm_num [cornerCoefficient,div_pow,Real.sq_sqrt]

theorem cornerCoefficient_eq_cos : cornerCoefficient=Real.cos (Real.pi/4) :=
  Real.cos_pi_div_four.symm

theorem cornerCoefficient_eq_sin : cornerCoefficient=Real.sin (Real.pi/4) :=
  Real.sin_pi_div_four.symm

def cornerRotation (x : CrossSpace) : CrossSpace :=
  WithLp.toLp 2 ![cornerCoefficient*(x 0-x 1),cornerCoefficient*(x 0+x 1)]

def cornerInverse (x : CrossSpace) : CrossSpace :=
  WithLp.toLp 2 ![cornerCoefficient*(x 0+x 1),cornerCoefficient*(x 1-x 0)]

theorem cornerInverse_rotation (x : CrossSpace) : cornerInverse (cornerRotation x)=x := by
  ext r
  fin_cases r <;> norm_num [cornerRotation,cornerInverse] <;> ring_nf <;>
    norm_num [cornerCoefficient_sq] <;> ring

theorem cornerRotation_inverse (x : CrossSpace) : cornerRotation (cornerInverse x)=x := by
  ext r
  fin_cases r <;> norm_num [cornerRotation,cornerInverse] <;> ring_nf <;>
    norm_num [cornerCoefficient_sq] <;> ring

theorem cornerRotation_dist (x y : CrossSpace) : dist (cornerRotation x) (cornerRotation y)=dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,PiLp.sub_apply]
  norm_num [cornerRotation]
  ring_nf
  norm_num [cornerCoefficient_sq] <;> ring

theorem cornerRotation_norm (x : CrossSpace) : ‖cornerRotation x‖=‖x‖ := by
  have h := cornerRotation_dist x 0
  have hz : cornerRotation 0=0 := by ext r; fin_cases r <;> norm_num [cornerRotation]
  simpa only [hz,dist_zero_right] using h

def cornerRotationHomeomorph : CrossSpace≃ₜCrossSpace where
  toFun := cornerRotation
  invFun := cornerInverse
  left_inv := cornerInverse_rotation
  right_inv := cornerRotation_inverse
  continuous_toFun := by
    unfold cornerRotation
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro r
    fin_cases r <;> dsimp <;> fun_prop
  continuous_invFun := by
    unfold cornerInverse
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro r
    fin_cases r <;> dsimp <;> fun_prop

def cardinalPoint (k : Fin 4) : CrossSpace :=
  WithLp.toLp 2 (![![1,0],![0,1],![-1,0],![0,-1]] k)

def squareCorner (k : Fin 4) : CrossSpace :=
  WithLp.toLp 2 (![![3,3],![-3,3],![-3,-3],![3,-3]] k)

theorem cardinalPoint_norm (k : Fin 4) : ‖cardinalPoint k‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  fin_cases k <;> norm_num [cardinalPoint]

theorem cornerRotation_cardinal_gauge (k : Fin 4) :
    crossGauge (cornerRotation (cardinalPoint k))=cornerCoefficient := by
  fin_cases k <;> norm_num [crossGauge,cornerRotation,cardinalPoint,
    abs_of_pos cornerCoefficient_pos,abs_neg]

def markedCrossMap (x : CrossSpace) : CrossSpace := roundToSquare (cornerRotation x)

/-- The four exact source cardinal/corner markings, including their order. -/
theorem markedCrossMap_cardinal (k : Fin 4) : markedCrossMap (cardinalPoint k)=squareCorner k := by
  unfold markedCrossMap roundToSquare
  rw [cornerRotation_norm,cardinalPoint_norm,cornerRotation_cardinal_gauge]
  ext r
  fin_cases k <;> fin_cases r <;> norm_num [cornerRotation,cardinalPoint,squareCorner,squareRadius] <;>
    field_simp [cornerCoefficient_pos.ne']

def roundCylinderRotation (q : UnitSpace) : UnitSpace :=
  joinCrossHeight (cornerRotation (crossCoordinates q)) (q 2)

def roundCylinderInverse (q : UnitSpace) : UnitSpace :=
  joinCrossHeight (cornerInverse (crossCoordinates q)) (q 2)

def roundCylinderRotationHomeomorph : UnitSpace≃ₜUnitSpace where
  toFun := roundCylinderRotation
  invFun := roundCylinderInverse
  left_inv q := by
    unfold roundCylinderInverse roundCylinderRotation
    rw [crossCoordinates_joinCrossHeight,cornerInverse_rotation]
    exact joinCrossHeight_crossCoordinates q
  right_inv q := by
    unfold roundCylinderInverse roundCylinderRotation
    rw [crossCoordinates_joinCrossHeight,cornerRotation_inverse]
    exact joinCrossHeight_crossCoordinates q
  continuous_toFun := by
    unfold roundCylinderRotation joinCrossHeight cornerRotation crossCoordinates
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro r
    fin_cases r <;> dsimp <;> fun_prop
  continuous_invFun := by
    unfold roundCylinderInverse joinCrossHeight cornerInverse crossCoordinates
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro r
    fin_cases r <;> dsimp <;> fun_prop

theorem roundCylinderRotation_mem_iff (q : UnitSpace) :
    q∈roundAnnulusCylinder ↔ roundCylinderRotation q∈roundAnnulusCylinder := by
  change (‖crossCoordinates q‖∈Icc (1/49 : ℝ) 1 ∧ q 2∈Icc (0 : ℝ) 1) ↔ _
  simp only [roundAnnulusCylinder,roundCylinderRotation,crossCoordinates_joinCrossHeight,
    roundCrossAnnulus,Set.mem_setOf_eq,cornerRotation_norm]
  rfl

theorem roundCylinderRotation_dist (q q' : UnitSpace) :
    dist (roundCylinderRotation q) (roundCylinderRotation q')=dist q q' := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq_cross_height,dist_sq_cross_height q q']
  simp only [roundCylinderRotation,crossCoordinates_joinCrossHeight,cornerRotation_dist]
  rfl

def roundAnnulusRotationHomeomorph : roundAnnulusCylinder≃ₜroundAnnulusCylinder :=
  roundCylinderRotationHomeomorph.subtype roundCylinderRotation_mem_iff

def markedStraightAnnulusHomeomorph : roundAnnulusCylinder≃ₜsquareAnnulusCylinder :=
  roundAnnulusRotationHomeomorph.trans straightAnnulusHomeomorph

def markedStraightAnnulusMap (q : UnitSpace) : UnitSpace := straightAnnulusMap (roundCylinderRotation q)

theorem markedStraightAnnulusMap_cardinal (k : Fin 4) (t : ℝ) :
    markedStraightAnnulusMap (joinCrossHeight (cardinalPoint k) t)=joinCrossHeight (squareCorner k) (7*t) := by
  unfold markedStraightAnnulusMap straightAnnulusMap roundCylinderRotation
  rw [crossCoordinates_joinCrossHeight,crossCoordinates_joinCrossHeight]
  change joinCrossHeight (markedCrossMap (cardinalPoint k)) (7*t)=_
  rw [markedCrossMap_cardinal]

theorem markedStraightAnnulusHomeomorph_bilipschitz (q q' : roundAnnulusCylinder) :
    dist (markedStraightAnnulusHomeomorph q) (markedStraightAnnulusHomeomorph q') ≤ 30000*dist q q' ∧
      dist q q' ≤ 30000*dist (markedStraightAnnulusHomeomorph q) (markedStraightAnnulusHomeomorph q') := by
  have h := straightAnnulusHomeomorph_bilipschitz (roundAnnulusRotationHomeomorph q)
    (roundAnnulusRotationHomeomorph q')
  change dist (straightAnnulusHomeomorph (roundAnnulusRotationHomeomorph q))
      (straightAnnulusHomeomorph (roundAnnulusRotationHomeomorph q')) ≤
      30000*dist (roundCylinderRotation q) (roundCylinderRotation q') ∧
    dist (roundCylinderRotation q) (roundCylinderRotation q') ≤ _ at h
  rw [roundCylinderRotation_dist] at h
  exact h

theorem markedStraightAnnulusMap_reflection (q : UnitSpace) :
    markedStraightAnnulusMap (roundHeightReflection q)=iBlockReflection (markedStraightAnnulusMap q) := by
  have hc : roundCylinderRotation (roundHeightReflection q)=roundHeightReflection (roundCylinderRotation q) := by
    unfold roundCylinderRotation roundHeightReflection
    have he : crossCoordinates (stripPoint (q 0) (q 1) (1-q 2))=crossCoordinates q := by
      ext r
      fin_cases r <;> rfl
    rw [he]
    ext r
    fin_cases r <;> rfl
  unfold markedStraightAnnulusMap
  rw [hc,straightAnnulusMap_reflection]

/-- The actual target is the literal rectangular annulus in Q_I,
with the open inner square removed and both closed radial boundaries retained. -/
theorem squareAnnulusCylinder_eq_source :
    squareAnnulusCylinder=iBlock\{q | crossGauge (crossCoordinates q)<(3/7 : ℝ)} := by
  ext q
  change (max |q 0| |q 1|∈Icc (3/7 : ℝ) 3 ∧ q 2∈Icc (0 : ℝ) 7) ↔
    (q 0∈Icc (-3 : ℝ) 3 ∧ q 1∈Icc (-3 : ℝ) 3 ∧ q 2∈Icc (0 : ℝ) 7) ∧
      ¬max |q 0| |q 1|<3/7
  constructor
  · rintro ⟨hcross,hz⟩
    have h0 : |q 0| ≤ 3 := (le_max_left _ _).trans hcross.2
    have h1 : |q 1| ≤ 3 := (le_max_right _ _).trans hcross.2
    exact ⟨⟨abs_le.mp h0,abs_le.mp h1,hz⟩,not_lt.mpr hcross.1⟩
  · rintro ⟨⟨h0,h1,hz⟩,hcross⟩
    exact ⟨⟨le_of_not_gt hcross,max_le (abs_le.mpr h0) (abs_le.mpr h1)⟩,hz⟩

theorem cornerRotation_smul (c : ℝ) (x : CrossSpace) : cornerRotation (c • x)=c • cornerRotation x := by
  ext r
  fin_cases r <;> norm_num [cornerRotation] <;> ring

/-- The four inner source markings go to the corresponding inner square corners. -/
theorem markedCrossMap_inner_cardinal (k : Fin 4) :
    markedCrossMap ((1/49 : ℝ) • cardinalPoint k)=(1/7 : ℝ) • squareCorner k := by
  have hg : crossGauge (cornerRotation ((1/49 : ℝ) • cardinalPoint k))=(1/49 : ℝ)*cornerCoefficient := by
    rw [cornerRotation_smul,crossGauge_smul,cornerRotation_cardinal_gauge]
    norm_num
  unfold markedCrossMap roundToSquare
  rw [cornerRotation_norm,norm_smul,cardinalPoint_norm,hg]
  norm_num
  ext r
  fin_cases k <;> fin_cases r <;> norm_num [cornerRotation,cardinalPoint,squareCorner,squareRadius] <;>
    field_simp [cornerCoefficient_pos.ne'] <;> ring

theorem markedStraightAnnulusMap_inner_cardinal (k : Fin 4) (t : ℝ) :
    markedStraightAnnulusMap (joinCrossHeight ((1/49 : ℝ) • cardinalPoint k) t)=
      joinCrossHeight ((1/7 : ℝ) • squareCorner k) (7*t) := by
  unfold markedStraightAnnulusMap straightAnnulusMap roundCylinderRotation
  rw [crossCoordinates_joinCrossHeight,crossCoordinates_joinCrossHeight]
  change joinCrossHeight (markedCrossMap ((1/49 : ℝ) • cardinalPoint k)) (7*t)=_
  rw [markedCrossMap_inner_cardinal]

end RicciVerification.Grushin.Wu
end
