module

public import RicciVerification.GrushinCollarCoordinates

/-! Genuine contractions of the original physical I/L cores inside their
explicit enlarged tube charts. The original core is recognized exactly by
its true whole-core map, and its image is proved equal to the thinner tube.
These are local whole-core self-homeomorphisms; an ambient extension across
the entire parent-minus-core complement is not asserted here. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

def collarInnerRadius : ℝ := 72/175

def physicalSqueezeData (ε : ℝ) (hε : 0 < ε) (hεi : ε ≤ collarInnerRadius) : CollarSqueezeData where
  target := ε
  inner := collarInnerRadius
  outer := 3/7
  target_pos := hε
  target_le_inner := hεi
  inner_lt_outer := by norm_num [collarInnerRadius]

theorem mem_parameterCylinder_iff_collarNorm (q : UnitSpace) :
    q∈parameterCylinder ↔ ‖collarCross q‖ ≤ (3/7 : ℝ) ∧ q 2∈Icc (0 : ℝ) 49 := by
  rw [collarCross_norm_le_iff (by norm_num : (0:ℝ) ≤ 3/7)]
  simp only [parameterCylinder,Set.mem_setOf_eq,neg_div,and_assoc]

theorem collarStretch_mem_cylinder_iff (q : parameterCylinder) :
    collarStretch (q : UnitSpace)∈parameterCylinder ↔ ‖collarCross q‖ ≤ collarInnerRadius := by
  rw [collarCross_norm_le_iff (by norm_num [collarInnerRadius] : 0 ≤ collarInnerRadius)]
  change ((25/24)*(q : UnitSpace) 0∈Icc (-3/7 : ℝ) (3/7) ∧
    (25/24)*(q : UnitSpace) 1∈Icc (-3/7 : ℝ) (3/7) ∧
    (q : UnitSpace) 2∈Icc (0 : ℝ) 49) ↔ _
  dsimp only [collarInnerRadius]
  constructor
  · rintro ⟨h0,h1,h2⟩
    exact ⟨⟨by linarith [h0.1],by linarith [h0.2]⟩,
      ⟨by linarith [h1.1],by linarith [h1.2]⟩⟩
  · rintro ⟨h0,h1⟩
    exact ⟨⟨by linarith [h0.1],by linarith [h0.2]⟩,
      ⟨by linarith [h1.1],by linarith [h1.2]⟩,q.property.2.2⟩

namespace CollarSqueezeData
variable (d : CollarSqueezeData)

theorem coordinate_mem_cylinder_iff (ho : d.outer=3/7) (q : UnitSpace) :
    q∈parameterCylinder ↔ d.coordinateHomeomorph q∈parameterCylinder := by
  rw [mem_parameterCylinder_iff_collarNorm,mem_parameterCylinder_iff_collarNorm,
    coordinateHomeomorph_cross,coordinateHomeomorph_height,←ho,radialHomeomorph_outer_ball_iff]

def parameterHomeomorph (ho : d.outer=3/7) : parameterCylinder≃ₜparameterCylinder :=
  d.coordinateHomeomorph.subtype (d.coordinate_mem_cylinder_iff ho)

end CollarSqueezeData

variable {ε : ℝ} (hε : 0 < ε) (hεi : ε ≤ collarInnerRadius)

def iPhysicalSqueeze : iCollarCore≃ₜiCollarCore :=
  iCollarCoreHomeomorph.symm.trans
    (((physicalSqueezeData ε hε hεi).parameterHomeomorph rfl).trans iCollarCoreHomeomorph)
def lPhysicalSqueeze : lCollarCore≃ₜlCollarCore :=
  lCollarCoreHomeomorph.symm.trans
    (((physicalSqueezeData ε hε hεi).parameterHomeomorph rfl).trans lCollarCoreHomeomorph)

def iThinPhysicalCore (ε : ℝ) : Set iCollarCore :=
  {y | ‖collarCross (iCollarCoreHomeomorph.symm y)‖ ≤ ε}
def lThinPhysicalCore (ε : ℝ) : Set lCollarCore :=
  {y | ‖collarCross (lCollarCoreHomeomorph.symm y)‖ ≤ ε}

theorem iPhysicalSqueeze_thin_iff (y : iCollarCore) :
    iPhysicalSqueeze hε hεi y∈iThinPhysicalCore ε ↔ (y : UnitSpace)∈iThickCore := by
  let d := physicalSqueezeData ε hε hεi
  have horiginal : (y : UnitSpace)∈iThickCore ↔
      ‖collarCross (iCollarCoreHomeomorph.symm y)‖ ≤ collarInnerRadius := by
    have h := (iCollarCoreHomeomorph_mem_original_iff (iCollarCoreHomeomorph.symm y)).trans
      (collarStretch_mem_cylinder_iff (iCollarCoreHomeomorph.symm y))
    simpa only [Homeomorph.apply_symm_apply] using h
  change ‖collarCross (iCollarCoreHomeomorph.symm
    (iCollarCoreHomeomorph ((d.parameterHomeomorph rfl) (iCollarCoreHomeomorph.symm y))))‖ ≤ ε ↔ _
  rw [Homeomorph.symm_apply_apply]
  change ‖collarCross (d.coordinateHomeomorph (iCollarCoreHomeomorph.symm y))‖ ≤ d.target ↔ _
  rw [CollarSqueezeData.coordinateHomeomorph_cross,CollarSqueezeData.radialHomeomorph_inner_ball_iff]
  exact horiginal.symm

theorem lPhysicalSqueeze_thin_iff (y : lCollarCore) :
    lPhysicalSqueeze hε hεi y∈lThinPhysicalCore ε ↔ (y : UnitSpace)∈lThickCore := by
  let d := physicalSqueezeData ε hε hεi
  have horiginal : (y : UnitSpace)∈lThickCore ↔
      ‖collarCross (lCollarCoreHomeomorph.symm y)‖ ≤ collarInnerRadius := by
    have h := (lCollarCoreHomeomorph_mem_original_iff (lCollarCoreHomeomorph.symm y)).trans
      (collarStretch_mem_cylinder_iff (lCollarCoreHomeomorph.symm y))
    simpa only [Homeomorph.apply_symm_apply] using h
  change ‖collarCross (lCollarCoreHomeomorph.symm
    (lCollarCoreHomeomorph ((d.parameterHomeomorph rfl) (lCollarCoreHomeomorph.symm y))))‖ ≤ ε ↔ _
  rw [Homeomorph.symm_apply_apply]
  change ‖collarCross (d.coordinateHomeomorph (lCollarCoreHomeomorph.symm y))‖ ≤ d.target ↔ _
  rw [CollarSqueezeData.coordinateHomeomorph_cross,CollarSqueezeData.radialHomeomorph_inner_ball_iff]
  exact horiginal.symm

/-- The entire actual original physical core is mapped onto the thinner tube. -/
theorem iPhysicalSqueeze_image_original :
    iPhysicalSqueeze hε hεi '' {y : iCollarCore | (y : UnitSpace)∈iThickCore}=iThinPhysicalCore ε := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (iPhysicalSqueeze_thin_iff hε hεi y).mpr hy
  · intro hz
    refine ⟨(iPhysicalSqueeze hε hεi).symm z,?_,Homeomorph.apply_symm_apply _ z⟩
    apply (iPhysicalSqueeze_thin_iff hε hεi _).mp
    simpa only [Homeomorph.apply_symm_apply] using hz

theorem lPhysicalSqueeze_image_original :
    lPhysicalSqueeze hε hεi '' {y : lCollarCore | (y : UnitSpace)∈lThickCore}=lThinPhysicalCore ε := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (lPhysicalSqueeze_thin_iff hε hεi y).mpr hy
  · intro hz
    refine ⟨(lPhysicalSqueeze hε hεi).symm z,?_,Homeomorph.apply_symm_apply _ z⟩
    apply (lPhysicalSqueeze_thin_iff hε hεi _).mp
    simpa only [Homeomorph.apply_symm_apply] using hz

private theorem conjugate_metric_bound {T : Set UnitSpace} (H : parameterCylinder≃ₜT)
    (hH : ∀ q q',dist (H q) (H q') ≤ 40*dist q q')
    (hHinv : ∀ x y,dist (H.symm x) (H.symm y) ≤ 24576*dist x y)
    (P : parameterCylinder≃ₜparameterCylinder) {K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ q q',dist (P q) (P q') ≤ K*dist q q') (x y : T) :
    dist (H (P (H.symm x))) (H (P (H.symm y))) ≤ (40*K*24576)*dist x y := by
  calc
    _ ≤ 40*dist (P (H.symm x)) (P (H.symm y)) := hH _ _
    _ ≤ 40*(K*dist (H.symm x) (H.symm y)) := mul_le_mul_of_nonneg_left (hP _ _) (by norm_num)
    _ ≤ 40*(K*(24576*dist x y)) := by gcongr; exact hHinv _ _
    _ = _ := by ring

theorem iPhysicalSqueeze_dist_le (x y : iCollarCore) :
    dist (iPhysicalSqueeze hε hεi x) (iPhysicalSqueeze hε hεi y) ≤
      (40*(physicalSqueezeData ε hε hεi).coordinateForward*24576)*dist x y := by
  apply conjugate_metric_bound iCollarCoreHomeomorph iCollarCore_forward_bound iCollarCore_inverse_bound
    ((physicalSqueezeData ε hε hεi).parameterHomeomorph rfl)
  · dsimp [CollarSqueezeData.coordinateForward]
    positivity
  · intro q q'
    exact (physicalSqueezeData ε hε hεi).coordinateHomeomorph_dist_le q q'

theorem lPhysicalSqueeze_dist_le (x y : lCollarCore) :
    dist (lPhysicalSqueeze hε hεi x) (lPhysicalSqueeze hε hεi y) ≤
      (40*(physicalSqueezeData ε hε hεi).coordinateForward*24576)*dist x y := by
  apply conjugate_metric_bound lCollarCoreHomeomorph lCollarCore_forward_bound lCollarCore_inverse_bound
    ((physicalSqueezeData ε hε hεi).parameterHomeomorph rfl)
  · dsimp [CollarSqueezeData.coordinateForward]
    positivity
  · intro q q'
    exact (physicalSqueezeData ε hε hεi).coordinateHomeomorph_dist_le q q'

theorem iPhysicalSqueeze_symm_dist_le (x y : iCollarCore) :
    dist ((iPhysicalSqueeze hε hεi).symm x) ((iPhysicalSqueeze hε hεi).symm y) ≤
      (40*(physicalSqueezeData ε hε hεi).coordinateInverse*24576)*dist x y := by
  apply conjugate_metric_bound iCollarCoreHomeomorph iCollarCore_forward_bound iCollarCore_inverse_bound
    ((physicalSqueezeData ε hε hεi).parameterHomeomorph rfl).symm
  · dsimp [CollarSqueezeData.coordinateInverse]
    positivity
  · intro q q'
    exact (physicalSqueezeData ε hε hεi).coordinateHomeomorph_symm_dist_le q q'

theorem lPhysicalSqueeze_symm_dist_le (x y : lCollarCore) :
    dist ((lPhysicalSqueeze hε hεi).symm x) ((lPhysicalSqueeze hε hεi).symm y) ≤
      (40*(physicalSqueezeData ε hε hεi).coordinateInverse*24576)*dist x y := by
  apply conjugate_metric_bound lCollarCoreHomeomorph lCollarCore_forward_bound lCollarCore_inverse_bound
    ((physicalSqueezeData ε hε hεi).parameterHomeomorph rfl).symm
  · dsimp [CollarSqueezeData.coordinateInverse]
    positivity
  · intro q q'
    exact (physicalSqueezeData ε hε hεi).coordinateHomeomorph_symm_dist_le q q'

end RicciVerification.Grushin.Wu
end
