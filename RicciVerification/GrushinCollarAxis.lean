module

public import RicciVerification.GrushinAmbientContractionBounds

/-! Actual physical axes and quantitative proximity of the genuine thin cores.
All distances are Euclidean in the literal source three-space. The radial
ambient contractions fix the entire actual chart axis pointwise. These local
facts do not assert a global physical-complement straightening theorem. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

abbrev CollarHeight := Icc (0 : ℝ) 49

def collarAxisParameter (t : CollarHeight) : parameterCylinder :=
  ⟨collarJoin 0 t,by
    refine ⟨?_,?_,t.property⟩ <;> change (0 : ℝ)∈Icc (-3/7 : ℝ) (3/7) <;> norm_num⟩

@[simp] theorem collarAxisParameter_cross (t : CollarHeight) :
    collarCross (collarAxisParameter t)=0 := collarCross_join _ _
@[simp] theorem collarAxisParameter_height (t : CollarHeight) :
    (collarAxisParameter t : UnitSpace) 2=(t : ℝ) := rfl

theorem continuous_collarAxisParameter : Continuous collarAxisParameter := by
  apply Continuous.subtype_mk
  exact continuous_collarJoin.comp (continuous_const.prodMk continuous_subtypeVal)

def collarAxisProjection (q : parameterCylinder) : parameterCylinder :=
  collarAxisParameter ⟨(q : UnitSpace) 2,q.property.2.2⟩

theorem collarAxisProjection_dist (q : parameterCylinder) :
    dist q (collarAxisProjection q) ≤ 2*‖collarCross q‖ := by
  have h := collarJoin_dist_le (collarCross q) 0 ((q : UnitSpace) 2) ((q : UnitSpace) 2)
  change dist (q : UnitSpace) (collarJoin 0 ((q : UnitSpace) 2)) ≤ 2*‖collarCross q‖
  simpa only [collarJoin_cross,sub_self,abs_zero,add_zero,dist_zero_right] using h

namespace CollarSqueezeData

theorem radialHomeomorph_zero (d : CollarSqueezeData) : d.radialHomeomorph (0 : CollarCross)=0 := by
  rw [d.radialHomeomorph_apply]
  simp

theorem coordinateHomeomorph_axis (d : CollarSqueezeData) (t : CollarHeight) :
    d.coordinateHomeomorph (collarAxisParameter t : UnitSpace)=(collarAxisParameter t : UnitSpace) := by
  change collarJoin (d.radialHomeomorph (collarCross (collarAxisParameter t))) (t : ℝ)=_
  rw [collarAxisParameter_cross,d.radialHomeomorph_zero]
  rfl

end CollarSqueezeData

def iPhysicalAxis (t : CollarHeight) : UnitSpace := iCollarCoreHomeomorph (collarAxisParameter t)
def lPhysicalAxis (t : CollarHeight) : UnitSpace := lCollarCoreHomeomorph (collarAxisParameter t)

theorem continuous_iPhysicalAxis : Continuous iPhysicalAxis :=
  continuous_subtypeVal.comp (iCollarCoreHomeomorph.continuous.comp continuous_collarAxisParameter)
theorem continuous_lPhysicalAxis : Continuous lPhysicalAxis :=
  continuous_subtypeVal.comp (lCollarCoreHomeomorph.continuous.comp continuous_collarAxisParameter)

theorem iPhysicalAxis_dist_bounds (s t : CollarHeight) :
    dist (iPhysicalAxis s) (iPhysicalAxis t) ≤ 80*dist s t ∧
      dist s t ≤ 24576*dist (iPhysicalAxis s) (iPhysicalAxis t) := by
  have hf := iCollarCore_forward_bound (collarAxisParameter s) (collarAxisParameter t)
  have hj := collarJoin_dist_le (0 : CollarCross) 0 (s : ℝ) (t : ℝ)
  have hi := iCollarCore_inverse_bound (iCollarCoreHomeomorph (collarAxisParameter s))
    (iCollarCoreHomeomorph (collarAxisParameter t))
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at hi
  have hc := coordinate_abs_sub_le_dist (collarAxisParameter s) (collarAxisParameter t) 2
  simp only [dist_self,mul_zero,zero_add,←Real.dist_eq] at hj
  change dist (collarAxisParameter s) (collarAxisParameter t) ≤ dist s t at hj
  change dist (iPhysicalAxis s) (iPhysicalAxis t) ≤ 40*dist (collarAxisParameter s) (collarAxisParameter t) at hf
  change dist s t ≤ dist (collarAxisParameter s) (collarAxisParameter t) at hc
  change dist (collarAxisParameter s) (collarAxisParameter t) ≤ 24576*dist (iPhysicalAxis s) (iPhysicalAxis t) at hi
  constructor <;> nlinarith [dist_nonneg (x:=s) (y:=t)]

theorem lPhysicalAxis_dist_bounds (s t : CollarHeight) :
    dist (lPhysicalAxis s) (lPhysicalAxis t) ≤ 80*dist s t ∧
      dist s t ≤ 24576*dist (lPhysicalAxis s) (lPhysicalAxis t) := by
  have hf := lCollarCore_forward_bound (collarAxisParameter s) (collarAxisParameter t)
  have hj := collarJoin_dist_le (0 : CollarCross) 0 (s : ℝ) (t : ℝ)
  have hi := lCollarCore_inverse_bound (lCollarCoreHomeomorph (collarAxisParameter s))
    (lCollarCoreHomeomorph (collarAxisParameter t))
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at hi
  have hc := coordinate_abs_sub_le_dist (collarAxisParameter s) (collarAxisParameter t) 2
  simp only [dist_self,mul_zero,zero_add,←Real.dist_eq] at hj
  change dist (collarAxisParameter s) (collarAxisParameter t) ≤ dist s t at hj
  change dist (lPhysicalAxis s) (lPhysicalAxis t) ≤ 40*dist (collarAxisParameter s) (collarAxisParameter t) at hf
  change dist s t ≤ dist (collarAxisParameter s) (collarAxisParameter t) at hc
  change dist (collarAxisParameter s) (collarAxisParameter t) ≤ 24576*dist (lPhysicalAxis s) (lPhysicalAxis t) at hi
  constructor <;> nlinarith [dist_nonneg (x:=s) (y:=t)]

theorem iCollarCore_distance_to_axis (q : iCollarCore) :
    dist (q : UnitSpace) (iPhysicalAxis ⟨(iCollarCoreHomeomorph.symm q : UnitSpace) 2,
      (iCollarCoreHomeomorph.symm q).property.2.2⟩) ≤
        80*‖collarCross (iCollarCoreHomeomorph.symm q)‖ := by
  have h := iCollarCore_forward_bound (iCollarCoreHomeomorph.symm q)
    (collarAxisProjection (iCollarCoreHomeomorph.symm q))
  rw [Homeomorph.apply_symm_apply] at h
  have hp := collarAxisProjection_dist (iCollarCoreHomeomorph.symm q)
  exact h.trans (by nlinarith)

theorem lCollarCore_distance_to_axis (q : lCollarCore) :
    dist (q : UnitSpace) (lPhysicalAxis ⟨(lCollarCoreHomeomorph.symm q : UnitSpace) 2,
      (lCollarCoreHomeomorph.symm q).property.2.2⟩) ≤
        80*‖collarCross (lCollarCoreHomeomorph.symm q)‖ := by
  have h := lCollarCore_forward_bound (lCollarCoreHomeomorph.symm q)
    (collarAxisProjection (lCollarCoreHomeomorph.symm q))
  rw [Homeomorph.apply_symm_apply] at h
  have hp := collarAxisProjection_dist (lCollarCoreHomeomorph.symm q)
  exact h.trans (by nlinarith)

theorem iThinPhysicalCore_distance_to_axis {ε : ℝ} (q : iCollarCore) (hq : q∈iThinPhysicalCore ε) :
    ∃t : CollarHeight,dist (q : UnitSpace) (iPhysicalAxis t) ≤ 80*ε := by
  refine ⟨⟨(iCollarCoreHomeomorph.symm q : UnitSpace) 2,(iCollarCoreHomeomorph.symm q).property.2.2⟩,?_⟩
  exact (iCollarCore_distance_to_axis q).trans (mul_le_mul_of_nonneg_left hq (by norm_num))

theorem lThinPhysicalCore_distance_to_axis {ε : ℝ} (q : lCollarCore) (hq : q∈lThinPhysicalCore ε) :
    ∃t : CollarHeight,dist (q : UnitSpace) (lPhysicalAxis t) ≤ 80*ε := by
  refine ⟨⟨(lCollarCoreHomeomorph.symm q : UnitSpace) 2,(lCollarCoreHomeomorph.symm q).property.2.2⟩,?_⟩
  exact (lCollarCore_distance_to_axis q).trans (mul_le_mul_of_nonneg_left hq (by norm_num))

variable {ε : ℝ} (hε : 0 < ε) (hεi : ε ≤ collarInnerRadius)

theorem taperedParameterHomeomorph_axis (t : CollarHeight) :
    taperedParameterHomeomorph hε hεi (collarAxisParameter t)=collarAxisParameter t := by
  apply Subtype.ext
  change (taperedSqueezeData hε hεi (collarAxisParameter t)).coordinateHomeomorph (collarAxisParameter t : UnitSpace)=_
  exact CollarSqueezeData.coordinateHomeomorph_axis _ t

theorem iTaperedPhysicalAmbient_axis (t : CollarHeight) :
    iTaperedPhysicalAmbient hε hεi (iPhysicalAxis t)=iPhysicalAxis t := by
  change iTaperedPhysicalAmbient hε hεi (iCollarCoreHomeomorph (collarAxisParameter t) : UnitSpace)=_
  rw [iTaperedPhysicalAmbient_apply_on_core]
  change (iCollarCoreHomeomorph (taperedParameterHomeomorph hε hεi
    (iCollarCoreHomeomorph.symm (iCollarCoreHomeomorph (collarAxisParameter t)))) : UnitSpace)=_
  rw [Homeomorph.symm_apply_apply,taperedParameterHomeomorph_axis,show
    (iCollarCoreHomeomorph (collarAxisParameter t) : UnitSpace)=iPhysicalAxis t from rfl]

theorem lTaperedPhysicalAmbient_axis (t : CollarHeight) :
    lTaperedPhysicalAmbient hε hεi (lPhysicalAxis t)=lPhysicalAxis t := by
  change lTaperedPhysicalAmbient hε hεi (lCollarCoreHomeomorph (collarAxisParameter t) : UnitSpace)=_
  rw [lTaperedPhysicalAmbient_apply_on_core]
  change (lCollarCoreHomeomorph (taperedParameterHomeomorph hε hεi
    (lCollarCoreHomeomorph.symm (lCollarCoreHomeomorph (collarAxisParameter t)))) : UnitSpace)=_
  rw [Homeomorph.symm_apply_apply,taperedParameterHomeomorph_axis,show
    (lCollarCoreHomeomorph (collarAxisParameter t) : UnitSpace)=lPhysicalAxis t from rfl]

end RicciVerification.Grushin.Wu
end
