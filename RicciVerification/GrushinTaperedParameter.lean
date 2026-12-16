module

public import RicciVerification.GrushinCollarRadialFormula

/-! Actual height-tapered self-homeomorphism of the source parameter cylinder.
It is the identity on both endcaps and on the lateral boundary, and agrees
with the prescribed small-radius contraction throughout1≤height≤48. Joint
continuity is proved from the explicit nonsingular radial formula. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

def collarTaperWeight (t : ℝ) : ℝ := min 1 (min t (49-t))
def collarTaperTarget (ε t : ℝ) : ℝ := collarInnerRadius-(collarInnerRadius-ε)*collarTaperWeight t

theorem continuous_collarTaperTarget (ε : ℝ) : Continuous (collarTaperTarget ε) := by
  unfold collarTaperTarget collarTaperWeight
  fun_prop

theorem collarTaperWeight_bounds {t : ℝ} (ht : t∈Icc (0 : ℝ) 49) :
    0 ≤ collarTaperWeight t ∧ collarTaperWeight t ≤ 1 :=
  ⟨le_min (by norm_num) (le_min ht.1 (by linarith [ht.2])),min_le_left _ _⟩

theorem collarTaperTarget_bounds {ε t : ℝ} (hεi : ε ≤ collarInnerRadius) (ht : t∈Icc (0 : ℝ) 49) :
    ε ≤ collarTaperTarget ε t ∧ collarTaperTarget ε t ≤ collarInnerRadius := by
  have hw := collarTaperWeight_bounds ht
  dsimp only [collarTaperTarget]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hεi) hw.1,
    mul_nonneg (sub_nonneg.mpr hεi) (sub_nonneg.mpr hw.2)]

@[simp] theorem collarTaperTarget_zero (ε : ℝ) : collarTaperTarget ε 0=collarInnerRadius := by
  norm_num [collarTaperTarget,collarTaperWeight]
@[simp] theorem collarTaperTarget_top (ε : ℝ) : collarTaperTarget ε 49=collarInnerRadius := by
  norm_num [collarTaperTarget,collarTaperWeight]

theorem collarTaperTarget_middle {ε t : ℝ} (ht0 : 1 ≤ t) (ht1 : t ≤ 48) :
    collarTaperTarget ε t=ε := by
  have hw : collarTaperWeight t=1 := min_eq_left (le_min ht0 (by linarith))
  rw [collarTaperTarget,hw]
  ring

theorem CollarSqueezeData.eq_of_parameters {d e : CollarSqueezeData}
    (ht : d.target=e.target) (hi : d.inner=e.inner) (ho : d.outer=e.outer) : d=e := by
  cases d
  cases e
  cases ht
  cases hi
  cases ho
  rfl

variable {ε : ℝ} (hε : 0 < ε) (hεi : ε ≤ collarInnerRadius)

def taperedSqueezeData (q : parameterCylinder) : CollarSqueezeData :=
  physicalSqueezeData (collarTaperTarget ε ((q : UnitSpace) 2))
    (hε.trans_le (collarTaperTarget_bounds hεi q.property.2.2).1)
    (collarTaperTarget_bounds hεi q.property.2.2).2

theorem taperedSqueezeData_eq_of_height {q q' : parameterCylinder}
    (hq : (q : UnitSpace) 2=(q' : UnitSpace) 2) :
    taperedSqueezeData hε hεi q=taperedSqueezeData hε hεi q' := by
  apply CollarSqueezeData.eq_of_parameters
  · change collarTaperTarget ε ((q : UnitSpace) 2)=collarTaperTarget ε ((q' : UnitSpace) 2)
    rw [hq]
  · rfl
  · rfl

def taperedParameterMap (q : parameterCylinder) : UnitSpace :=
  (taperedSqueezeData hε hεi q).coordinateHomeomorph q

@[simp] theorem taperedParameterMap_height (q : parameterCylinder) :
    taperedParameterMap hε hεi q 2=(q : UnitSpace) 2 :=
  (taperedSqueezeData hε hεi q).coordinateHomeomorph_height q

theorem continuous_taperedParameterMap : Continuous (taperedParameterMap hε hεi) := by
  let D := taperedSqueezeData hε hεi
  have htarget : Continuous (fun q : parameterCylinder => collarTaperTarget ε ((q : UnitSpace) 2)) :=
    (continuous_collarTaperTarget ε).comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val)
  have ha : Continuous (fun q => (D q).a) := htarget.div_const collarInnerRadius
  have hb : Continuous (fun q => (D q).b) :=
    (continuous_const.sub htarget).div_const ((3/7 : ℝ)-collarInnerRadius)
  have hi : Continuous (fun q => (D q).inner) := continuous_const
  have ho : Continuous (fun q => (D q).outer) := continuous_const
  have hfamily := CollarSqueezeData.continuous_radial_family (E:=CollarCross) D ha hb hi ho
  have hrad := hfamily.comp (continuous_id.prodMk (continuous_collarCross.comp continuous_subtype_val))
  change Continuous (fun q : parameterCylinder => collarJoin ((D q).radialHomeomorph (collarCross q)) ((q : UnitSpace) 2))
  exact continuous_collarJoin.comp (hrad.prodMk
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val))

theorem taperedParameterMap_mem (q : parameterCylinder) : taperedParameterMap hε hεi q∈parameterCylinder :=
  ((taperedSqueezeData hε hεi q).coordinate_mem_cylinder_iff rfl q).mp q.property

def taperedParameterTargetMap : C(parameterCylinder,parameterCylinder) :=
  ⟨fun q => ⟨taperedParameterMap hε hεi q,taperedParameterMap_mem hε hεi q⟩,
    (continuous_taperedParameterMap hε hεi).subtype_mk _⟩

theorem taperedParameterTargetMap_bijective : Function.Bijective (taperedParameterTargetMap hε hεi) := by
  constructor
  · intro q q' he
    have hv := congrArg Subtype.val he
    have hh := congrArg (fun x : UnitSpace => x 2) hv
    change taperedParameterMap hε hεi q 2=taperedParameterMap hε hεi q' 2 at hh
    rw [taperedParameterMap_height,taperedParameterMap_height] at hh
    have hd := taperedSqueezeData_eq_of_height hε hεi hh
    change (taperedSqueezeData hε hεi q).coordinateHomeomorph q=
      (taperedSqueezeData hε hεi q').coordinateHomeomorph q' at hv
    rw [←hd] at hv
    exact Subtype.ext ((taperedSqueezeData hε hεi q).coordinateHomeomorph.injective hv)
  · intro y
    let d := taperedSqueezeData hε hεi y
    let x := d.coordinateHomeomorph.symm (y : UnitSpace)
    have hx : x∈parameterCylinder := (d.coordinate_mem_cylinder_iff rfl x).mpr (by
      simpa only [x,Homeomorph.apply_symm_apply] using y.property)
    let q : parameterCylinder := ⟨x,hx⟩
    have hh : (q : UnitSpace) 2=(y : UnitSpace) 2 := by
      have h := d.coordinateHomeomorph_height x
      rw [show d.coordinateHomeomorph x=(y : UnitSpace) from d.coordinateHomeomorph.apply_symm_apply y] at h
      exact h.symm
    have hd := taperedSqueezeData_eq_of_height hε hεi hh
    refine ⟨q,Subtype.ext ?_⟩
    change (taperedSqueezeData hε hεi q).coordinateHomeomorph q=(y : UnitSpace)
    rw [hd]
    exact d.coordinateHomeomorph.apply_symm_apply y

/-- Genuine compact-cylinder homeomorphism with identity endcaps. -/
def taperedParameterHomeomorph : parameterCylinder≃ₜparameterCylinder := by
  letI : CompactSpace parameterCylinder := isCompact_iff_compactSpace.mp parameterCylinder_isCompact
  exact IsHomeomorph.homeomorph (taperedParameterTargetMap hε hεi)
    (isHomeomorph_iff_continuous_bijective.mpr
      ⟨(taperedParameterTargetMap hε hεi).continuous,taperedParameterTargetMap_bijective hε hεi⟩)

theorem taperedParameterHomeomorph_apply (q : parameterCylinder) :
    (taperedParameterHomeomorph hε hεi q : UnitSpace)=taperedParameterMap hε hεi q := rfl

theorem taperedParameterMap_fix_lateral {q : parameterCylinder} (hq : (3/7 : ℝ) ≤ ‖collarCross q‖) :
    taperedParameterMap hε hεi q=(q : UnitSpace) :=
  (taperedSqueezeData hε hεi q).coordinateHomeomorph_eq_self hq

theorem taperedParameterMap_fix_endcaps {q : parameterCylinder}
    (hq : (q : UnitSpace) 2=0 ∨ (q : UnitSpace) 2=49) :
    taperedParameterMap hε hεi q=(q : UnitSpace) := by
  let d := taperedSqueezeData hε hεi q
  have he : d.target=d.inner := by
    change collarTaperTarget ε ((q : UnitSpace) 2)=collarInnerRadius
    rcases hq with hq | hq <;> rw [hq] <;> simp
  change collarJoin (d.radialHomeomorph (collarCross q)) ((q : UnitSpace) 2)=(q : UnitSpace)
  rw [d.radialHomeomorph_eq_self_of_target_eq he,collarJoin_cross]

theorem taperedParameterMap_middle {q : parameterCylinder}
    (hq0 : 1 ≤ (q : UnitSpace) 2) (hq1 : (q : UnitSpace) 2 ≤ 48) :
    taperedParameterMap hε hεi q=(physicalSqueezeData ε hε hεi).coordinateHomeomorph q := by
  have he : taperedSqueezeData hε hεi q=physicalSqueezeData ε hε hεi := by
    apply CollarSqueezeData.eq_of_parameters
    · exact collarTaperTarget_middle hq0 hq1
    · rfl
    · rfl
  exact congrArg (fun d : CollarSqueezeData => d.coordinateHomeomorph (q : UnitSpace)) he

end RicciVerification.Grushin.Wu
end
