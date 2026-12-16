module

public import RicciVerification.GrushinTaperedPhysical
public import RicciVerification.GrushinTaperWidthHeight

/-! Pointwise evaluation of the ACTUAL ambient tapered contraction on the
ORIGINAL tube. The original tube is recognized in the actual wider chart
by unstretch24/25; the inner radial map is proved linear there, and stretch
25/24 restores the original labels. Both real height and original parameter
time are retained. No image surjectivity or shell is assumed from this leaf. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem CollarSqueezeData.radialHomeomorph_of_norm_le_inner (d : CollarSqueezeData)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (hx : ‖x‖≤d.inner) :
    d.radialHomeomorph x=d.a • x := by
  by_cases hx0 : x=0
  · subst x
    rw [d.radialHomeomorph_apply]
    simp
  · rw [d.radialHomeomorph_apply,d.profile_of_le_inner (norm_nonneg x) hx,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx0)]

 def iOriginalTaperScale (ε t : ℝ) : ℝ := collarTaperTarget ε t/collarInnerRadius

 theorem iOriginalTaperScale_bounds {ε t : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius)
    (ht : t∈Icc (0 : ℝ) 49) : 0< iOriginalTaperScale ε t ∧ iOriginalTaperScale ε t≤1 := by
  have hw := collarTaperTarget_bounds hεi ht
  have hc : 0<collarInnerRadius := by norm_num [collarInnerRadius]
  exact ⟨div_pos (hε.trans_le hw.1) hc,(div_le_one hc).2 hw.2⟩

 theorem iOriginalTaperScale_sourceWidth (ε t : ℝ) :
    iOriginalTaperScale ε t*(3/7)=iTaperedSourceWidth ((25/24)*ε) t := by
  rw [iTaperedSourceWidth_collar_target]
  unfold iOriginalTaperScale collarInnerRadius
  ring

 def iOriginalTaperedParameter {ε : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius)
    (q : parameterCylinder) : parameterCylinder := by
  let A := iOriginalTaperScale ε ((q : UnitSpace) 2)
  have hA := iOriginalTaperScale_bounds hε hεi q.property.2.2
  have htrans (x : ℝ) (hx : x∈Icc (-3/7 : ℝ) (3/7)) : A*x∈Icc (-3/7 : ℝ) (3/7) := by
    have hb : |x|≤3/7 := abs_le.mpr ⟨by linarith only [hx.1],hx.2⟩
    have hp := mul_le_mul_of_nonneg_left hb hA.1.le
    have he : |A*x|≤3/7 := by
      rw [abs_mul,abs_of_pos hA.1]
      nlinarith only [hp,hA.2]
    exact ⟨by linarith only [(abs_le.mp he).1],(abs_le.mp he).2⟩
  exact ⟨stripPoint (A*(q : UnitSpace) 0) (A*(q : UnitSpace) 1) ((q : UnitSpace) 2),
    htrans _ q.property.1,htrans _ q.property.2.1,q.property.2.2⟩

 theorem iOriginalTaperedParameter_height {ε : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius)
    (q : parameterCylinder) : (iOriginalTaperedParameter hε hεi q : UnitSpace) 2=(q : UnitSpace) 2 := rfl

 theorem iOriginalTaperedParameter_label_bounds {ε : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius)
    (q : parameterCylinder) :
    |(iOriginalTaperedParameter hε hεi q : UnitSpace) 0|≤ iTaperedSourceWidth ((25/24)*ε) ((q : UnitSpace) 2) ∧
      |(iOriginalTaperedParameter hε hεi q : UnitSpace) 1|≤ iTaperedSourceWidth ((25/24)*ε) ((q : UnitSpace) 2) := by
  have hA := iOriginalTaperScale_bounds hε hεi q.property.2.2
  have hbound (x : ℝ) (hx : x∈Icc (-3/7 : ℝ) (3/7)) :
      |iOriginalTaperScale ε ((q : UnitSpace) 2)*x|≤ iTaperedSourceWidth ((25/24)*ε) ((q : UnitSpace) 2) := by
    rw [abs_mul,abs_of_pos hA.1,←iOriginalTaperScale_sourceWidth]
    apply mul_le_mul_of_nonneg_left _ hA.1.le
    exact abs_le.mpr ⟨by linarith only [hx.1],hx.2⟩
  exact ⟨hbound _ q.property.1,hbound _ q.property.2.1⟩

 theorem taperedParameterHomeomorph_unstretch_original {ε : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius)
    (q : parameterCylinder) :
    taperedParameterHomeomorph hε hεi ⟨collarUnstretch q,collarUnstretch_mem_cylinder q.property⟩=
      ⟨collarUnstretch (iOriginalTaperedParameter hε hεi q),
        collarUnstretch_mem_cylinder (iOriginalTaperedParameter hε hεi q).property⟩ := by
  let p : parameterCylinder := ⟨collarUnstretch q,collarUnstretch_mem_cylinder q.property⟩
  let d := taperedSqueezeData hε hεi p
  have hs : collarStretch (p : UnitSpace)=(q : UnitSpace) := collarStretchHomeomorph.apply_symm_apply q
  have hi : ‖collarCross (p : UnitSpace)‖≤d.inner :=
    (collarStretch_mem_cylinder_iff p).1 (by rw [hs];exact q.property)
  have ha : d.a=iOriginalTaperScale ε ((q : UnitSpace) 2) := rfl
  apply Subtype.ext
  change collarJoin (d.radialHomeomorph (collarCross (p : UnitSpace))) ((p : UnitSpace) 2)=
    collarUnstretch (iOriginalTaperedParameter hε hεi q)
  rw [d.radialHomeomorph_of_norm_le_inner _ hi,ha]
  ext k
  fin_cases k
  · change iOriginalTaperScale ε ((q : UnitSpace) 2)*((24/25)*(q : UnitSpace) 0)=
      (24/25)*(iOriginalTaperScale ε ((q : UnitSpace) 2)*(q : UnitSpace) 0)
    ring
  · change iOriginalTaperScale ε ((q : UnitSpace) 2)*((24/25)*(q : UnitSpace) 1)=
      (24/25)*(iOriginalTaperScale ε ((q : UnitSpace) 2)*(q : UnitSpace) 1)
    ring
  · rfl

 theorem iTaperedPhysicalAmbient_original_core {ε : ℝ} (hε : 0<ε) (hεi : ε≤collarInnerRadius)
    (q : parameterCylinder) :
    iTaperedPhysicalAmbient hε hεi (iClosedStripSystem.gluedHomeomorph q : UnitSpace)=
      (iClosedStripSystem.gluedHomeomorph (iOriginalTaperedParameter hε hεi q) : UnitSpace) := by
  let p : parameterCylinder := ⟨collarUnstretch q,collarUnstretch_mem_cylinder q.property⟩
  have he : (iCollarCoreHomeomorph p : UnitSpace)=(iClosedStripSystem.gluedHomeomorph q : UnitSpace) :=
    iCollarCoreHomeomorph_unstretch q
  calc
    _ = iTaperedPhysicalAmbient hε hεi (iCollarCoreHomeomorph p : UnitSpace) := congrArg (iTaperedPhysicalAmbient hε hεi) he.symm
    _ = (iCollarCoreHomeomorph (taperedParameterHomeomorph hε hεi p) : UnitSpace) := by
      rw [iTaperedPhysicalAmbient_apply_on_core]
      change (iCollarCoreHomeomorph (taperedParameterHomeomorph hε hεi
        (iCollarCoreHomeomorph.symm (iCollarCoreHomeomorph p))) : UnitSpace)=_
      rw [Homeomorph.symm_apply_apply]
    _ = _ := by
      rw [taperedParameterHomeomorph_unstretch_original]
      exact iCollarCoreHomeomorph_unstretch (iOriginalTaperedParameter hε hεi q)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.CollarSqueezeData.radialHomeomorph_of_norm_le_inner
#print axioms RicciVerification.Grushin.Wu.iOriginalTaperScale_bounds
#print axioms RicciVerification.Grushin.Wu.iOriginalTaperScale_sourceWidth
#print axioms RicciVerification.Grushin.Wu.iOriginalTaperedParameter_height
#print axioms RicciVerification.Grushin.Wu.iOriginalTaperedParameter_label_bounds
#print axioms RicciVerification.Grushin.Wu.taperedParameterHomeomorph_unstretch_original
#print axioms RicciVerification.Grushin.Wu.iTaperedPhysicalAmbient_original_core
