module

public import RicciVerification.GrushinInterpolatedHeightBounds
public import RicciVerification.GrushinSourceHeightHomeomorph

/-! Genuine longitudinal homeomorphisms for EVERY radial/angular parameter
of the original-source height interpolation. Actual closed endpoints, the
intermediate value theorem and the positive secant pay both inverses. Joint
inverse control is derived, not assumed. This is not yet a physical shell. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iShellInterpolatedHeight iSourceBoundaryHeight

 theorem iShellInterpolatedLevel_zero {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (a : AngularContractionTime×sphere (0 : CrossSpace) 1) :
    iShellInterpolatedLevel hη0 hη a.1 ⟨0,by norm_num⟩ a.2=⟨0,by norm_num⟩ := by
  apply Subtype.ext
  exact iShellInterpolatedHeight_zero hη0 hη a.1 a.2

 theorem iShellInterpolatedLevel_top {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (a : AngularContractionTime×sphere (0 : CrossSpace) 1) :
    iShellInterpolatedLevel hη0 hη a.1 ⟨7,by norm_num⟩ a.2=⟨7,by norm_num⟩ := by
  apply Subtype.ext
  exact iShellInterpolatedHeight_top hη0 hη a.1 a.2

 theorem iShellInterpolatedLevel_strictMono {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (a : AngularContractionTime×sphere (0 : CrossSpace) 1) :
    StrictMono (fun z : HorizontalLevel => iShellInterpolatedLevel hη0 hη a.1 z a.2) := by
  intro z w hzw
  have h := iShellInterpolatedHeight_secant hη0 hη a.1 a.2 z w hzw.le
  have hp : (0 : ℝ)<(99/100)*((w : ℝ)-(z : ℝ)) := mul_pos (by norm_num) (sub_pos.mpr hzw)
  change iShellInterpolatedHeight hη0 hη a.1 z a.2< iShellInterpolatedHeight hη0 hη a.1 w a.2
  exact sub_pos.mp (hp.trans_le h)

 theorem iShellInterpolatedLevel_surjective {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (a : AngularContractionTime×sphere (0 : CrossSpace) 1) :
    Function.Surjective (fun z : HorizontalLevel => iShellInterpolatedLevel hη0 hη a.1 z a.2) := by
  intro y
  haveI : Fact ((0 : ℝ)≤7) := ⟨by norm_num⟩
  let z0 : HorizontalLevel := ⟨0,by norm_num⟩
  let z7 : HorizontalLevel := ⟨7,by norm_num⟩
  let f : HorizontalLevel→ℝ := fun z => iShellInterpolatedHeight hη0 hη a.1 z a.2
  have hg : Continuous (fun z : HorizontalLevel => (a,z)) := continuous_const.prodMk continuous_id
  have hf : Continuous f := by
    simpa only [f,Function.comp_def] using (iShellInterpolatedHeight_joint_lipschitz hη0 hη).continuous.comp hg
  have hf0 : f z0=0 := iShellInterpolatedHeight_zero hη0 hη a.1 a.2
  have hf7 : f z7=7 := iShellInterpolatedHeight_top hη0 hη a.1 a.2
  have hy : (y : ℝ)∈Icc (f z0) (f z7) := by rw [hf0,hf7];exact y.property
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (show z0≤z7 by change (0 : ℝ)≤7;norm_num) hf.continuousOn hy
  exact ⟨z,Subtype.ext he⟩

 def iShellHeightHomeomorph {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (a : AngularContractionTime×sphere (0 : CrossSpace) 1) : HorizontalLevel≃ₜHorizontalLevel := by
  letI : CompactSpace HorizontalLevel := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc (0 : ℝ) 7))
  have hg : Continuous (fun z : HorizontalLevel => (a,z)) := continuous_const.prodMk continuous_id
  have hc : Continuous (fun z : HorizontalLevel => iShellInterpolatedLevel hη0 hη a.1 z a.2) := by
    simpa only [Function.comp_def] using (iShellInterpolatedLevel_joint_lipschitz hη0 hη).continuous.comp hg
  exact IsHomeomorph.homeomorph (fun z : HorizontalLevel => iShellInterpolatedLevel hη0 hη a.1 z a.2)
    (isHomeomorph_iff_continuous_bijective.mpr
      ⟨hc,(iShellInterpolatedLevel_strictMono hη0 hη a).injective,iShellInterpolatedLevel_surjective hη0 hη a⟩)

 theorem iShellHeightHomeomorph_apply {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (a : AngularContractionTime×sphere (0 : CrossSpace) 1) (z : HorizontalLevel) :
    iShellHeightHomeomorph hη0 hη a z=iShellInterpolatedLevel hη0 hη a.1 z a.2 := rfl

 theorem iShellInterpolatedLevel_lower {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (a : AngularContractionTime×sphere (0 : CrossSpace) 1) (z w : HorizontalLevel) :
    dist z w≤2*dist (iShellInterpolatedLevel hη0 hη a.1 z a.2) (iShellInterpolatedLevel hη0 hη a.1 w a.2) := by
  change |(z : ℝ)-(w : ℝ)|≤2*|iShellInterpolatedHeight hη0 hη a.1 z a.2-iShellInterpolatedHeight hη0 hη a.1 w a.2|
  rcases le_total (z : ℝ) (w : ℝ) with hzw | hwz
  · have hs := iShellInterpolatedHeight_secant hη0 hη a.1 a.2 z w hzw
    have hm := (iShellInterpolatedLevel_strictMono hη0 hη a).monotone hzw
    change iShellInterpolatedHeight hη0 hη a.1 z a.2≤ iShellInterpolatedHeight hη0 hη a.1 w a.2 at hm
    rw [abs_of_nonpos (sub_nonpos.mpr hzw),abs_of_nonpos (sub_nonpos.mpr hm)]
    linarith only [hs,hzw]
  · have hs := iShellInterpolatedHeight_secant hη0 hη a.1 a.2 w z hwz
    have hm := (iShellInterpolatedLevel_strictMono hη0 hη a).monotone hwz
    change iShellInterpolatedHeight hη0 hη a.1 w a.2≤ iShellInterpolatedHeight hη0 hη a.1 z a.2 at hm
    rw [abs_of_nonneg (sub_nonneg.mpr hwz),abs_of_nonneg (sub_nonneg.mpr hm)]
    linarith only [hs,hwz]

 theorem iShellHeightHomeomorph_joint_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) :
    LipschitzWith 50000 (fun p : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel => iShellHeightHomeomorph hη0 hη p.1 p.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [iShellHeightHomeomorph_apply,iShellHeightHomeomorph_apply]
  exact (iShellInterpolatedLevel_joint_lipschitz hη0 hη).dist_le_mul p q

 theorem iShellHeightHomeomorph_inverse_joint_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) :
    LipschitzWith 100002 (fun p : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel =>
      (iShellHeightHomeomorph hη0 hη p.1).symm p.2) := by
  have hl : ∀a z w,dist z w≤(2 : ℝ)*dist (iShellHeightHomeomorph hη0 hη a z) (iShellHeightHomeomorph hη0 hη a w) := by
    intro a z w
    rw [iShellHeightHomeomorph_apply,iShellHeightHomeomorph_apply]
    exact iShellInterpolatedLevel_lower hη0 hη a z w
  have h := homeomorphFamily_inverse_joint_lipschitz (iShellHeightHomeomorph hη0 hη)
    (L:=2) (C:=50000) hl (iShellHeightHomeomorph_joint_lipschitz hη0 hη)
  norm_num at h
  exact h

 theorem iShellHeightHomeomorph_inverse_joint_continuous {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) :
    Continuous (fun p : (AngularContractionTime×sphere (0 : CrossSpace) 1)×HorizontalLevel =>
      (iShellHeightHomeomorph hη0 hη p.1).symm p.2) :=
    (iShellHeightHomeomorph_inverse_joint_lipschitz hη0 hη).continuous

 theorem iShellHeightHomeomorph_inner {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (θ : sphere (0 : CrossSpace) 1) :
    iShellHeightHomeomorph hη0 hη (⟨0,by norm_num⟩,θ)=iSourceHeightHomeomorph hη0 hη θ := by
  apply Homeomorph.ext
  intro z
  rw [iShellHeightHomeomorph_apply,iSourceHeightHomeomorph_apply,iShellInterpolatedLevel_inner]

 theorem iShellHeightHomeomorph_outer {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (θ : sphere (0 : CrossSpace) 1) :
    iShellHeightHomeomorph hη0 hη (⟨1,by norm_num⟩,θ)=Homeomorph.refl _ := by
  apply Homeomorph.ext
  intro z
  rw [iShellHeightHomeomorph_apply,iShellInterpolatedLevel_outer]
  rfl

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedLevel_zero
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedLevel_top
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedLevel_strictMono
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedLevel_surjective
#print axioms RicciVerification.Grushin.Wu.iShellHeightHomeomorph
#print axioms RicciVerification.Grushin.Wu.iShellHeightHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iShellInterpolatedLevel_lower
#print axioms RicciVerification.Grushin.Wu.iShellHeightHomeomorph_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellHeightHomeomorph_inverse_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iShellHeightHomeomorph_inverse_joint_continuous
#print axioms RicciVerification.Grushin.Wu.iShellHeightHomeomorph_inner
#print axioms RicciVerification.Grushin.Wu.iShellHeightHomeomorph_outer
