module

public import RicciVerification.GrushinSourceBoundaryLevel
public import RicciVerification.GrushinHomeomorphFamilyInverseBounds

/-! Genuine longitudinal homeomorphisms for the actual boundary height at
ORIGINAL source time. Surjectivity is paid by the intermediate value theorem
and the exact endpoints, rather than assumed. The actual inverse family has
joint metric control, derived from the proved99/100 secant. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iSourceBoundaryHeight iSourceTaperedBoundaryParameter

 theorem iSourceBoundaryLevel_zero {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (θ : sphere (0 : CrossSpace) 1) : iSourceBoundaryLevel hη0 hη ⟨0,by norm_num⟩ θ=⟨0,by norm_num⟩ := by
  apply Subtype.ext
  exact iSourceBoundaryHeight_zero hη0 hη θ

 theorem iSourceBoundaryLevel_top {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (θ : sphere (0 : CrossSpace) 1) : iSourceBoundaryLevel hη0 hη ⟨7,by norm_num⟩ θ=⟨7,by norm_num⟩ := by
  apply Subtype.ext
  exact iSourceBoundaryHeight_top hη0 hη θ

 theorem iSourceBoundaryLevel_strictMono {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (θ : sphere (0 : CrossSpace) 1) : StrictMono (fun z : HorizontalLevel => iSourceBoundaryLevel hη0 hη z θ) :=
    iSourceBoundaryHeight_strictMono hη0 hη θ

 theorem iSourceBoundaryLevel_surjective {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (θ : sphere (0 : CrossSpace) 1) : Function.Surjective (fun z : HorizontalLevel => iSourceBoundaryLevel hη0 hη z θ) := by
  intro y
  haveI : Fact ((0 : ℝ)≤7) := ⟨by norm_num⟩
  let z0 : HorizontalLevel := ⟨0,by norm_num⟩
  let z7 : HorizontalLevel := ⟨7,by norm_num⟩
  let f : HorizontalLevel→ℝ := fun z => iSourceBoundaryHeight hη0 hη z θ
  have hg : Continuous (fun z : HorizontalLevel => (z,θ)) := continuous_id.prodMk continuous_const
  have hf : Continuous f := by
    simpa only [f,Function.comp_def] using (iSourceBoundaryHeight_joint_lipschitz hη0 hη).continuous.comp hg
  have hf0 : f z0=0 := iSourceBoundaryHeight_zero hη0 hη θ
  have hf7 : f z7=7 := iSourceBoundaryHeight_top hη0 hη θ
  have hy : (y : ℝ)∈Icc (f z0) (f z7) := by rw [hf0,hf7];exact y.property
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (show z0≤z7 by change (0 : ℝ)≤7;norm_num) hf.continuousOn hy
  exact ⟨z,Subtype.ext he⟩

 def iSourceHeightHomeomorph {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (θ : sphere (0 : CrossSpace) 1) : HorizontalLevel≃ₜHorizontalLevel := by
  letI : CompactSpace HorizontalLevel := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc (0 : ℝ) 7))
  have hg : Continuous (fun z : HorizontalLevel => (z,θ)) := continuous_id.prodMk continuous_const
  have hc : Continuous (fun z : HorizontalLevel => iSourceBoundaryLevel hη0 hη z θ) := by
    simpa only [Function.comp_def] using (iSourceBoundaryLevel_joint_continuous hη0 hη).comp hg
  exact IsHomeomorph.homeomorph (fun z : HorizontalLevel => iSourceBoundaryLevel hη0 hη z θ)
    (isHomeomorph_iff_continuous_bijective.mpr
      ⟨hc,(iSourceBoundaryLevel_strictMono hη0 hη θ).injective,iSourceBoundaryLevel_surjective hη0 hη θ⟩)

 theorem iSourceHeightHomeomorph_apply {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (θ : sphere (0 : CrossSpace) 1) (z : HorizontalLevel) :
    iSourceHeightHomeomorph hη0 hη θ z=iSourceBoundaryLevel hη0 hη z θ := rfl

 theorem iSourceBoundaryLevel_lower {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (θ : sphere (0 : CrossSpace) 1) (z w : HorizontalLevel) :
    dist z w≤2*dist (iSourceBoundaryLevel hη0 hη z θ) (iSourceBoundaryLevel hη0 hη w θ) := by
  change |(z : ℝ)-(w : ℝ)|≤2*|iSourceBoundaryHeight hη0 hη z θ-iSourceBoundaryHeight hη0 hη w θ|
  rcases le_total (z : ℝ) (w : ℝ) with hzw | hwz
  · have hs := iSourceBoundaryHeight_secant hη0 hη θ z w hzw
    have hm := (iSourceBoundaryHeight_strictMono hη0 hη θ).monotone hzw
    rw [abs_of_nonpos (sub_nonpos.mpr hzw),abs_of_nonpos (sub_nonpos.mpr hm)]
    linarith only [hs,hzw]
  · have hs := iSourceBoundaryHeight_secant hη0 hη θ w z hwz
    have hm := (iSourceBoundaryHeight_strictMono hη0 hη θ).monotone hwz
    rw [abs_of_nonneg (sub_nonneg.mpr hwz),abs_of_nonneg (sub_nonneg.mpr hm)]
    linarith only [hs,hwz]

 theorem iSourceHeightHomeomorph_joint_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) :
    LipschitzWith 40000 (fun p : sphere (0 : CrossSpace) 1×HorizontalLevel => iSourceHeightHomeomorph hη0 hη p.1 p.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [iSourceHeightHomeomorph_apply,iSourceHeightHomeomorph_apply]
  have h := (iSourceBoundaryLevel_joint_lipschitz hη0 hη).dist_le_mul (p.2,p.1) (q.2,q.1)
  change dist (iSourceBoundaryLevel hη0 hη p.2 p.1) (iSourceBoundaryLevel hη0 hη q.2 q.1)≤
    (40000 : ℝ)*max (dist p.2 q.2) (dist p.1 q.1) at h
  change dist (iSourceBoundaryLevel hη0 hη p.2 p.1) (iSourceBoundaryLevel hη0 hη q.2 q.1)≤
    (40000 : ℝ)*max (dist p.1 q.1) (dist p.2 q.2)
  simpa only [max_comm] using h

 theorem iSourceHeightHomeomorph_inverse_joint_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) :
    LipschitzWith 80002 (fun p : sphere (0 : CrossSpace) 1×HorizontalLevel => (iSourceHeightHomeomorph hη0 hη p.1).symm p.2) := by
  have hl : ∀θ z w,dist z w≤(2 : ℝ)*dist (iSourceHeightHomeomorph hη0 hη θ z) (iSourceHeightHomeomorph hη0 hη θ w) := by
    intro θ z w
    rw [iSourceHeightHomeomorph_apply,iSourceHeightHomeomorph_apply]
    exact iSourceBoundaryLevel_lower hη0 hη θ z w
  have h := homeomorphFamily_inverse_joint_lipschitz (iSourceHeightHomeomorph hη0 hη)
    (L:=2) (C:=40000) hl (iSourceHeightHomeomorph_joint_lipschitz hη0 hη)
  norm_num at h
  exact h

 theorem iSourceHeightHomeomorph_inverse_joint_continuous {η : ℝ} (hη0 : 0<η) (hη : η≤3/7) :
    Continuous (fun p : sphere (0 : CrossSpace) 1×HorizontalLevel => (iSourceHeightHomeomorph hη0 hη p.1).symm p.2) :=
    (iSourceHeightHomeomorph_inverse_joint_lipschitz hη0 hη).continuous

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryLevel_zero
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryLevel_top
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryLevel_strictMono
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryLevel_surjective
#print axioms RicciVerification.Grushin.Wu.iSourceHeightHomeomorph
#print axioms RicciVerification.Grushin.Wu.iSourceHeightHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iSourceBoundaryLevel_lower
#print axioms RicciVerification.Grushin.Wu.iSourceHeightHomeomorph_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iSourceHeightHomeomorph_inverse_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iSourceHeightHomeomorph_inverse_joint_continuous
