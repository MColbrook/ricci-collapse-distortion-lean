module

public import RicciVerification.GrushinShellGaugeCoordinates

/-! A genuine set-theoretic coordinate equivalence onto the actual closed
centered shell. Both closed boundaries are retained. The radial time is
recovered from the parent gauge; the angular label from a genuine parent
frontier homeomorphism. Continuity and metric bounds are separate. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem iShellParentRayPoint_injective (z : HorizontalLevel) :
    Function.Injective (iShellParentRayPoint z) := by
  intro θ ψ h
  apply (iShellParentFrontierMap z).injective
  apply Subtype.ext
  simpa only [iShellParentFrontierMap_apply] using h

 theorem iShellCenteredRadialPoint_injective (z : HorizontalLevel) :
    Function.Injective (fun a : AngularContractionTime×sphere (0 : CrossSpace) 1 =>
      iShellCenteredRadialPoint a.1 z a.2) := by
  rintro ⟨s,θ⟩ ⟨t,ψ⟩ hab
  have hc : iShellRayCoefficient s z θ=iShellRayCoefficient t z ψ := by
    have he := congrArg (gauge (iCenteredParentSection z)) hab
    simpa only [iShellCenteredRadialPoint_parent_gauge] using he
  have hpos : 0< iShellRayCoefficient s z θ :=
    (iShellInnerRayFraction_bounds z θ).1.trans_le (iShellRayCoefficient_bounds s z θ).1
  have hp : iShellParentRayPoint z θ=iShellParentRayPoint z ψ := by
    have he := congrArg (fun x : CrossSpace => (1/iShellRayCoefficient s z θ) • x) hab
    change (1/iShellRayCoefficient s z θ) • (iShellRayCoefficient s z θ • iShellParentRayPoint z θ)=
      (1/iShellRayCoefficient s z θ) • (iShellRayCoefficient t z ψ • iShellParentRayPoint z ψ) at he
    rw [←hc,smul_smul,smul_smul,div_mul_cancel₀ 1 hpos.ne',one_smul,one_smul] at he
    exact he
  have hθ : θ=ψ := iShellParentRayPoint_injective z hp
  subst ψ
  have hl := iShellInnerRayFraction_bounds z θ
  have hd : 0<1-iShellInnerRayFraction z θ := by linarith only [hl.2]
  have he : ((s : ℝ)-(t : ℝ))*(1-iShellInnerRayFraction z θ)=0 := by
    unfold iShellRayCoefficient at hc
    nlinarith only [hc]
  have hst : (s : ℝ)=(t : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hd.ne')
  exact Prod.ext (Subtype.ext hst) rfl

 theorem iShellCenteredRadialPoint_surjective (z : HorizontalLevel) {u : CrossSpace}
    (hu : u∈iShellCenteredSlice z) :
    ∃s : AngularContractionTime,∃θ : sphere (0 : CrossSpace) 1,
      iShellCenteredRadialPoint s z θ=u := by
  let c : ℝ := gauge (iCenteredParentSection z) u
  have hc := iShellCenteredSlice_parent_gauge_bounds z hu
  obtain ⟨θ,hθ⟩ := iShellCenteredSlice_parent_ray z hu
  let l : ℝ := iShellInnerRayFraction z θ
  have hl := iShellInnerRayFraction_bounds z θ
  have hd : 0<1-l := by dsimp [l];linarith only [hl.2]
  have hg := iShellTaper_parent_ray_gap z (iShellParentRayPoint_frontier z θ)
  have hinner : 1≤c*gauge (iTaperedCenteredSection iShellTaperWidth z) (iShellParentRayPoint z θ) := by
    have h := iShellCenteredSlice_inner_gauge z hu
    rw [←hθ,gauge_smul_of_nonneg hc.1.le] at h
    exact h
  have hlc : l≤c := by
    change 1/gauge (iTaperedCenteredSection iShellTaperWidth z) (iShellParentRayPoint z θ)≤c
    exact (div_le_iff₀ hg.1).mpr hinner
  let s : AngularContractionTime := ⟨(c-l)/(1-l),by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hlc) hd.le
    · apply (div_le_iff₀ hd).mpr
      change c-l≤1*(1-l)
      linarith only [hc.2]⟩
  have hs : (s : ℝ)*(1-l)=c-l := div_mul_cancel₀ (c-l) hd.ne'
  have he : iShellRayCoefficient s z θ=c := by
    change (1-(s : ℝ))*l+(s : ℝ)=c
    nlinarith only [hs]
  refine ⟨s,θ,?_⟩
  unfold iShellCenteredRadialPoint
  rw [he]
  exact hθ

 def iShellRadialEquiv (z : HorizontalLevel) :
    (AngularContractionTime×sphere (0 : CrossSpace) 1)≃iShellCenteredSlice z :=
    Equiv.ofBijective (fun a => ⟨iShellCenteredRadialPoint a.1 z a.2,
      iShellCenteredRadialPoint_mem a.1 z a.2⟩) (by
      constructor
      · intro a b h
        apply iShellCenteredRadialPoint_injective z
        exact congrArg (fun x : iShellCenteredSlice z => (x : CrossSpace)) h
      · intro u
        obtain ⟨s,θ,h⟩ := iShellCenteredRadialPoint_surjective z u.property
        exact ⟨(s,θ),Subtype.ext h⟩)

 theorem iShellRadialEquiv_apply (z : HorizontalLevel)
    (a : AngularContractionTime×sphere (0 : CrossSpace) 1) :
    (iShellRadialEquiv z a : CrossSpace)=iShellCenteredRadialPoint a.1 z a.2 := rfl

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellParentRayPoint_injective
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_injective
#print axioms RicciVerification.Grushin.Wu.iShellCenteredRadialPoint_surjective
#print axioms RicciVerification.Grushin.Wu.iShellRadialEquiv
#print axioms RicciVerification.Grushin.Wu.iShellRadialEquiv_apply
