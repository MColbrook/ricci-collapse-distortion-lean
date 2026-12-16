module

public import RicciVerification.GrushinShellRadialPoint

/-! Parent gauge coordinates for EVERY point of the actual closed centered
shell. The positive lower bound follows from the actual inner kernel and
parent outer radius; the ray direction comes from a genuine parent
frontier homeomorphism, with no assumed radial surjectivity. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] originalHorizontalPoint

 def iShellParentFrontierMap (z : HorizontalLevel) :
    sphere (0 : CrossSpace) 1≃ₜfrontier (iCenteredParentSection z) :=
    (squareRadialSphereHomeomorph (r:=3) (by norm_num)).trans (iParentFrontierHomeomorph z)

 theorem iShellParentFrontierMap_apply (z : HorizontalLevel) (θ : sphere (0 : CrossSpace) 1) :
    (iShellParentFrontierMap z θ : CrossSpace)=iShellParentRayPoint z θ := by
  have he : (squareRadialSphereHomeomorph (r:=3) (by norm_num) θ : CrossSpace)=
      (3 : ℝ) • unitSquareDirection θ := by
    rw [squareRadialSphereHomeomorph_apply,unitSquareDirection,smul_smul]
    change ((3 : ℝ)/crossGauge (θ : CrossSpace)) • (θ : CrossSpace)=
      ((3 : ℝ)*(1/crossGauge (θ : CrossSpace))) • (θ : CrossSpace)
    congr 1
    ring
  change (squareRadialSphereHomeomorph (r:=3) (by norm_num) θ : CrossSpace)-
    originalHorizontalPoint zeroLabelParameter z=iShellParentRayPoint z θ
  rw [he]
  rfl

 theorem iShellParentRayPoint_surjective (z : HorizontalLevel) {v : CrossSpace}
    (hv : v∈frontier (iCenteredParentSection z)) :
    ∃θ : sphere (0 : CrossSpace) 1,iShellParentRayPoint z θ=v := by
  let q : frontier (iCenteredParentSection z) := ⟨v,hv⟩
  refine ⟨(iShellParentFrontierMap z).symm q,?_⟩
  have he := congrArg (fun x : frontier (iCenteredParentSection z) => (x : CrossSpace))
    ((iShellParentFrontierMap z).apply_symm_apply q)
  change (iShellParentFrontierMap z ((iShellParentFrontierMap z).symm q) : CrossSpace)=v at he
  rwa [iShellParentFrontierMap_apply] at he

 theorem iShellCenteredSlice_inner_gauge (z : HorizontalLevel) {u : CrossSpace}
    (hu : u∈iShellCenteredSlice z) :
    1≤gauge (iTaperedCenteredSection iShellTaperWidth z) u := by
  have hW := iShellTaperChoice.1
  have hρ0 : (0 : ℝ)<7*iShellTaperWidth/9900 := by positivity
  let ρ : NNReal := ⟨7*iShellTaperWidth/9900,hρ0.le⟩
  have hρ : 0<ρ := by change (0 : ℝ)<7*iShellTaperWidth/9900;exact hρ0
  have hk := iTaperedCenteredSection_common_kernel hW.le iShellTaperChoice.2.1 z
  apply not_lt.mp
  intro hi
  exact hu.2 ((kernelGauge_lt_one_iff_mem_interior (E:=CrossSpace)
    (S:=iTaperedCenteredSection iShellTaperWidth z) (ρ:=ρ) hρ hk.1 hk.2).mp hi)

 theorem iShellCenteredSlice_parent_gauge_lower (z : HorizontalLevel) {u : CrossSpace}
    (hu : u∈iShellCenteredSlice z) :
    (7*iShellTaperWidth/9900)/11≤gauge (iCenteredParentSection z) u := by
  have hp := iCenteredParentSection_common_kernel z
  have ho : iCenteredParentSection z⊆closedBall (0 : CrossSpace) 11 := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right] using iCenteredParentSection_outer z hx
  have hg := kernelGauge_norm_lower (show (0 : ℝ)<1/2 by norm_num) hp.1
    (show (0 : ℝ)≤11 by norm_num) ho u
  have hn := iShellCenteredSlice_norm_lower z hu
  linarith only [hg,hn]

 theorem iShellCenteredSlice_parent_gauge_bounds (z : HorizontalLevel) {u : CrossSpace}
    (hu : u∈iShellCenteredSlice z) :
    0<gauge (iCenteredParentSection z) u ∧ gauge (iCenteredParentSection z) u≤1 := by
  have hW := iShellTaperChoice.1
  have hpos : (0 : ℝ)<(7*iShellTaperWidth/9900)/11 := by positivity
  exact ⟨hpos.trans_le (iShellCenteredSlice_parent_gauge_lower z hu),gauge_le_one_of_mem hu.1⟩

 theorem iShellCenteredSlice_parent_ray (z : HorizontalLevel) {u : CrossSpace}
    (hu : u∈iShellCenteredSlice z) :
    ∃θ : sphere (0 : CrossSpace) 1,
      gauge (iCenteredParentSection z) u • iShellParentRayPoint z θ=u := by
  let c : ℝ := gauge (iCenteredParentSection z) u
  have hc : 0<c := (iShellCenteredSlice_parent_gauge_bounds z hu).1
  let v : CrossSpace := (1/c) • u
  have hp := iCenteredParentSection_common_kernel z
  have hv : v∈frontier (iCenteredParentSection z) := by
    apply (kernelGauge_eq_one_iff_mem_frontier (E:=CrossSpace) (S:=iCenteredParentSection z)
      (ρ:=(1/2 : NNReal)) (by norm_num) hp.1 hp.2 (iCenteredParentSection_isClosed z)).mp
    change gauge (iCenteredParentSection z) ((1/c) • u)=1
    rw [gauge_smul_of_nonneg (one_div_pos.mpr hc).le]
    change (1/c)*c=1
    exact div_mul_cancel₀ 1 hc.ne'
  obtain ⟨θ,hθ⟩ := iShellParentRayPoint_surjective z hv
  refine ⟨θ,?_⟩
  change c • iShellParentRayPoint z θ=u
  rw [hθ]
  change c • ((1/c) • u)=u
  rw [smul_smul]
  have he : c*(1/c)=1 := by simp only [one_div,mul_inv_cancel₀ hc.ne']
  rw [he,one_smul]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iShellParentFrontierMap
#print axioms RicciVerification.Grushin.Wu.iShellParentFrontierMap_apply
#print axioms RicciVerification.Grushin.Wu.iShellParentRayPoint_surjective
#print axioms RicciVerification.Grushin.Wu.iShellCenteredSlice_inner_gauge
#print axioms RicciVerification.Grushin.Wu.iShellCenteredSlice_parent_gauge_lower
#print axioms RicciVerification.Grushin.Wu.iShellCenteredSlice_parent_gauge_bounds
#print axioms RicciVerification.Grushin.Wu.iShellCenteredSlice_parent_ray
