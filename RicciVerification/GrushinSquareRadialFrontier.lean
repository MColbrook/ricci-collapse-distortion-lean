module

public import RicciVerification.GrushinHorizontalSquareChart
public import RicciVerification.GrushinKernelRadialFrontier

/-! The exact argument-preserving sphere-to-square boundary marking.
The true Euclidean circle is sent to the square frontier by r*x/crossGauge(x).
Its equality with the existing Wu roundToSquare map at radius3 is explicit.
All square kernel, compactness and gauge identities are paid, including
source preimages from the genuine radial ambient homeomorphism. -/
@[expose] public section
noncomputable section
open Set Metric Bornology
open scoped Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem referenceSquare_mem_iff {r : ℝ} (x : CrossSpace) :
    x∈referenceSectionRectangle r r 0 ↔ crossGauge x≤r := by
  simp only [referenceSectionRectangle,mem_ofPred_eq,sub_zero,crossGauge,max_le_iff]

 theorem referenceSquare_kernel_data {r : ℝ} :
    closedBall (0 : CrossSpace) r⊆referenceSectionRectangle r r 0 ∧
      ∀p∈closedBall (0 : CrossSpace) r,StarConvex ℝ p (referenceSectionRectangle r r 0) := by
  have he : referenceBendPlane (0,0)=(0 : CrossSpace) := by ext d;fin_cases d <;> rfl
  have h (p : CrossSpace) (hp : p∈closedBall (0 : CrossSpace) r) :=
    referenceSectionRectangle_kernel (r:=r) (s:=r) (level:=0) (le_refl r) (le_refl r)
      (c:=p) (by rw [he];exact mem_closedBall.mp hp)
  exact ⟨fun p hp => (h p hp).1,fun p hp => (h p hp).2⟩

 theorem referenceSquare_gauge {r : ℝ} (hr : 0<r) (x : CrossSpace) :
    gauge (referenceSectionRectangle r r 0) x=crossGauge x/r := by
  have hball := (referenceSquare_kernel_data (r:=r)).1
  have habs : Absorbent ℝ (referenceSectionRectangle r r 0) :=
    absorbent_nhds_zero (kernelBody_mem_nhds hr hball)
  apply le_antisymm
  · by_cases hx : x=0
    · subst x
      simp [crossGauge]
    · have hg : 0<crossGauge x := crossGauge_pos_of_norm_pos (norm_pos_iff.mpr hx)
      apply gauge_le_of_mem (div_nonneg (crossGauge_nonneg x) hr.le)
      refine ⟨(r/crossGauge x) • x,?_,?_⟩
      · apply (referenceSquare_mem_iff _).mpr
        rw [crossGauge_smul,abs_of_pos (div_pos hr hg),div_mul_cancel₀ _ hg.ne']
      · change (crossGauge x/r) • ((r/crossGauge x) • x)=x
        rw [smul_smul,show (crossGauge x/r)*(r/crossGauge x)=1 by field_simp [hr.ne',hg.ne'],one_smul]
  · apply le_of_not_gt
    intro hlt
    obtain ⟨a,ha,hal,u,hu,he⟩ := exists_lt_of_gauge_lt habs hlt
    change a • u=x at he
    have hu' := (referenceSquare_mem_iff u).mp hu
    have hg : crossGauge x=a*crossGauge u := by rw [←he,crossGauge_smul,abs_of_pos ha]
    have hb := mul_le_mul_of_nonneg_left hu' ha.le
    have hc : a*r<crossGauge x := (lt_div_iff₀ hr).mp hal
    linarith only [hg,hb,hc]

 theorem referenceSquare_frontier_iff {r : NNReal} (hr : 0<r) (x : CrossSpace) :
    x∈frontier (referenceSectionRectangle (r : ℝ) r 0) ↔ crossGauge x=(r : ℝ) := by
  rw [←kernelGauge_eq_one_iff_mem_frontier hr referenceSquare_kernel_data.1
    referenceSquare_kernel_data.2 (referenceSectionRectangle_square_isCompact r.coe_nonneg).isClosed,
    referenceSquare_gauge (show (0 : ℝ)<r from hr)]
  constructor
  · intro h
    have hh := (div_eq_iff (show (r : ℝ)≠0 from ne_of_gt hr)).mp h
    simpa only [one_mul] using hh
  · intro h
    rw [h,div_self (show (r : ℝ)≠0 from ne_of_gt hr)]

 def squareRadialSphereHomeomorph {r : NNReal} (hr : 0<r) :
    sphere (0 : CrossSpace) 1≃ₜfrontier (referenceSectionRectangle (r : ℝ) r 0) :=
    kernelRadialSphereHomeomorph hr referenceSquare_kernel_data.1 referenceSquare_kernel_data.2
      ((NormedSpace.isVonNBounded_iff ℝ).mpr (referenceSectionRectangle_square_isCompact r.coe_nonneg).isBounded)
      (referenceSectionRectangle_square_isCompact r.coe_nonneg).isClosed

 theorem squareRadialSphereHomeomorph_apply {r : NNReal} (hr : 0<r) (x : sphere (0 : CrossSpace) 1) :
    (squareRadialSphereHomeomorph hr x : CrossSpace)=((r : ℝ)/crossGauge (x : CrossSpace)) • (x : CrossSpace) := by
  change (kernelRadialSphereHomeomorph hr referenceSquare_kernel_data.1 referenceSquare_kernel_data.2
    ((NormedSpace.isVonNBounded_iff ℝ).mpr (referenceSectionRectangle_square_isCompact r.coe_nonneg).isBounded)
    (referenceSectionRectangle_square_isCompact r.coe_nonneg).isClosed x : CrossSpace)=_
  rw [kernelRadialSphereHomeomorph_apply,referenceSquare_gauge (show (0 : ℝ)<r from hr)]
  have hx : ‖(x : CrossSpace)‖=1 := by simpa only [mem_sphere,dist_zero_right] using x.property
  have hg : 0<crossGauge (x : CrossSpace) := crossGauge_pos_of_norm_pos (by rw [hx];norm_num)
  congr 1
  field_simp [hg.ne',show (r : ℝ)≠0 from ne_of_gt hr]

 theorem squareRadialSphereHomeomorph_symm_apply {r : NNReal} (hr : 0<r)
    (x : frontier (referenceSectionRectangle (r : ℝ) r 0)) :
    ((squareRadialSphereHomeomorph hr).symm x : CrossSpace)=(1/‖(x : CrossSpace)‖) • (x : CrossSpace) :=
    kernelRadialSphereHomeomorph_symm_apply hr referenceSquare_kernel_data.1 referenceSquare_kernel_data.2
      ((NormedSpace.isVonNBounded_iff ℝ).mpr (referenceSectionRectangle_square_isCompact r.coe_nonneg).isBounded)
      (referenceSectionRectangle_square_isCompact r.coe_nonneg).isClosed x

 theorem squareRadialSphereHomeomorph_three (x : sphere (0 : CrossSpace) 1) :
    (squareRadialSphereHomeomorph (r:=3) (by norm_num) x : CrossSpace)=roundToSquare (x : CrossSpace) := by
  rw [squareRadialSphereHomeomorph_apply]
  have hx : ‖(x : CrossSpace)‖=1 := by simpa only [mem_sphere,dist_zero_right] using x.property
  change (3/crossGauge (x : CrossSpace)) • (x : CrossSpace)=
    (squareRadius ‖(x : CrossSpace)‖/crossGauge (x : CrossSpace)) • (x : CrossSpace)
  rw [hx,show squareRadius 1=3 by norm_num [squareRadius]]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.referenceSquare_mem_iff
#print axioms RicciVerification.Grushin.Wu.referenceSquare_kernel_data
#print axioms RicciVerification.Grushin.Wu.referenceSquare_gauge
#print axioms RicciVerification.Grushin.Wu.referenceSquare_frontier_iff
#print axioms RicciVerification.Grushin.Wu.squareRadialSphereHomeomorph
#print axioms RicciVerification.Grushin.Wu.squareRadialSphereHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.squareRadialSphereHomeomorph_symm_apply
#print axioms RicciVerification.Grushin.Wu.squareRadialSphereHomeomorph_three
