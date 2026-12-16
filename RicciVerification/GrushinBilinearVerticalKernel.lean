module

public import RicciVerification.GrushinBilinearVerticalSection
public import RicciVerification.GrushinBilinearVerticalMargins

/-! Genuine Euclidean kernel and outer radii for original vertical-Y bend
sections, under complete-height margins. The product reference coordinates
are mapped linearly to the TRUE Euclidean plane; the default product norm
is not identified with L2. No actual signed-frame/interface identification
or physical shell conclusion is inferred from this reference model. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem verticalSectionCoordinate_outer {r μ a level : ℝ} (hr0 : 0≤r)
    (hμ0 : 0≤μ) (hμ1 : μ≤1) (hlow : μ*r≤level) (ha : |a|≤r) :
    |verticalSectionCoordinate μ a level-verticalSectionCoordinate μ 0 level|≤2*r := by
  let v : ℝ := min (level-μ*a) (7/2)
  let v0 : ℝ := min level (7/2)
  have hma : μ*a≤level := (mul_le_mul_of_nonneg_left (abs_le.mp ha).2 hμ0).trans hlow
  have hv : 0≤v := le_min (by linarith) (by norm_num)
  have hvH : v≤7/2 := min_le_right _ _
  have hm := abs_min_sub_min_le_max (level-μ*a) (7/2) level (7/2)
  have heq : |(level-μ*a)-level|=μ*|a| := by
    rw [show (level-μ*a)-level= -(μ*a) by ring,abs_neg,abs_mul,abs_of_nonneg hμ0]
  rw [heq] at hm
  simp only [sub_self,abs_zero,max_eq_left (mul_nonneg hμ0 (abs_nonneg a))] at hm
  have hm' : |v-v0|≤r := hm.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hμ1) (abs_nonneg a)])
  have hp : |a| * v≤r*(7/2) := (mul_le_mul_of_nonneg_right ha hv).trans
    (mul_le_mul_of_nonneg_left hvH hr0)
  have hcoef : |(-(2/7 : ℝ)*a)*v|≤r := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0 : ℝ)<2/7),abs_of_nonneg hv]
    nlinarith
  have hsplit : verticalSectionCoordinate μ a level-verticalSectionCoordinate μ 0 level=
      (-(2/7 : ℝ)*a)*v+(v-v0) := by
    dsimp only [verticalSectionCoordinate,v,v0]
    simp only [mul_zero,sub_zero,one_mul]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith [hcoef,hm'])

 theorem referenceVerticalYSection_kernel_near_axis {r μ level : ℝ} {c : ℝ×ℝ}
    (hr0 : 0≤r) (hr : r≤3) (hμ : 0<μ) (hμ1 : μ≤1)
    (hlow : μ*r≤level) (hhigh : level≤7+μ*(7/2))
    (hc0 : |c.1-0|≤μ*r/100) (hc1 : |c.2-verticalSectionCoordinate μ 0 level|≤μ*r/100) :
    c∈referenceVerticalYSection r μ level ∧ StarConvex ℝ c (referenceVerticalYSection r μ level) := by
  have hm := verticalSectionCoordinate_axis_margins hr0 hr hμ hμ1 hlow
  have hsmall : μ*r/100≤μ*r/7 := by nlinarith [mul_nonneg hμ.le hr0]
  have hrho : μ*r/100≤r := by nlinarith [mul_nonneg (sub_nonneg.mpr hμ1) hr0]
  have hc0' : |c.1|≤r := by simpa only [sub_zero] using hc0.trans hrho
  have hc1' := abs_le.mp hc1
  have hmem : c∈referenceVerticalYSection r μ level := by
    rw [referenceVerticalYSection_eq_rectangle hr0 hr hμ.le hlow hhigh]
    exact ⟨abs_le.mp hc0',⟨by linarith [hm.1,hc1'.1],by linarith [hm.2,hc1'.2]⟩⟩
  exact ⟨hmem,(referenceVerticalYSection_convex hr0 hr hμ.le hlow hhigh).starConvex hmem⟩

 theorem referenceVerticalYSection_euclidean_kernel_ball {r μ level : ℝ}
    {c : EuclideanSpace ℝ (Fin 2)} (hr0 : 0≤r) (hr : r≤3) (hμ : 0<μ) (hμ1 : μ≤1)
    (hlow : μ*r≤level) (hhigh : level≤7+μ*(7/2))
    (hc : dist c (referenceBendPlane (0,verticalSectionCoordinate μ 0 level))≤μ*r/100) :
    c∈referenceBendPlane '' referenceVerticalYSection r μ level ∧
      StarConvex ℝ c (referenceBendPlane '' referenceVerticalYSection r μ level) := by
  have h0 := PiLp.norm_apply_le (c-referenceBendPlane (0,verticalSectionCoordinate μ 0 level)) (0 : Fin 2)
  have h1 := PiLp.norm_apply_le (c-referenceBendPlane (0,verticalSectionCoordinate μ 0 level)) (1 : Fin 2)
  rw [PiLp.sub_apply,Real.norm_eq_abs] at h0 h1
  have hc0 : |c 0-0|≤μ*r/100 := h0.trans hc
  have hc1 : |c 1-verticalSectionCoordinate μ 0 level|≤μ*r/100 := h1.trans hc
  have hK := referenceVerticalYSection_kernel_near_axis (c:=(c 0,c 1)) hr0 hr hμ hμ1 hlow hhigh hc0 hc1
  have he : referenceBendPlane (c 0,c 1)=c := by
    ext j
    fin_cases j <;> rfl
  refine ⟨⟨(c 0,c 1),hK.1,he⟩,?_⟩
  have hstar := hK.2.linear_image referenceBendPlane
  rw [he] at hstar
  exact hstar

 theorem referenceVerticalYSection_euclidean_outer_radius {r μ level : ℝ}
    (hr0 : 0≤r) (hr : r≤3) (hμ0 : 0≤μ) (hμ1 : μ≤1) (hlow : μ*r≤level)
    {q : ℝ×ℝ} (hq : q∈referenceVerticalYSection r μ level) :
    dist (referenceBendPlane q) (referenceBendPlane (0,verticalSectionCoordinate μ 0 level))≤3*r := by
  obtain ⟨u,a,t,hu,ha,ht,he,rfl⟩ := hq
  have hz : |bendZ a t-verticalSectionCoordinate μ 0 level|≤2*r := by
    rw [bendZ_of_verticalMixedHeight hμ0 (by linarith [(abs_le.mp ha).2] : a≤7/2) he]
    exact verticalSectionCoordinate_outer hr0 hμ0 hμ1 hlow ha
  have h0 := (sq_le_sq₀ (abs_nonneg u) hr0).mpr hu
  have h1 := (sq_le_sq₀ (abs_nonneg _) (show 0≤2*r by positivity)).mpr hz
  rw [sq_abs] at h0 h1
  apply (sq_le_sq₀ dist_nonneg (show 0≤3*r by positivity)).mp
  rw [referenceBendPlane_dist_sq]
  change (u-0)^2+(bendZ a t-verticalSectionCoordinate μ 0 level)^2≤(3*r)^2
  nlinarith

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.verticalSectionCoordinate_outer
#print axioms RicciVerification.Grushin.Wu.referenceVerticalYSection_kernel_near_axis
#print axioms RicciVerification.Grushin.Wu.referenceVerticalYSection_euclidean_kernel_ball
#print axioms RicciVerification.Grushin.Wu.referenceVerticalYSection_euclidean_outer_radius
