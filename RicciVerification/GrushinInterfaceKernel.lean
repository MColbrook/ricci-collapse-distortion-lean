module

public import RicciVerification.GrushinInterfaceTrapezoid
public import RicciVerification.GrushinBilinearBandRadius

/-! True Euclidean kernel and outer radii of the exact generic adjacent-
interface section. The middle bias and both endpoint margins are paid by
scalar estimates before convexity is used. The original signed physical
child-frame identification remains separate. No shell is asserted.
Canonical real algebra, convexity and Euclidean proofs: Mathlib, Apache2. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem interfaceBranch_zero_deviation {r μ k A B y : ℝ} (hr : r≤7/16)
    (hA : |A|≤1) (hB : |B|≤1) (hy : |y|≤r) (hk : |k|≤μ*r) :
    |interfaceBranch μ k A B y 0-k|≤μ*r/4 := by
  have hr0 : 0≤r := (abs_nonneg y).trans hy
  have hF : |interfaceFactor A B y 0-1|≤1/4 :=
    (interfaceFactor_difference hA hB hy (by simpa only [abs_zero] using hr0)).trans (by linarith)
  have hkr : 0≤μ*r := (abs_nonneg k).trans hk
  rw [interfaceBranch,mul_zero,sub_zero,
    show k*interfaceFactor A B y 0-k=k*(interfaceFactor A B y 0-1) by ring,abs_mul]
  have h := mul_le_mul hk hF (abs_nonneg _) hkr
  nlinarith

 theorem interfaceJoined_zero_deviation {r μ k A B C D y : ℝ} (hr : r≤7/16)
    (hA : |A|≤1) (hB : |B|≤1) (hC : |C|≤1) (hD : |D|≤1)
    (hy : |y|≤r) (hk : |k|≤μ*r) :
    |interfaceJoined μ k A B C D y 0-k|≤μ*r/4 := by
  by_cases hk0 : 0≤k
  · rw [interfaceJoined_low (by simpa only [mul_zero] using hk0)]
    exact interfaceBranch_zero_deviation hr hC hD hy hk
  · rw [interfaceJoined_high (by simpa only [mul_zero] using le_of_lt (lt_of_not_ge hk0))]
    exact interfaceBranch_zero_deviation hr hA hB hy hk

 theorem referenceInterfaceSection_kernel_near_axis {r μ k A B C D : ℝ} {c : ℝ×ℝ}
    (hr0 : 0≤r) (hr : r≤7/16) (hμ : 0<μ) (hμ1 : μ≤1)
    (hA : |A|≤1) (hB : |B|≤1) (hC : |C|≤1) (hD : |D|≤1) (hk : |k|≤μ*r)
    (hc0 : |c.1-k|≤μ*r/100) (hc1 : |c.2-0|≤μ*r/100) :
    c∈referenceInterfaceSection r μ k A B C D ∧
      StarConvex ℝ c (referenceInterfaceSection r μ k A B C D) := by
  have hrho : μ*r/100≤r := by nlinarith [mul_nonneg (sub_nonneg.mpr hμ1) hr0]
  have hy : |c.2|≤r := by simpa only [sub_zero] using hc1.trans hrho
  have hz : |(0 : ℝ)|≤r := by simpa only [abs_zero] using hr0
  have hrr : |r|≤r := by simp only [abs_of_nonneg hr0,le_refl]
  have hnr : |(-r : ℝ)|≤r := by simp only [abs_neg,abs_of_nonneg hr0,le_refl]
  have hmid := abs_le.mp (interfaceJoined_zero_deviation hr hA hB hC hD hy hk)
  have hl := interfaceJoined_secant hμ hr hA hB hC hD hy hz hrr hk hr0
  have hu := interfaceJoined_secant hμ hr hA hB hC hD hy hnr hz hk (by linarith : -r≤0)
  rw [interfaceJoined_lower_endpoint hk] at hl
  rw [interfaceJoined_upper_endpoint hk] at hu
  have hp := abs_le.mp hc0
  have hmem : c∈referenceInterfaceSection r μ k A B C D := by
    rw [referenceInterfaceSection_eq_trapezoid hr0 hr hμ hA hB hC hD hk]
    refine ⟨hy,?_,?_⟩
    · nlinarith only [hl,hmid.2,hp.1,mul_nonneg hμ.le hr0]
    · nlinarith only [hu,hmid.1,hp.2,mul_nonneg hμ.le hr0]
  exact ⟨hmem,(referenceInterfaceSection_convex hr0 hr hμ hA hB hC hD hk).starConvex hmem⟩

 theorem referenceInterfaceSection_euclidean_kernel_ball {r μ k A B C D : ℝ}
    {c : EuclideanSpace ℝ (Fin 2)} (hr0 : 0≤r) (hr : r≤7/16) (hμ : 0<μ) (hμ1 : μ≤1)
    (hA : |A|≤1) (hB : |B|≤1) (hC : |C|≤1) (hD : |D|≤1) (hk : |k|≤μ*r)
    (hc : dist c (referenceBendPlane (k,0))≤μ*r/100) :
    c∈referenceBendPlane '' referenceInterfaceSection r μ k A B C D ∧
      StarConvex ℝ c (referenceBendPlane '' referenceInterfaceSection r μ k A B C D) := by
  have h0 := PiLp.norm_apply_le (c-referenceBendPlane (k,0)) (0 : Fin 2)
  have h1 := PiLp.norm_apply_le (c-referenceBendPlane (k,0)) (1 : Fin 2)
  rw [PiLp.sub_apply,Real.norm_eq_abs] at h0 h1
  have hK := referenceInterfaceSection_kernel_near_axis (c:=(c 0,c 1)) hr0 hr hμ hμ1
    hA hB hC hD hk (h0.trans hc) (h1.trans hc)
  have he : referenceBendPlane (c 0,c 1)=c := by
    ext j
    fin_cases j <;> rfl
  refine ⟨⟨(c 0,c 1),hK.1,he⟩,?_⟩
  have hstar := hK.2.linear_image referenceBendPlane
  rw [he] at hstar
  exact hstar

 theorem interfaceBranch_outer {r μ k A B y b : ℝ} (hr0 : 0≤r) (hr : r≤7/16)
    (hμ : 0≤μ) (hA : |A|≤1) (hB : |B|≤1) (hy : |y|≤r) (hb : |b|≤r) (hk : |k|≤μ*r) :
    |interfaceBranch μ k A B y b-k|≤2*μ*r := by
  have hF : |interfaceFactor A B y b-1|≤1/4 :=
    (interfaceFactor_difference hA hB hy hb).trans (by linarith)
  have hμb : |μ*b|≤μ*r := by
    rw [abs_mul,abs_of_nonneg hμ]
    exact mul_le_mul_of_nonneg_left hb hμ
  have hkr : |k-μ*b|≤2*μ*r := (abs_sub _ _).trans (by linarith)
  have hsplit : interfaceBranch μ k A B y b-k=
      -(μ*b)+(k-μ*b)*(interfaceFactor A B y b-1) := by unfold interfaceBranch;ring
  rw [hsplit]
  calc
    _ ≤ |μ*b|+|k-μ*b| * |interfaceFactor A B y b-1| := by
      simpa only [abs_neg,abs_mul] using abs_add_le (-(μ*b)) ((k-μ*b)*(interfaceFactor A B y b-1))
    _ ≤ μ*r+(2*μ*r)*(1/4) := add_le_add hμb
      (mul_le_mul hkr hF (abs_nonneg _) (by positivity))
    _ ≤ _ := by nlinarith [mul_nonneg hμ hr0]

 theorem interfaceJoined_outer {r μ k A B C D y b : ℝ} (hr0 : 0≤r) (hr : r≤7/16)
    (hμ : 0≤μ) (hA : |A|≤1) (hB : |B|≤1) (hC : |C|≤1) (hD : |D|≤1)
    (hy : |y|≤r) (hb : |b|≤r) (hk : |k|≤μ*r) :
    |interfaceJoined μ k A B C D y b-k|≤2*μ*r := by
  rcases le_total (μ*b) k with h | h
  · rw [interfaceJoined_low h]
    exact interfaceBranch_outer hr0 hr hμ hC hD hy hb hk
  · rw [interfaceJoined_high h]
    exact interfaceBranch_outer hr0 hr hμ hA hB hy hb hk

 theorem referenceInterfaceSection_euclidean_outer_radius {r μ k A B C D : ℝ}
    (hr0 : 0≤r) (hr : r≤7/16) (hμ : 0≤μ) (hμ1 : μ≤1)
    (hA : |A|≤1) (hB : |B|≤1) (hC : |C|≤1) (hD : |D|≤1) (hk : |k|≤μ*r)
    {q : ℝ×ℝ} (hq : q∈referenceInterfaceSection r μ k A B C D) :
    dist (referenceBendPlane q) (referenceBendPlane (k,0))≤3*r := by
  obtain ⟨y,b,hy,hb,rfl⟩ := hq
  have hx : |interfaceJoined μ k A B C D y b-k|≤2*r :=
    (interfaceJoined_outer hr0 hr hμ hA hB hC hD hy hb hk).trans
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hμ1) hr0])
  have h0 := (sq_le_sq₀ (abs_nonneg _) (show 0≤2*r by positivity)).mpr hx
  have h1 := (sq_le_sq₀ (abs_nonneg y) hr0).mpr hy
  rw [sq_abs] at h0 h1
  apply (sq_le_sq₀ dist_nonneg (show 0≤3*r by positivity)).mp
  rw [referenceBendPlane_dist_sq]
  change (interfaceJoined μ k A B C D y b-k)^2+(y-0)^2≤(3*r)^2
  nlinarith

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.interfaceBranch_zero_deviation
#print axioms RicciVerification.Grushin.Wu.interfaceJoined_zero_deviation
#print axioms RicciVerification.Grushin.Wu.referenceInterfaceSection_kernel_near_axis
#print axioms RicciVerification.Grushin.Wu.referenceInterfaceSection_euclidean_kernel_ball
#print axioms RicciVerification.Grushin.Wu.interfaceBranch_outer
#print axioms RicciVerification.Grushin.Wu.interfaceJoined_outer
#print axioms RicciVerification.Grushin.Wu.referenceInterfaceSection_euclidean_outer_radius
