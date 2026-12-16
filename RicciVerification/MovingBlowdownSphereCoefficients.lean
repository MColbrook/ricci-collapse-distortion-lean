module

public import RicciVerification.MovingBlowdownCoefficients

/-! Actual spherical coefficients for finite positive escaping radii.
The original f(r+R*u)/R converges uniformly on compact radial windows
to the prescribed sigma. Its eventual two-sided squared factor bounds
are proved numerically in the kernel; no metric limit is assumed. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 def movingSphereModel (z : (MovingParameter × ℝ) × ℝ) : ℝ :=
    z.1.2*sphericalModel (movingInput (z.1.1,z.2))

 theorem movingSphereModel_continuousAt {σ u : ℝ} :
    ContinuousAt movingSphereModel ((0,σ),u) := by
  have ha : ContinuousAt (fun z : (MovingParameter × ℝ) × ℝ =>
      movingInput (z.1.1,z.2)) ((0,σ),u) := by unfold movingInput;fun_prop
  have hm : ContinuousAt sphericalModel (movingInput ((0 : MovingParameter),u)) := by
    rw [movingInput_zero]
    exact sphericalModel_continuousAt_one
  exact continuousAt_fst.snd.mul (hm.comp (f := fun z : (MovingParameter × ℝ) × ℝ =>
    movingInput (z.1.1,z.2)) (x := ((0,σ),u)) ha)

 theorem movingSphereRatio_uniform {ι : Type*} {l : Filter ι} {r scale : ι → ℝ} {σ : ℝ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hf : Tendsto (fun i => paperF (r i)/scale i) l (𝓝 σ))
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i u => paperF (r i+scale i*u)/scale i) (fun _ => σ) l K := by
  have ht := (movingState_tendsto hr hrel).prodMk_nhds hf
  have hh := hK.tendstoUniformlyOn_of_continuousAt
    (Φ := fun z u => movingSphereModel (z,u)) (q := ((0 : MovingParameter),σ))
    (fun u _ => movingSphereModel_continuousAt (σ := σ) (u := u))
  have hs : TendstoUniformlyOn
      (fun i u => movingSphereModel (((movingState r scale i),paperF (r i)/scale i),u))
      (fun u => movingSphereModel ((0,σ),u)) l K := fun U hU => ht (hh U hU)
  have hz (u : ℝ) : movingSphereModel ((0,σ),u)=σ := by
    simp only [movingSphereModel,movingInput_zero]
    norm_num [sphericalModel,unitRatio]
  have hc : TendstoUniformlyOn (fun i u => paperF (r i+scale i*u)/scale i)
      (fun u => movingSphereModel ((0,σ),u)) l K := hs.congr (by
    filter_upwards [hr.eventually (eventually_gt_atTop (0 : ℝ))] with i hi u _
    simp only [movingSphereModel,movingInput,movingState,sphericalModel_eq hi.ne',
      sphericalRatio,movingRadius_identity hi.ne']
    by_cases hR : scale i=0
    · simp [hR]
    · field_simp [hR,(paperF_pos hi).ne'])
  exact hc.congr_right (fun u _ => hz u)

 theorem movingSphereRatio_eventually_factor {ι : Type*} {l : Filter ι} {r scale : ι → ℝ} {σ C : ℝ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hf : Tendsto (fun i => paperF (r i)/scale i) l (𝓝 σ))
    (hσ : 0<σ) (hC : 1<C) {K : Set ℝ} (hK : IsCompact K) :
    ∀ᶠ i in l,∀u∈K,
      (paperF (r i+scale i*u)/scale i)^2≤C^2*σ^2 ∧
      σ^2≤C^2*(paperF (r i+scale i*u)/scale i)^2 := by
  have hC0 : 0<C := by linarith
  have hdiv : σ/C<σ := (div_lt_iff₀ hC0).mpr (by nlinarith only [hC,hσ])
  have hright : σ<C*σ := by nlinarith only [hC,hσ]
  let δ : ℝ := min (σ-σ/C) (C*σ-σ)
  have hδ : 0<δ := lt_min (by linarith) (by linarith)
  have he : ∀ᶠ i in l,∀u∈K,dist σ (paperF (r i+scale i*u)/scale i)<δ :=
    (Metric.uniformity_basis_dist.tendstoUniformlyOn_iff_of_uniformity).mp
      (movingSphereRatio_uniform hr hrel hf hK) δ hδ
  filter_upwards [he] with i hi u hu
  have hh := hi u hu
  rw [Real.dist_eq,abs_sub_comm] at hh
  have hlo : σ/C≤paperF (r i+scale i*u)/scale i := by
    have hl := (abs_lt.mp hh).1
    have hm : δ≤σ-σ/C := min_le_left _ _
    linarith
  have hup : paperF (r i+scale i*u)/scale i≤C*σ := by
    have hl := (abs_lt.mp hh).2
    have hm : δ≤C*σ-σ := min_le_right _ _
    linarith
  have hnonneg : 0≤paperF (r i+scale i*u)/scale i := (div_pos hσ hC0).le.trans hlo
  have hlmul : σ≤C*(paperF (r i+scale i*u)/scale i) := by
    have h := (div_le_iff₀ hC0).mp hlo
    nlinarith only [h]
  constructor
  · have h := (sq_le_sq₀ hnonneg (mul_nonneg hC0.le hσ.le)).mpr hup
    simpa only [mul_pow] using h
  · have h := (sq_le_sq₀ hσ.le (mul_nonneg hC0.le hnonneg)).mpr hlmul
    simpa only [mul_pow] using h

#print axioms movingSphereModel_continuousAt
#print axioms movingSphereRatio_uniform
#print axioms movingSphereRatio_eventually_factor
end
end RicciVerification.Blowdown