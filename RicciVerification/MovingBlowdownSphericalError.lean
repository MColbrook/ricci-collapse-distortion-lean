module

public import RicciVerification.MovingBlowdownCoefficients

/-! Vanishing actual spherical-fibre error in the escaping regime with
f(r_i)/R_i tending to zero. This uses the original f, including its
normalization, and its proved relative variation on a bounded window. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 def movingSphericalError (r R T : ℝ) : ℝ := Real.pi*paperF (r+R*T)/R

 theorem movingSphericalError_tendsto_zero {ι : Type*} {l : Filter ι} {r scale : ι → ℝ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hf : Tendsto (fun i => paperF (r i)/scale i) l (𝓝 0)) (T : ℝ) :
    Tendsto (fun i => movingSphericalError (r i) (scale i) T) l (𝓝 0) := by
  have hratio := (moving_sphericalRatio_uniform hr hrel (isCompact_singleton : IsCompact ({T} : Set ℝ))).tendsto_at
    (Set.mem_singleton T)
  have hp : Tendsto (fun i => Real.pi*((paperF (r i+scale i*T)/paperF (r i))*(paperF (r i)/scale i)))
      l (𝓝 (Real.pi*(1*0))) := tendsto_const_nhds.mul (hratio.mul hf)
  have he : ∀ᶠ i in l,
      Real.pi*((paperF (r i+scale i*T)/paperF (r i))*(paperF (r i)/scale i))=
        movingSphericalError (r i) (scale i) T := by
    filter_upwards [hr.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
    unfold movingSphericalError
    by_cases hR : scale i=0
    · simp [hR]
    · field_simp [(paperF_pos hi).ne',hR]
  simpa only [mul_zero] using hp.congr' he

#print axioms movingSphericalError_tendsto_zero
end
end RicciVerification.Blowdown