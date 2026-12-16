module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-! Checked scalar flow-curve integration used for the actual X cut.
The generic hypotheses are actual derivatives, continuity and actual
product integrability, all to be discharged for the displayed source
flow. FTC, Bochner norm domination and Fubini prove the estimate; no
metric, perimeter or Poincare conclusion is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set MeasureTheory
namespace RicciVerification.L1Endpoint
noncomputable section

/-- Genuine L1 change of a scalar family is bounded by the integrated
norm of its genuine velocity. Product integrability is explicit. -/
theorem curve_integral_norm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (F V : ℝ → Ω → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hd : ∀ w s, HasDerivAt (fun r => F r w) (V s w) s)
    (hc : ∀ w, Continuous (fun s => V s w))
    (hF : Integrable (fun w => F t w-F 0 w) μ)
    (hV : Integrable (fun p : Ω × ℝ => V p.2 p.1) (μ.prod (volume.restrict (Ioc (0 : ℝ) t)))) :
    (∫ w, ‖F t w-F 0 w‖ ∂μ) ≤ ∫ s in Ioc (0 : ℝ) t, (∫ w, ‖V s w‖ ∂μ) := by
  have hpoint (w : Ω) : ‖F t w-F 0 w‖ ≤ ∫ s in Ioc (0 : ℝ) t, ‖V s w‖ := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hd w s) ((hc w).intervalIntegrable 0 t)
    have hb := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun s => V s w) ht
    rw [he,intervalIntegral.integral_of_le ht] at hb
    exact hb
  calc
    _ ≤ ∫ w, (∫ s in Ioc (0 : ℝ) t, ‖V s w‖) ∂μ :=
      integral_mono hF.norm hV.norm.integral_prod_left hpoint
    _ = _ := integral_integral_swap hV.norm

/-- A genuine uniform bound for each actual velocity integral gives the
actual time-length bound. The zero-length interval is covered too. -/
theorem curve_integral_norm_le_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (F V : ℝ → Ω → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hd : ∀ w s, HasDerivAt (fun r => F r w) (V s w) s)
    (hc : ∀ w, Continuous (fun s => V s w))
    (hF : Integrable (fun w => F t w-F 0 w) μ)
    (hV : Integrable (fun p : Ω × ℝ => V p.2 p.1) (μ.prod (volume.restrict (Ioc (0 : ℝ) t))))
    (C : ℝ) (hC : ∀ s ∈ Ioc (0 : ℝ) t, (∫ w, ‖V s w‖ ∂μ) ≤ C) :
    (∫ w, ‖F t w-F 0 w‖ ∂μ) ≤ t*C := by
  have hi := hV.norm.integral_prod_right
  have hconst : Integrable (fun _ : ℝ => C) (volume.restrict (Ioc (0 : ℝ) t)) := integrable_const _
  calc
    _ ≤ ∫ s in Ioc (0 : ℝ) t, (∫ w, ‖V s w‖ ∂μ) :=
      curve_integral_norm_le F V t ht hd hc hF hV
    _ ≤ ∫ _s in Ioc (0 : ℝ) t, C := by
      apply integral_mono_ae hi hconst
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hC s hs
    _ = _ := by
      rw [integral_const]
      simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
        ENNReal.toReal_ofReal ht,smul_eq_mul]

#print axioms curve_integral_norm_le
#print axioms curve_integral_norm_le_const

end
end RicciVerification.L1Endpoint
