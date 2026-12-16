module

public import RicciVerification.BlowdownCoefficients
public import RicciVerification.WarpAlgebra
public import RicciVerification.CompactFibreWeights

/-! Kernel-checked disappearance of the exact Heisenberg coupling and of
spherical fibre sizes in the source fixed-basepoint blowdown. These are
necessary quantitative inputs, not an assumed pointed GH convergence. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 theorem coupling_square (R : ℝ) : coupling R^2=R^2/(4*paperU R*paperL R) := by
  have he : coupling R=R*(paperB R/(paperA R)^2) := by unfold coupling; ring
  rw [he,mul_pow,paper_structure_square]
  ring

 theorem coupling_le_log_power {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ coupling R ∧ coupling R≤paperL R^(-(1:ℝ)/2) := by
  have hc : 0 ≤ coupling R := div_nonneg (mul_nonneg hR (paperB_pos R).le) (sq_nonneg _)
  have hp := paperL_pos R
  have hU := paperU_pos R
  have hs : (paperL R^(-(1:ℝ)/2))^2=(paperL R)⁻¹ := by
    rw [←Real.rpow_mul_natCast hp.le]
    norm_num [Real.rpow_neg_one]
  refine ⟨hc,le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_⟩
  rw [hs,coupling_square]
  apply (div_le_iff₀ (by positivity : 0 < 4*paperU R*paperL R)).mpr
  have hInv : (paperL R)⁻¹*(4*paperU R*paperL R)=4*paperU R := by
    field_simp
  rw [hInv]
  unfold paperU
  nlinarith [sq_nonneg R]

 theorem coupling_tendsto_zero : Tendsto coupling atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => paperL R^(-(1:ℝ)/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp paperL_tendsto_atTop
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    exact (coupling_le_log_power hR).1
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    exact (coupling_le_log_power hR).2

 /-- Exact spherical section error from the source projection argument. -/
 def sphericalError (T R : ℝ) : ℝ := Real.pi*paperF (R*T)/R

 theorem sphericalError_tendsto_zero {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (sphericalError T) atTop (𝓝 0) := by
  have hb : ∀ᶠ R : ℝ in atTop,
      (paperF (R*T)/R)^2≤T/R := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    have hf := Compact.paperF_square_le_abs (R*T)
    rw [abs_of_nonneg (mul_nonneg hR.le hT)] at hf
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
    have he : (T/R)*R^2=R*T := by field_simp <;> ring
    rw [he]
    exact hf
  have ht : Tendsto (fun R : ℝ => T/R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul T
  have hs : Tendsto (fun R : ℝ => (paperF (R*T)/R)^2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ => sq_nonneg _)) hb ht
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  have he : ∀ᶠ R : ℝ in atTop,
      Real.sqrt ((paperF (R*T)/R)^2)=paperF (R*T)/R := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact Real.sqrt_sq (div_nonneg (paperF_nonneg (mul_nonneg hR.le hT)) hR.le)
  have hf : Tendsto (fun R : ℝ => paperF (R*T)/R) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hroot.congr' he
  unfold sphericalError
  simpa only [mul_div_assoc,mul_zero] using hf.const_mul Real.pi

#print axioms coupling_square
#print axioms coupling_tendsto_zero
#print axioms sphericalError_tendsto_zero

end
end RicciVerification.Blowdown
