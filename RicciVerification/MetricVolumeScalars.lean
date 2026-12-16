module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pure positive-scalar estimates for actual diameter normalization. -/
@[expose] public section
namespace RicciVerification.Geometry

 theorem normalized_volume_factors {S D : ℝ} (hS : 0 < S) (hD : 0 < D)
    (hlower : Real.pi*S ≤ D) :
    (D⁻¹)^2*S^2 ≤ (Real.pi⁻¹)^2 ∧
      (D⁻¹)^2*S ≤ ((Real.pi*Real.sqrt S)⁻¹)^2 := by
  have hsq := pow_le_pow_left₀ (mul_pos Real.pi_pos hS).le hlower 2
  have hP : (D⁻¹)^2*S^2 ≤ (Real.pi⁻¹)^2 := by
    calc
      _ = S^2/D^2 := by ring
      _ ≤ 1/Real.pi^2 := by
        apply (div_le_div_iff₀ (sq_pos_of_pos hD) (sq_pos_of_pos Real.pi_pos)).mpr
        nlinarith only [hsq]
      _ = _ := by ring
  refine ⟨hP, ?_⟩
  have he : ((Real.pi*Real.sqrt S)⁻¹)^2 = (Real.pi⁻¹)^2/S := by
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hS).ne', hS.ne']
    nlinarith only [Real.sq_sqrt hS.le]
  rw [he]
  calc
    _ = ((D⁻¹)^2*S^2)/S := by field_simp [hS.ne', hD.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hP hS.le

#print axioms normalized_volume_factors

end RicciVerification.Geometry
