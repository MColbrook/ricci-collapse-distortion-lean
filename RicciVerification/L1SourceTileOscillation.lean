module

public import RicciVerification.L1SourceIncrementIntrinsic
public import RicciVerification.L1SourceTailHeight
public import RicciVerification.L1CharacteristicOscillation

/-! Actual cross-scale oscillation of an old nonlinear increment on a
later source characteristic tile. The genuine change of graph fields,
proved finite tail height and actual jets discharge every oscillation
hypothesis. This does not yet assert an integral pairing bound. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma characteristicTile_witness_independent (ψ : ℝ × ℝ → ℝ) {K K' : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψ' : LipschitzWith K' ψ) (x W z H : ℝ) :
    characteristicTile ψ hψ x W z H = characteristicTile ψ hψ' x W z H := by
  unfold characteristicTile
  apply congrArg (fun F : (ℝ × ℝ) → (ℝ × ℝ) => F '' (Ioo (0 : ℝ) W ×ˢ Ioo z (z+H)))
  funext st
  exact congrArg (fun e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) => e st)
    (intrinsicChart_witness_independent ψ hψ hψ' (x,0))

/-- Actual adapted old increment in any later genuine source field. -/
theorem sourceStageIncrement_laterField_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (hβzz : ∀ u, |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C)
    (hβxz : ∀ u, |baseBumpSecondPartial 0 1 u| ≤ C)
    (hβxx : ∀ u, |baseBumpSecondPartial 0 0 u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (hρ3 : 2+8*C ≤ (ρ : ℝ)^3)
    {m n : ℕ} (hmn : m ≤ n) (q : ℝ × ℝ) :
    |graphIntrinsicDerivative (sourceGraph α ρ hα hρ n) (sourceStageIncrement α ρ hα hρ m) q| ≤
      (43*C+322*C^2)*(ρ : ℝ)^m/(α : ℝ)^2 := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hI := sourceStageIncrement_intrinsic_bound C hC hβx hβz hβzz hβxz hβxx
    α ρ hα hρ hρ2 hscale hρ3 m q
  have hZ := sourceStageIncrement_vertical_bound C hC hβx hβz hβzz hβxz
    α ρ hα hρ hρ2 hscale hρ3 m q
  have htail : |sourceGraph α ρ hα hρ m q-sourceGraph α ρ hα hρ n q| ≤
      2/((α : ℝ)^2*(ρ : ℝ)^m) := by
    rw [abs_sub_comm]
    exact sourceGraph_height_difference α ρ hα hρ hρ2 hmn q
  rw [graphIntrinsicDerivative_change_field (sourceGraph α ρ hα hρ n)
    (sourceGraph α ρ hα hρ m)]
  calc
    _ ≤ |graphIntrinsicDerivative (sourceGraph α ρ hα hρ m) (sourceStageIncrement α ρ hα hρ m) q|+
        |sourceGraph α ρ hα hρ m q-sourceGraph α ρ hα hρ n q| *
          |graphVerticalDerivative (sourceStageIncrement α ρ hα hρ m) q| := by
      simpa only [abs_mul] using abs_add_le
        (graphIntrinsicDerivative (sourceGraph α ρ hα hρ m) (sourceStageIncrement α ρ hα hρ m) q)
        ((sourceGraph α ρ hα hρ m q-sourceGraph α ρ hα hρ n q)*
          graphVerticalDerivative (sourceStageIncrement α ρ hα hρ m) q)
    _ ≤ (23*C+266*C^2)*(ρ : ℝ)^m/(α : ℝ)^2+
        (2/((α : ℝ)^2*(ρ : ℝ)^m))*((10*C+28*C^2)*(ρ : ℝ)^(2*m)) :=
      add_le_add hI (mul_le_mul htail hZ (abs_nonneg _) (by positivity))
    _ = _ := by
      rw [show 2*m = m+m by omega,pow_add]
      field_simp [ha.ne',hr.ne'] <;> ring

/-- Actual decay rho^(m-n) of the old increment's oscillation on every
later genuine characteristic cell. No point, tile or field is replaced
by an abstract partition witness. -/
theorem sourceStageIncrement_tile_oscillation (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (hβzz : ∀ u, |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C)
    (hβxz : ∀ u, |baseBumpSecondPartial 0 1 u| ≤ C)
    (hβxx : ∀ u, |baseBumpSecondPartial 0 0 u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (hρ3 : 2+8*C ≤ (ρ : ℝ)^3)
    {m n : ℕ} (hmn : m ≤ n) (ij : Fin (ρ^n) × Fin (α^2*ρ^(2*n)))
    {w w' : ℝ × ℝ}
    (hw : w ∈ characteristicTile (sourceGraph α ρ hα hρ n) (sourceGraph α ρ hα hρ n).lipschitz
      (cellLeft (ρ^n) ij.1) (1/((ρ^n : ℕ) : ℝ))
      (cellLeft (α^2*ρ^(2*n)) ij.2) (1/((α^2*ρ^(2*n) : ℕ) : ℝ)))
    (hw' : w' ∈ characteristicTile (sourceGraph α ρ hα hρ n) (sourceGraph α ρ hα hρ n).lipschitz
      (cellLeft (ρ^n) ij.1) (1/((ρ^n : ℕ) : ℝ))
      (cellLeft (α^2*ρ^(2*n)) ij.2) (1/((α^2*ρ^(2*n) : ℕ) : ℝ))) :
    |sourceStageIncrement α ρ hα hρ m w-sourceStageIncrement α ρ hα hρ m w'| ≤
      ((63*C+378*C^2)/(α : ℝ)^2)*((ρ : ℝ)^m/(ρ : ℝ)^n) := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hr1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (show 1 ≤ ρ by omega)
  let ψ := sourceGraph α ρ hα hρ n
  let K : ℝ≥0 := ⟨sourceLipScale C ρ n,sourceLipScale_nonneg hC ρ n⟩
  have hψ := sourceGraph_lipschitz C hC hβx hβz α ρ hα hρ hρ2 hscale n
  have hsize : (K : ℝ)*(1/((ρ^n : ℕ) : ℝ)) ≤ Real.log 2 := by
    rw [mul_one_div,Nat.cast_pow]
    change sourceLipScale C ρ n/(ρ : ℝ)^n ≤ _
    rw [sourceLipScale_div C hρ]
    exact hscale
  have hwK := hw
  have hwK' := hw'
  rw [characteristicTile_witness_independent ψ ψ.lipschitz hψ] at hwK hwK'
  have hh := characteristicTile_function_oscillation ψ (sourceStageIncrement α ρ hα hρ m) hψ
    ((sourceStageIncrement_contDiff_one α ρ hα hρ m).differentiable (by norm_num))
    (I := (43*C+322*C^2)*(ρ : ℝ)^m/(α : ℝ)^2)
    (Z := (10*C+28*C^2)*(ρ : ℝ)^(2*m)) (by positivity) (by positivity)
    (by positivity : 0 < 1/((ρ^n : ℕ) : ℝ))
    (by positivity : 0 < 1/((α^2*ρ^(2*n) : ℕ) : ℝ))
    (sourceStageIncrement_laterField_bound C hC hβx hβz hβzz hβxz hβxx
      α ρ hα hρ hρ2 hscale hρ3 hmn)
    (sourceStageIncrement_vertical_bound C hC hβx hβz hβzz hβxz
      α ρ hα hρ hρ2 hscale hρ3 m)
    hsize (cellLeft (ρ^n) ij.1) (cellLeft (α^2*ρ^(2*n)) ij.2) hwK hwK'
  let t : ℝ := (ρ : ℝ)^m/(ρ : ℝ)^n
  have ht0 : 0 ≤ t := by dsimp [t];positivity
  have ht1 : t ≤ 1 := (div_le_one (pow_pos hr n)).2 (pow_le_pow_right₀ hr1 hmn)
  have ht2 : t^2 ≤ t := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have he : (43*C+322*C^2)*(ρ : ℝ)^m/(α : ℝ)^2*(1/((ρ^n : ℕ) : ℝ))+
      2*((10*C+28*C^2)*(ρ : ℝ)^(2*m))*(1/((α^2*ρ^(2*n) : ℕ) : ℝ)) =
      ((43*C+322*C^2)/(α : ℝ)^2)*t+(2*(10*C+28*C^2)/(α : ℝ)^2)*t^2 := by
    dsimp [t]
    push_cast
    rw [show 2*m = m+m by omega,show 2*n = n+n by omega,pow_add,pow_add]
    field_simp [ha.ne',hr.ne'] <;> ring
  rw [he] at hh
  calc
    _ ≤ ((43*C+322*C^2)/(α : ℝ)^2)*t+(2*(10*C+28*C^2)/(α : ℝ)^2)*t^2 := hh
    _ ≤ ((43*C+322*C^2)/(α : ℝ)^2)*t+(2*(10*C+28*C^2)/(α : ℝ)^2)*t :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ht2 (by positivity))
    _ = _ := by dsimp [t];ring

#print axioms characteristicTile_witness_independent
#print axioms sourceStageIncrement_laterField_bound
#print axioms sourceStageIncrement_tile_oscillation

end
end RicciVerification.L1Endpoint
