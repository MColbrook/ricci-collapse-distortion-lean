module

public import RicciVerification.L1SourceTileOscillation
public import RicciVerification.L1GridIncrementSplit
public import RicciVerification.L1GridTileMeasure
public import RicciVerification.L1ZeroMeanPairing
public import RicciVerification.L1SourceIncrementEnergy

/-! Actual cross-scale almost orthogonality of the genuine nonlinear
source increments. Every cell's true zero mean and support, the old
increment's actual tile oscillation, and the actual total tile area are
discharged. No pairing or squared-energy estimate is an input. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped NNReal ContDiff BigOperators ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section

lemma sourceCellIncrement_integrable (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ)
    (ij : Fin (ρ^i) × Fin (α^2*ρ^(2*i))) : Integrable (sourceCellIncrement α ρ hα hρ i ij) :=
  intrinsicIncrement_integrable ((sourceGraph α ρ hα hρ i).smooth.of_le (by simp))
    ((gridBump_contDiff _ _ _ _ ij).of_le (by simp))
    (gridBump_hasCompactSupport _ (pow_pos hρ i) (mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))) _ ij)

lemma sourceCellIncrement_support_tile (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ)
    (ij : Fin (ρ^i) × Fin (α^2*ρ^(2*i))) :
    Function.support (sourceCellIncrement α ρ hα hρ i ij) ⊆
      gridTile (sourceGraph α ρ hα hρ i) (ρ^i) (α^2*ρ^(2*i)) ij := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  apply (intrinsicIncrement_support ((sourceGraph α ρ hα hρ i).smooth.of_le (by simp))
    ((gridBump_contDiff _ _ _ _ ij).of_le (by simp))
    (gridBump_nonneg _ _ _ (show 0 ≤ 1/((α : ℝ)^2*(ρ : ℝ)^i) by positivity) ij)).trans
  exact gridBump_support_tile _ (pow_pos hρ i) (mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))) _ ij

lemma sourceStagePairing_integrable (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (m n : ℕ) :
    Integrable (fun q => sourceStageIncrement α ρ hα hρ m q*sourceStageIncrement α ρ hα hρ n q) :=
  (sourceStageIncrement_integrable α ρ hα hρ n).bdd_mul
    (sourceStageIncrement_contDiff_one α ρ hα hρ m).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun q => by
      simpa only [Real.norm_eq_abs] using sourceStageIncrement_bound C hC hβx hβz α ρ hα hρ hρ2 hscale m q))

lemma sourceCellPairing_integrable (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (m n : ℕ)
    (ij : Fin (ρ^n) × Fin (α^2*ρ^(2*n))) :
    Integrable (fun q => sourceStageIncrement α ρ hα hρ m q*sourceCellIncrement α ρ hα hρ n ij q) :=
  (sourceCellIncrement_integrable α ρ hα hρ n ij).bdd_mul
    (sourceStageIncrement_contDiff_one α ρ hα hρ m).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun q => by
      simpa only [Real.norm_eq_abs] using sourceStageIncrement_bound C hC hβx hβz α ρ hα hρ hρ2 hscale m q))

def sourcePairingCoefficient (C : ℝ) : ℝ := 15*C*(63*C+378*C^2)

/-- Genuine actual old-increment/cell pairing, retaining the actual tile
area so summing over the grid incurs no cardinal loss. -/
theorem sourceCellPairing_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (hβzz : ∀ u, |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C)
    (hβxz : ∀ u, |baseBumpSecondPartial 0 1 u| ≤ C)
    (hβxx : ∀ u, |baseBumpSecondPartial 0 0 u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (hρ3 : 2+8*C ≤ (ρ : ℝ)^3)
    {m n : ℕ} (hmn : m ≤ n) (ij : Fin (ρ^n) × Fin (α^2*ρ^(2*n))) :
    |∫ q, sourceStageIncrement α ρ hα hρ m q*sourceCellIncrement α ρ hα hρ n ij q| ≤
      (sourcePairingCoefficient C/(α : ℝ)^4)*((ρ : ℝ)^m/(ρ : ℝ)^n)*
        ((volume : Measure (ℝ × ℝ)) (gridTile (sourceGraph α ρ hα hρ n) (ρ^n) (α^2*ρ^(2*n)) ij)).toReal := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  let ψ := sourceGraph α ρ hα hρ n
  let N := ρ^n
  let M := α^2*ρ^(2*n)
  let W : ℝ := 1/(N : ℝ)
  let H : ℝ := 1/(M : ℝ)
  let q0 := intrinsicChart ψ ψ.lipschitz (cellLeft N ij.1,0) (W/2,cellLeft M ij.2+H/2)
  have hN : 0 < N := pow_pos hρ n
  have hM : 0 < M := mul_pos (pow_pos hα 2) (pow_pos hρ (2*n))
  have hW : 0 < W := by dsimp [W];positivity
  have hH : 0 < H := by dsimp [H];positivity
  have hq0 : q0 ∈ gridTile ψ N M ij := by
    refine ⟨(W/2,cellLeft M ij.2+H/2),⟨?_,?_⟩,rfl⟩
    · constructor <;> change _ < _ <;> linarith
    · constructor <;> change _ < _ <;> linarith
  have hmean : (∫ q in gridTile ψ N M ij, sourceCellIncrement α ρ hα hρ n ij q) = 0 :=
    gridCellIncrement_integral_zero ψ hN hM (show 0 ≤ 1/((α : ℝ)^2*(ρ : ℝ)^n) by positivity) ij
  have hh := zeroMean_pairing_bound
    (lt_top_iff_ne_top.mpr (gridTile_volume_ne_top ψ hN hM ij))
    (sourceCellIncrement_integrable α ρ hα hρ n ij)
    (sourceStageIncrement_contDiff_one α ρ hα hρ m).continuous.aestronglyMeasurable
    (by positivity : 0 ≤ ((63*C+378*C^2)/(α : ℝ)^2)*((ρ : ℝ)^m/(ρ : ℝ)^n))
    (sourceStageIncrement_bound C hC hβx hβz α ρ hα hρ hρ2 hscale m)
    (sourceCellIncrement_bound C hC hβx hβz α ρ hα hρ hρ2 hscale n ij)
    (sourceCellIncrement_support_tile α ρ hα hρ n ij) hmean
    (fun q hq q' hq' => sourceStageIncrement_tile_oscillation C hC hβx hβz hβzz hβxz hβxx
      α ρ hα hρ hρ2 hscale hρ3 hmn ij hq hq') q0 hq0
  have he : (((63*C+378*C^2)/(α : ℝ)^2)*((ρ : ℝ)^m/(ρ : ℝ)^n))*(15*C/(α : ℝ)^2) =
      (sourcePairingCoefficient C/(α : ℝ)^4)*((ρ : ℝ)^m/(ρ : ℝ)^n) := by
    unfold sourcePairingCoefficient
    field_simp [ha.ne',hr.ne'] <;> ring
  rwa [he] at hh

/-- Actual global cross-scale almost orthogonality, for every ordered
pair of finite source stages and actual product Lebesgue integral. -/
theorem sourceStagePairing_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (hβzz : ∀ u, |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C)
    (hβxz : ∀ u, |baseBumpSecondPartial 0 1 u| ≤ C)
    (hβxx : ∀ u, |baseBumpSecondPartial 0 0 u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (hρ3 : 2+8*C ≤ (ρ : ℝ)^3)
    {m n : ℕ} (hmn : m ≤ n) :
    |∫ q, sourceStageIncrement α ρ hα hρ m q*sourceStageIncrement α ρ hα hρ n q| ≤
      (sourcePairingCoefficient C/(α : ℝ)^4)*((ρ : ℝ)^m/(ρ : ℝ)^n) := by
  classical
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  let K : ℝ := (sourcePairingCoefficient C/(α : ℝ)^4)*((ρ : ℝ)^m/(ρ : ℝ)^n)
  have hK : 0 ≤ K := by dsimp [K,sourcePairingCoefficient];positivity
  have he : (fun q => sourceStageIncrement α ρ hα hρ m q*sourceStageIncrement α ρ hα hρ n q) =
      fun q => ∑ ij : Fin (ρ^n) × Fin (α^2*ρ^(2*n)),
        sourceStageIncrement α ρ hα hρ m q*sourceCellIncrement α ρ hα hρ n ij q := by
    funext q
    rw [sourceStageIncrement_eq_cell_sum α ρ hα hρ n q,Finset.mul_sum]
  rw [he,integral_finsetSum Finset.univ (fun ij _ => sourceCellPairing_integrable C hC hβx hβz
    α ρ hα hρ hρ2 hscale m n ij)]
  calc
    _ ≤ ∑ ij : Fin (ρ^n) × Fin (α^2*ρ^(2*n)),
        |∫ q, sourceStageIncrement α ρ hα hρ m q*sourceCellIncrement α ρ hα hρ n ij q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ij : Fin (ρ^n) × Fin (α^2*ρ^(2*n)), K*
        ((volume : Measure (ℝ × ℝ)) (gridTile (sourceGraph α ρ hα hρ n) (ρ^n) (α^2*ρ^(2*n)) ij)).toReal :=
      Finset.sum_le_sum (fun ij _ => sourceCellPairing_bound C hC hβx hβz hβzz hβxz hβxx
        α ρ hα hρ hρ2 hscale hρ3 hmn ij)
    _ = K*(∑ ij : Fin (ρ^n) × Fin (α^2*ρ^(2*n)),
        ((volume : Measure (ℝ × ℝ)) (gridTile (sourceGraph α ρ hα hρ n) (ρ^n) (α^2*ρ^(2*n)) ij)).toReal) := by
      rw [Finset.mul_sum]
    _ ≤ K*1 := mul_le_mul_of_nonneg_left
      (gridTile_real_volume_sum _ (pow_pos hρ n) (mul_pos (pow_pos hα 2) (pow_pos hρ (2*n)))) hK
    _ = _ := by dsimp [K];ring

#print axioms sourceCellIncrement_support_tile
#print axioms sourceCellPairing_integrable
#print axioms sourceCellPairing_bound
#print axioms sourceStagePairing_bound

end
end RicciVerification.L1Endpoint
