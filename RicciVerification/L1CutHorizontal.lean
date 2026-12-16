module

public import RicciVerification.L1SmoothedHorizontal
import Mathlib.Tactic.Abel

/-! Genuine inverse symmetry and all-real horizontal cut bounds. These
are proved for the actual invariant cut map and actual source action;
no abstract invariant pseudometric assumption is introduced. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory
open scoped NNReal ContDiff ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- The actual graph-cut norm is invariant under source group inversion. -/
theorem graphMap_norm_inv (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) (g : HeisenbergPoint 1) :
    ‖graphMap ψ hψ hB (heisenbergInv g)‖ = ‖graphMap ψ hψ hB g‖ := by
  have hmp : MeasurePreserving (actionMeasurableEquiv g) stateMeasure stateMeasure :=
    action_measurePreserving g
  have he (w : State) : actionMeasurableEquiv g w = action g w := rfl
  have hd (w : State) : graphDifference ψ (heisenbergInv g) (action g w) =
      -graphDifference ψ g w := by
    rw [graphDifference,action_inv_cancel,graphDifference]
    ring
  calc
    _ = ∫ w : State, ‖graphDifference ψ (heisenbergInv g) w‖ ∂stateMeasure :=
      L1.norm_of_fun_eq_integral_norm (graphDifference_integrable ψ hψ hB _)
    _ = ∫ w : State, ‖graphDifference ψ (heisenbergInv g) (action g w)‖ ∂stateMeasure := by
      symm
      simpa only [he] using hmp.integral_comp'
        (fun w : State => ‖graphDifference ψ (heisenbergInv g) w‖)
    _ = ∫ w : State, ‖graphDifference ψ g w‖ ∂stateMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun w => by
        change ‖graphDifference ψ (heisenbergInv g) (action g w)‖ = ‖graphDifference ψ g w‖
        rw [hd,norm_neg])
    _ = _ := (L1.norm_of_fun_eq_integral_norm (graphDifference_integrable ψ hψ hB _)).symm

/-- Genuine subadditivity of the actual cut norm under the actual law. -/
theorem graphMap_norm_mul_le (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) (g h : HeisenbergPoint 1) :
    ‖graphMap ψ hψ hB (heisenbergMul g h)‖ ≤
      ‖graphMap ψ hψ hB g‖+‖graphMap ψ hψ hB h‖ := by
  have hr : ‖graphMap ψ hψ hB (heisenbergMul g h)-graphMap ψ hψ hB g‖ =
      ‖graphMap ψ hψ hB h‖ := by
    rw [graphMap_norm_sub_eq_relative ψ hψ hB,←heisenbergMul_assoc,
      heisenbergInv_mul,heisenbergIdentity_mul]
  calc
    _ = ‖graphMap ψ hψ hB g+
        (graphMap ψ hψ hB (heisenbergMul g h)-graphMap ψ hψ hB g)‖ := by
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [hr])

lemma heisenbergX_neg_as_inv (t : ℝ) :
    heisenbergX (0 : Fin 1) (-t) = heisenbergInv (heisenbergX (0 : Fin 1) t) := by
  apply HeisenbergPoint.ext
  · funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [heisenbergX,heisenbergInv,hi]
  · funext i
    simp [heisenbergX,heisenbergInv]
  · simp [heisenbergX,heisenbergInv]

/-- The genuine actual X cut estimate holds at every real source time. -/
theorem graphMap_x_norm_bound (ψ : CompactGraph) {B t : ℝ}
    (hB : ∀ q : Circle × Circle, |torusGraph ψ q| ≤ B) :
    ‖graphMap (torusGraph ψ) (torusGraph_continuous ψ).measurable hB
      (heisenbergX (0 : Fin 1) t)‖ ≤ |t| *torusIntrinsicMass ψ := by
  by_cases ht : 0 ≤ t
  · simpa only [abs_of_nonneg ht] using graphMap_x_nonneg_norm_bound ψ hB ht
  · have hn : 0 ≤ -t := by linarith
    have hb := graphMap_x_nonneg_norm_bound ψ hB hn
    rw [heisenbergX_neg_as_inv,graphMap_norm_inv] at hb
    simpa only [abs_of_neg (lt_of_not_ge ht)] using hb

#print axioms graphMap_norm_inv
#print axioms graphMap_norm_mul_le
#print axioms graphMap_x_norm_bound

end
end RicciVerification.L1Endpoint
