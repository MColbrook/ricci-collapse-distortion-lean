module

public import RicciVerification.L1GraphPeriodization
public import RicciVerification.L1SourceHeight
public import Mathlib.Algebra.Order.Floor.Ring

/-! Exact fundamental-domain values and quantitative height of the
actual smooth torus graphs. Integer periodicity, not a representative
choice or assumed torus bound, reduces every value to the original
source graph on its true unit square. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set
namespace RicciVerification.L1Endpoint
noncomputable section

lemma graphPeriodize_eq_fract (ψ : CompactGraph) (q : ℝ × ℝ) :
    graphPeriodize ψ q = ψ (Int.fract q.1,Int.fract q.2) := by
  have hx := (graphPeriodize_periodic_x ψ q.2).int_mul (⌊q.1⌋ : ℤ) (Int.fract q.1)
  have hz := (graphPeriodize_periodic_z ψ (Int.fract q.1)).int_mul (⌊q.2⌋ : ℤ) (Int.fract q.2)
  simp only [mul_one,Int.fract_add_floor] at hx hz
  exact hx.trans (hz.trans (graphPeriodize_eq_unit ψ
    ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩⟩))

/-- The descended actual graph retains every uniform bound of the
original genuine compact graph, with exactly the same constant. -/
theorem torusGraph_height (ψ : CompactGraph) {B : ℝ} (hB : ∀ q, |ψ q| ≤ B)
    (q : PeriodCircle × PeriodCircle) : |torusGraph ψ q| ≤ B := by
  rcases q with ⟨x,z⟩
  refine Quotient.inductionOn' x ?_
  intro x
  refine Quotient.inductionOn' z ?_
  intro z
  rw [torusGraph_coe,graphPeriodize_eq_fract]
  exact hB _

lemma torusGraph_nonnegative (ψ : CompactGraph) (q : PeriodCircle × PeriodCircle) :
    0 ≤ torusGraph ψ q := by
  rcases q with ⟨x,z⟩
  refine Quotient.inductionOn' x ?_
  intro x
  refine Quotient.inductionOn' z ?_
  intro z
  rw [torusGraph_coe,graphPeriodize_eq_fract]
  exact ψ.nonnegative _

/-- Actual source torus graph height at every finite stage, uniform in
rho≥2 and independent of the number of grid cells or stages. -/
theorem sourceTorusGraph_height (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (i : ℕ) (q : PeriodCircle × PeriodCircle) :
    |torusGraph (sourceGraph α ρ hα hρ i) q| ≤ 2/(α : ℝ)^2 :=
  torusGraph_height _ (sourceGraph_height α ρ hα hρ hρ2 i) q

#print axioms graphPeriodize_eq_fract
#print axioms torusGraph_height
#print axioms torusGraph_nonnegative
#print axioms sourceTorusGraph_height

end
end RicciVerification.L1Endpoint
