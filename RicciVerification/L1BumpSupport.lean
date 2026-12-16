module

public import RicciVerification.L1Bump
public import RicciVerification.L1IntrinsicDerivative
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-! True topological support of the fixed concrete C∞ bump and its
actual first/second partials. The closed radius1/4 support is strictly
inside the unit square; generic nonnegative functions do not suffice for
second-derivative support, so the actual bump is used here. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Metric
namespace RicciVerification.L1Endpoint
noncomputable section

lemma baseBumpFunction_tsupport_unit : tsupport baseBumpFunction ⊆
    Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  change tsupport (fun q : ℝ × ℝ => baseBump q) ⊆ _
  rw [baseBump.tsupport_eq]
  intro q hq
  have hh : |q.1-1/2| ≤ 1/4 ∧ |q.2-1/2| ≤ 1/4 := by
    simpa only [mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff,baseBump] using hq
  rcases abs_le.mp hh.1 with ⟨h1,h2⟩
  rcases abs_le.mp hh.2 with ⟨h3,h4⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma baseBumpPartial_tsupport_unit (i : Fin 2) : tsupport (baseBumpPartial i) ⊆
    Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
  (tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := baseBumpFunction) (bumpDirection i)).trans
    baseBumpFunction_tsupport_unit

lemma baseBumpSecondPartial_tsupport_unit (i j : Fin 2) : tsupport (baseBumpSecondPartial i j) ⊆
    Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
  (tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := baseBumpPartial i) (bumpDirection j)).trans
    (baseBumpPartial_tsupport_unit i)

/-- Actual base first and second vertical derivatives both vanish
outside the open unit square, including every boundary point. -/
theorem baseBump_vertical_derivatives_zero_off {q : ℝ × ℝ}
    (hq : q ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    graphVerticalDerivative baseBumpFunction q = 0 ∧
      graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) q = 0 := by
  have h1 : baseBumpPartial 1 q = 0 := by
    by_contra hh
    exact hq (baseBumpPartial_tsupport_unit 1 (subset_tsupport _ hh))
  have h2 : baseBumpSecondPartial 1 1 q = 0 := by
    by_contra hh
    exact hq (baseBumpSecondPartial_tsupport_unit 1 1 (subset_tsupport _ hh))
  constructor
  · simpa [graphVerticalDerivative,baseBumpPartial,bumpDirection] using h1
  · have he : baseBumpPartial 1 = graphVerticalDerivative baseBumpFunction := by
      funext w
      simp [baseBumpPartial,bumpDirection,graphVerticalDerivative]
    simpa only [baseBumpSecondPartial,he,bumpDirection,show (1 : Fin 2) ≠ 0 by decide,
      ite_false,graphVerticalDerivative] using h2

#print axioms baseBumpFunction_tsupport_unit
#print axioms baseBumpSecondPartial_tsupport_unit
#print axioms baseBump_vertical_derivatives_zero_off

end
end RicciVerification.L1Endpoint
