module

public import RicciVerification.BanachLsNonembedding

/-! Concrete universal scalar Ls consequences in the original norm.
The positive lower constant is chosen before the measure space and all
source parameters. The actual scalar Ls measure space is unrestricted. -/
@[expose] public section
open scoped ENNReal ContDiff Manifold
universe u
namespace RicciVerification.LsSubmission
noncomputable section

/-- The full sharp finite lower power for every finite scalar 1<s<infinity. -/
theorem finite_ls_lower (s : ℝ≥0∞) (hs1 : 1 < s.toReal) (hsTop : s ≠ (∞ : ℝ≥0∞)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (α : Type u) [MeasurableSpace α] (μ : MeasureTheory.Measure α)
        (p m n : ℕ), 9 ≤ p → (m = 1 ∨ m = 2) → 2 ≤ n →
      ∀ (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Cartesian.Space p m) ∞
          (Cartesian.Space p m)
          (fun z : Cartesian.Space p m => TangentSpace 𝓘(ℝ, Cartesian.Space p m) z))
        (d : MetricSpace (Cartesian.Space p m)), Cartesian.IsPaperMetric p m g d →
      ∀ (f : {z : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
          z = LatticeData.dilatedPoint p n h} → MeasureTheory.Lp ℝ s μ)
        (D a : ℝ), 0 < a →
      (∀ x y, a * @dist (Cartesian.Space p m) d.toDist x.val y.val ≤ ‖f y-f x‖ ∧
        ‖f y-f x‖ ≤ D * a * @dist (Cartesian.Space p m) d.toDist x.val y.val) →
      c * Real.log (n : ℝ)^(max 0 (1/max 2 s.toReal-(1 : ℝ)/4)) ≤ D := by
  letI : Fact (1 ≤ s) := ⟨(ENNReal.toReal_le_toReal (by norm_num) hsTop).mp
    (by simpa using hs1.le)⟩
  refine ⟨BanachSubmission.sharpLsLowerConstant s,
    BanachSubmission.sharpLsLowerConstant_pos hs1, ?_⟩
  intro α _ μ p m n hp hm hn g d hg f D a ha hmap
  exact BanachSubmission.source_finite_ls_lower μ hs1 hsTop hp hm hn g d hg f ha hmap

/-- No quasi-isometric embedding into any scalar real Ls, for 1<s<4. -/
theorem ls_no_quasi_isometry {α : Type u} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {s : ℝ≥0∞} (hs1 : 1 < s.toReal) (hs4 : s.toReal < 4) (hsTop : s ≠ (∞ : ℝ≥0∞))
    {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Cartesian.Space p m) ∞
      (Cartesian.Space p m)
      (fun z : Cartesian.Space p m => TangentSpace 𝓘(ℝ, Cartesian.Space p m) z))
    (d : MetricSpace (Cartesian.Space p m)) (hg : Cartesian.IsPaperMetric p m g d) :
    ¬ ∃ (f : Cartesian.Space p m → MeasureTheory.Lp ℝ s μ) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      ∀ x y, @dist (Cartesian.Space p m) d.toDist x y/A-B ≤ ‖f y-f x‖ ∧
        ‖f y-f x‖ ≤ A * @dist (Cartesian.Space p m) d.toDist x y+B := by
  letI : Fact (1 ≤ s) := ⟨(ENNReal.toReal_le_toReal (by norm_num) hsTop).mp
    (by simpa using hs1.le)⟩
  exact BanachSubmission.source_no_quasi_isometric_ls μ hs1 hs4 hsTop hp hm g d hg

#print axioms finite_ls_lower
#print axioms ls_no_quasi_isometry

end
end RicciVerification.LsSubmission
