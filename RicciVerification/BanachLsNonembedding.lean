module

public import RicciVerification.BanachLsLower

/-! Actual scalar Ls nonembedding for every 1<s<4 and every measure space.
The low-s branch uses the genuine quadratic modulus of the original norm;
no conjugate-exponent weakening or assumed modulus appears. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open MeasureTheory
open scoped ENNReal ContDiff Manifold
namespace RicciVerification.BanachSubmission
noncomputable section
open BanachVertical

/-- The source complete manifold does not quasi-isometrically embed in
any scalar real Ls, 1<s<4, with arbitrary underlying measure space. Every
source distance is that of the supplied exact Riemannian metric d. -/
theorem source_no_quasi_isometric_ls {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs1 : 1 < s.toReal) (hs4 : s.toReal < 4)
    (hsTop : s ≠ (∞ : ℝ≥0∞)) {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Cartesian.Space p m) (∞ : ℕ∞ω)
      (Cartesian.Space p m)
      (fun z : Cartesian.Space p m => TangentSpace 𝓘(ℝ, Cartesian.Space p m) z))
    (d : MetricSpace (Cartesian.Space p m)) (hg : Cartesian.IsPaperMetric p m g d) :
    ¬ ∃ (f : Cartesian.Space p m → Lp ℝ s μ) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      ∀ x y, @dist (Cartesian.Space p m) d.toDist x y/A-B ≤ ‖f y-f x‖ ∧
        ‖f y-f x‖ ≤ A * @dist (Cartesian.Space p m) d.toDist x y+B := by
  have hs0 : s ≠ 0 := by
    intro hz
    rw [hz,ENNReal.toReal_zero] at hs1
    linarith
  by_cases h2 : s.toReal ≤ 2
  · have hκ : 0 < (s.toReal-1)/16 := by linarith
    have hP := lp_hasQuadraticPowerConvexity (V := ℝ) μ hs0 hsTop hs1 h2
    have hMod := (source_modulus_iff_powerConvexity (E := Lp ℝ s μ)
      (q := 2) (κ := (s.toReal-1)/16) (by norm_num) hκ.le).mpr hP
    exact source_no_quasi_isometric_banach (by norm_num : (2 : ℝ) ≤ 2)
      (by norm_num : (2 : ℝ) < 4) hκ hMod hp hm g d hg
  · have hq : 2 ≤ s.toReal := by linarith
    have hsENN : (2 : ℝ≥0∞) ≤ s := by
      apply (ENNReal.toReal_le_toReal (by norm_num) hsTop).mp
      simpa using hq
    have hP := scalarLp_hasPowerConvexity (𝕜 := ℝ) μ hsENN hsTop
    have hκ := clarksonPowerConstant_pos (show 0 < s.toReal by linarith)
    have hMod := (source_modulus_iff_powerConvexity (E := Lp ℝ s μ)
      (q := s.toReal) (κ := clarksonPowerConstant s.toReal) (by linarith) hκ.le).mpr hP
    exact source_no_quasi_isometric_banach hq hs4 hκ hMod hp hm g d hg

#print axioms source_no_quasi_isometric_ls

end
end RicciVerification.BanachSubmission
