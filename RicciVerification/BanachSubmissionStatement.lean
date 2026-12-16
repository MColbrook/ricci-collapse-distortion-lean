module

public import RicciVerification.BanachSubmissionDefinitions
public import RicciVerification.BanachNonembedding
public import RicciVerification.BanachModulusEquivalence
public import RicciVerification.FiniteStatement

/-! Submission-facing Banach conclusions for every actual supplied paper
metric and the literal finite coordinate configuration. All geometric and
analytic inputs are discharged by checked proofs, with explicit metric
instances and a common positive scale for every finite embedding. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped ContDiff Manifold
namespace RicciVerification.BanachSubmission
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma powerConvexity_of_source_modulus {q κ : ℝ} (h : HasSpherePowerModulus E q κ) :
    BanachVertical.HasPowerConvexity E q κ := by
  intro u v hu hv
  have ht2 : ‖u-v‖ ≤ 2 := by
    have hb := norm_sub_le u v
    rw [hu,hv] at hb
    linarith
  have hb := h ‖u-v‖ (norm_nonneg _) ht2 u v hu hv le_rfl
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at hb
  nlinarith

/-- The quantified source sphere formulation is exactly the pointwise
source power hypothesis used in the proof, with unchanged constants. -/
theorem source_modulus_iff_powerConvexity {q κ : ℝ} (hq : 0 ≤ q) (hκ : 0 ≤ κ) :
    HasSpherePowerModulus E q κ ↔ BanachVertical.HasPowerConvexity E q κ := by
  constructor
  · exact powerConvexity_of_source_modulus
  · intro h t ht ht2 u v hu hv htuv
    have hb := (BanachVertical.hasPowerConvexity_iff_thresholds E hq hκ).mp h
      t ht ht2 u v hu hv htuv
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    nlinarith

/-- Every embedding of the literal finite coordinate set into any source
power-convex Banach target has the complete source lower exponent. -/
theorem source_finite_banach_lower [CompleteSpace E] {q κ : ℝ}
    (hq : 2 ≤ q) (hq4 : q < 4) (hκ : 0 < κ) (h : HasSpherePowerModulus E q κ)
    {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Cartesian.Space p m) (∞ : ℕ∞ω)
      (Cartesian.Space p m)
      (fun z : Cartesian.Space p m => TangentSpace 𝓘(ℝ, Cartesian.Space p m) z))
    (d : MetricSpace (Cartesian.Space p m)) (hg : Cartesian.IsPaperMetric p m g d)
    (f : {z : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
      z = LatticeData.dilatedPoint p n h} → E) {D a : ℝ} (ha : 0 < a)
    (hmap : ∀ x y, a * @dist (Cartesian.Space p m) d.toDist x.val y.val ≤ ‖f y-f x‖ ∧
      ‖f y-f x‖ ≤ D * a * @dist (Cartesian.Space p m) d.toDist x.val y.val) :
    BanachVertical.banachObstructionConstant q κ * Real.log (n : ℝ)^(1/q-1/4) ≤ D := by
  obtain ⟨_,hd⟩ := Cartesian.isPaperMetric_unique g d hg
  subst d
  let toSource : HilbertVertical.orbitConfiguration p m n →
      {z : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
        z = LatticeData.dilatedPoint p n h} := fun x =>
    ⟨x.val, by rw [LatticeData.configuration_eq_actual]; exact x.property⟩
  let f' : HilbertVertical.orbitConfiguration p m n → E := fun x => f (toSource x)
  apply BanachVertical.source_banach_distortion_lower_pointwise hq hq4 hκ
    (powerConvexity_of_source_modulus h) hp hm hn f' ha
  intro x y
  exact hmap (toSource x) (toSource y)

/-- Actual no-quasi-isometry conclusion for any supplied exact paper
metric, arbitrary Banach dimension, and the original source modulus. -/
theorem source_no_quasi_isometric_banach [CompleteSpace E] {q κ : ℝ}
    (hq : 2 ≤ q) (hq4 : q < 4) (hκ : 0 < κ) (h : HasSpherePowerModulus E q κ)
    {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Cartesian.Space p m) (∞ : ℕ∞ω)
      (Cartesian.Space p m)
      (fun z : Cartesian.Space p m => TangentSpace 𝓘(ℝ, Cartesian.Space p m) z))
    (d : MetricSpace (Cartesian.Space p m)) (hg : Cartesian.IsPaperMetric p m g d) :
    ¬ ∃ (f : Cartesian.Space p m → E) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      ∀ x y, @dist (Cartesian.Space p m) d.toDist x y / A-B ≤ ‖f y-f x‖ ∧
        ‖f y-f x‖ ≤ A * @dist (Cartesian.Space p m) d.toDist x y+B := by
  obtain ⟨_,hd⟩ := Cartesian.isPaperMetric_unique g d hg
  subst d
  exact BanachVertical.source_no_quasi_isometric_banach hq hq4 hκ
    (powerConvexity_of_source_modulus h) hp hm

#print axioms source_modulus_iff_powerConvexity
#print axioms source_finite_banach_lower
#print axioms source_no_quasi_isometric_banach

end
end RicciVerification.BanachSubmission
