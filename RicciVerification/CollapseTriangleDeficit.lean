module

public import RicciVerification.CollapseTriangle
import Mathlib.Tactic.Linarith

/-! A quantitative three-point GH obstruction without an equilateral
symmetry assumption. It is the same source interval argument applied to
three distances in [L,U], with positive deficit 2L-U. Canonical compact GH
correspondence realization is reused through the attributed prior module.
-/

@[expose] public section
namespace RicciVerification.Collapse
noncomputable section

theorem real_triangle_range_error {a b c L U e : ℝ}
    (hab : L-e ≤ abs (a-b) ∧ abs (a-b) ≤ U+e)
    (hbc : L-e ≤ abs (b-c) ∧ abs (b-c) ≤ U+e)
    (hac : L-e ≤ abs (a-c) ∧ abs (a-c) ≤ U+e) : 2*L-U ≤ 3*e := by
  rcases hab with ⟨habl, habu⟩
  rcases hbc with ⟨hbcl, hbcu⟩
  rcases hac with ⟨hacl, hacu⟩
  simp only [abs_eq_max_neg, max_def] at habl habu hbcl hbcu hacl hacu
  split_ifs at habl habu hbcl hbcu hacl hacu <;> linarith

theorem pair_range_of_discrepancy {d t L U e : ℝ} (hL : L ≤ d) (hU : d ≤ U)
    (he : abs (d-t) ≤ e) : L-e ≤ t ∧ t ≤ U+e := by
  rcases abs_le.mp he with ⟨hel, heu⟩
  constructor <;> linarith

theorem triangle_range_distortion {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ι : Y → ℝ) (hι : Isometry ι) (x₁ x₂ x₃ : X) {L U : ℝ}
    (h₁₂ : L ≤ dist x₁ x₂ ∧ dist x₁ x₂ ≤ U)
    (h₂₃ : L ≤ dist x₂ x₃ ∧ dist x₂ x₃ ≤ U)
    (h₁₃ : L ≤ dist x₁ x₃ ∧ dist x₁ x₃ ≤ U)
    (C : Set (X × Y)) (hC : TauCeti.IsCorrespondence C) (hfin : TauCeti.distortion C ≠ ⊤) :
    2*L-U ≤ 3*(TauCeti.distortion C).toReal := by
  have htotal := TauCeti.isCorrespondence_iff.mp hC
  obtain ⟨y₁, hy₁⟩ := htotal.1 x₁
  obtain ⟨y₂, hy₂⟩ := htotal.1 x₂
  obtain ⟨y₃, hy₃⟩ := htotal.1 x₃
  have h12 := TauCeti.abs_dist_sub_dist_le_toReal_distortion hfin hy₁ hy₂
  have h23 := TauCeti.abs_dist_sub_dist_le_toReal_distortion hfin hy₂ hy₃
  have h13 := TauCeti.abs_dist_sub_dist_le_toReal_distortion hfin hy₁ hy₃
  change abs (dist x₁ x₂-dist y₁ y₂) ≤ _ at h12
  change abs (dist x₂ x₃-dist y₂ y₃) ≤ _ at h23
  change abs (dist x₁ x₃-dist y₁ y₃) ≤ _ at h13
  rw [← hι.dist_eq y₁ y₂, Real.dist_eq] at h12
  rw [← hι.dist_eq y₂ y₃, Real.dist_eq] at h23
  rw [← hι.dist_eq y₁ y₃, Real.dist_eq] at h13
  exact real_triangle_range_error (pair_range_of_discrepancy h₁₂.1 h₁₂.2 h12)
    (pair_range_of_discrepancy h₂₃.1 h₂₃.2 h23) (pair_range_of_discrepancy h₁₃.1 h₁₃.2 h13)

/-- Three source pair distances between L and U obstruct line GH
approximation by at least (2L-U)/6. No source distance equality is assumed. -/
theorem triangle_range_gh_lower {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (ι : Y → ℝ) (hι : Isometry ι) (x₁ x₂ x₃ : X) {L U : ℝ}
    (h₁₂ : L ≤ dist x₁ x₂ ∧ dist x₁ x₂ ≤ U)
    (h₂₃ : L ≤ dist x₂ x₃ ∧ dist x₂ x₃ ≤ U)
    (h₁₃ : L ≤ dist x₁ x₃ ∧ dist x₁ x₃ ≤ U) :
    (2*L-U)/6 ≤ GromovHausdorff.ghDist X Y := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hhaus⟩ := GromovHausdorff.ghDist_eq_hausdorffDist X Y
  obtain ⟨hC, hD⟩ :=
    TauCeti.isCorrespondence_and_distortion_le_ofReal_two_mul_hausdorffDist hΦ hΨ
  have hb := triangle_range_distortion ι hι x₁ x₂ x₃ h₁₂ h₂₃ h₁₃ _ hC
    (TauCeti.distortion_ne_top _)
  have hd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) Metric.hausdorffDist_nonneg)] at hd
  have hd' := hd.trans_eq (congrArg (fun t : ℝ => 2*t) hhaus.symm)
  linarith

#print axioms real_triangle_range_error
#print axioms triangle_range_distortion
#print axioms triangle_range_gh_lower

end
end RicciVerification.Collapse
