module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The three-point GH obstruction used in source Proposition 5.2.
The compact-space correspondence realization is reused from Mathlib
(Sebastien Gouezel) and Tau Ceti (contributors), Apache-2.0, at the exact
manifest pins. The equilateral triangle itself must be supplied by the
actual compact metric geometry; it is not asserted by this generic lemma.
-/

@[expose] public section
namespace RicciVerification.Collapse
noncomputable section

/-- Three real points cannot approximate a positive equilateral triangle
with error less than one third of its side length. -/
theorem equilateral_real_discrepancy {a b c ℓ e : ℝ}
    (hab : abs (ℓ - abs (a-b)) ≤ e) (hbc : abs (ℓ - abs (b-c)) ≤ e) (hac : abs (ℓ - abs (a-c)) ≤ e) :
    ℓ ≤ 3*e := by
  rcases abs_le.mp hab with ⟨habl, habu⟩
  rcases abs_le.mp hbc with ⟨hbcl, hbcu⟩
  rcases abs_le.mp hac with ⟨hacl, hacu⟩
  simp only [abs_eq_max_neg, max_def] at habl habu hbcl hbcu hacl hacu
  split_ifs at habl habu hbcl hbcu hacl hacu <;> linarith

/-- Every correspondence to a subset of a line has distortion at least
one third of any equilateral triangle side in the source space. -/
theorem equilateral_le_three_distortion {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (ι : Y → ℝ) (hι : Isometry ι)
    (x₁ x₂ x₃ : X) {ℓ : ℝ}
    (h₁₂ : dist x₁ x₂ = ℓ) (h₂₃ : dist x₂ x₃ = ℓ) (h₁₃ : dist x₁ x₃ = ℓ)
    (C : Set (X × Y)) (hC : TauCeti.IsCorrespondence C)
    (hfin : TauCeti.distortion C ≠ ⊤) : ℓ ≤ 3*(TauCeti.distortion C).toReal := by
  have htotal := TauCeti.isCorrespondence_iff.mp hC
  obtain ⟨y₁, hy₁⟩ := htotal.1 x₁
  obtain ⟨y₂, hy₂⟩ := htotal.1 x₂
  obtain ⟨y₃, hy₃⟩ := htotal.1 x₃
  have h12 := TauCeti.abs_dist_sub_dist_le_toReal_distortion hfin hy₁ hy₂
  have h23 := TauCeti.abs_dist_sub_dist_le_toReal_distortion hfin hy₂ hy₃
  have h13 := TauCeti.abs_dist_sub_dist_le_toReal_distortion hfin hy₁ hy₃
  change |dist x₁ x₂ - dist y₁ y₂| ≤ _ at h12
  change |dist x₂ x₃ - dist y₂ y₃| ≤ _ at h23
  change |dist x₁ x₃ - dist y₁ y₃| ≤ _ at h13
  rw [h₁₂, ← hι.dist_eq y₁ y₂, Real.dist_eq] at h12
  rw [h₂₃, ← hι.dist_eq y₂ y₃, Real.dist_eq] at h23
  rw [h₁₃, ← hι.dist_eq y₁ y₃, Real.dist_eq] at h13
  exact equilateral_real_discrepancy h12 h23 h13

/-- A compact metric space containing an equilateral triangle of side ℓ
has GH distance at least ℓ/6 from every compact subset of a line. -/
theorem equilateral_gh_lower {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (ι : Y → ℝ) (hι : Isometry ι) (x₁ x₂ x₃ : X) {ℓ : ℝ}
    (h₁₂ : dist x₁ x₂ = ℓ) (h₂₃ : dist x₂ x₃ = ℓ) (h₁₃ : dist x₁ x₃ = ℓ) :
    ℓ/6 ≤ GromovHausdorff.ghDist X Y := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hhaus⟩ := GromovHausdorff.ghDist_eq_hausdorffDist X Y
  obtain ⟨hC, hD⟩ :=
    TauCeti.isCorrespondence_and_distortion_le_ofReal_two_mul_hausdorffDist hΦ hΨ
  have hb := equilateral_le_three_distortion ι hι x₁ x₂ x₃ h₁₂ h₂₃ h₁₃ _ hC
    (TauCeti.distortion_ne_top _)
  have hd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) Metric.hausdorffDist_nonneg)] at hd
  have hd' := hd.trans_eq (congrArg (fun t : ℝ => 2*t) hhaus.symm)
  linarith

#print axioms equilateral_real_discrepancy
#print axioms equilateral_le_three_distortion
#print axioms equilateral_gh_lower

end
end RicciVerification.Collapse
