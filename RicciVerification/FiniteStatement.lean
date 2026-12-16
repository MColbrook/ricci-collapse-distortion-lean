module

public import RicciVerification.HilbertConsequences
public import RicciVerification.HilbertUpperSharpLp
public import RicciVerification.FiniteConfigurationLogCard

/-! Statement-fidelity bridges for the actual finite configurations.
The exposed domains use only the independently presented source coordinates
and word balls. Every distance is explicitly that of an exact paper metric;
its proved uniqueness supplies the transport. No embedding or counting
assertion is assumed. The general upper bound preserves the source's power
for 1<s<∞ and for m=2,s=1. The exceptional sharp m=1,L1 endpoint is separate.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Manifold ENNReal
open MeasureTheory ProbabilityTheory

namespace RicciVerification.LatticeData
noncomputable section

theorem configuration_eq_actual (p m n : ℕ) :
    {q : Cartesian.Space p m | ∃ h ∈ wordBall m n, q = dilatedPoint p n h} =
      HilbertVertical.orbitConfiguration p m n := by
  ext q
  constructor
  · rintro ⟨h, hh, he⟩
    refine ⟨toLattice h, toLattice_mem_wordBall hh, ?_⟩
    simpa only [dilatedPoint_eq] using he
  · rintro ⟨h, hh, he⟩
    refine ⟨(pointEquiv m).symm h, ofLattice_mem_wordBall hh, ?_⟩
    simpa only [dilatedPoint_eq, ← pointEquiv_apply, Equiv.apply_symm_apply] using he

theorem source_finite_cardinality_growth {p m n : ℕ} (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n) :
    ({q : Cartesian.Space p m | ∃ h ∈ wordBall m n, q = dilatedPoint p n h}).Finite ∧
    n^(2*m+2) ≤ (2 * 32^6) * Nat.card {q : Cartesian.Space p m | ∃ h ∈ wordBall m n, q = dilatedPoint p n h} ∧
      Nat.card {q : Cartesian.Space p m | ∃ h ∈ wordBall m n, q = dilatedPoint p n h} ≤ 3^5 * n^(2*m+2) := by
  rw [configuration_eq_actual]
  exact ⟨HilbertVertical.orbitConfiguration_finite p m n,
    HilbertVertical.orbitConfiguration_card_growth hm (by omega)⟩

theorem source_finite_cardinality_diverges (p : ℕ) {m : ℕ} (hm : m = 1 ∨ m = 2) :
    Filter.Tendsto (fun n : ℕ => Nat.card {q : Cartesian.Space p m |
      ∃ h ∈ wordBall m n, q = dilatedPoint p n h}) Filter.atTop Filter.atTop := by
  simp_rw [configuration_eq_actual]
  exact HilbertVertical.orbitConfiguration_card_tendsto p hm

theorem source_finite_log_cardinality {p m n : ℕ} (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ Real.log (Nat.card {q : Cartesian.Space p m |
      ∃ h ∈ wordBall m n, q = dilatedPoint p n h} : ℝ) ∧
    Real.log (Nat.card {q : Cartesian.Space p m |
      ∃ h ∈ wordBall m n, q = dilatedPoint p n h} : ℝ) ≤ 500 * Real.log (n : ℝ) := by
  rw [configuration_eq_actual]
  exact HilbertVertical.orbitConfiguration_log_card_comparison hm hn

/-- A common positive scale and a concrete scalar real Ls target for every
source configuration. All geometric and wavepacket estimates are proved. -/
theorem source_finite_ls_upper {s : ℝ≥0∞} (hs : 1 ≤ s) (hsTop : s ≠ (∞ : ℝ≥0∞))
    {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Cartesian.Space p m) (∞ : ℕ∞ω)
      (Cartesian.Space p m)
      (fun q : Cartesian.Space p m => TangentSpace 𝓘(ℝ, Cartesian.Space p m) q))
    (d : MetricSpace (Cartesian.Space p m)) (hg : Cartesian.IsPaperMetric p m g d) :
    ∃ (N : ℕ) (f : {q : Cartesian.Space p m | ∃ h ∈ wordBall m n, q = dilatedPoint p n h} →
        Lp ℝ s ((Measure.count : Measure (Fin N)).prod (gaussianReal 0 1)))
      (a : ℝ), 0 < a ∧
      ∀ x y, a * @dist (Cartesian.Space p m) d.toDist x.val y.val ≤ ‖f y - f x‖ ∧
        ‖f y - f x‖ ≤ (HilbertUpper.sharpLsUpperConstant *
          Real.log (n : ℝ)^(max 0 (1 / max 2 s.toReal - (1 : ℝ)/4))) * a *
            @dist (Cartesian.Space p m) d.toDist x.val y.val := by
  obtain ⟨_, hd⟩ := Cartesian.isPaperMetric_unique g d hg
  subst d
  rw [configuration_eq_actual]
  exact HilbertUpper.source_lp_upper hs hsTop hp hm hn

end
end RicciVerification.LatticeData
