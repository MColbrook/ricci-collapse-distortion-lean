module

public import RicciVerification.LsSubmissionStatement
public import RicciVerification.CompactSharpVolumeStatement

public import RicciVerification.ComparisonSubmissionStatement

public import RicciVerification.SnowflakeStatement

public import RicciVerification.BanachSubmissionStatement

public import RicciVerification.CompactSubmissionStatement

public import RicciVerification.FiniteStatement

public import RicciVerification.HilbertConsequences

public import RicciVerification.RicciBounds
public import RicciVerification.Heisenberg
public import RicciVerification.QuasiIsometry
public import RicciVerification.Warps
public import RicciVerification.OrbitDistance
public import RicciVerification.MetricUniqueness
public import RicciVerification.PositiveRicci
public import RicciVerification.LatticeStatement
public import RicciVerification.BlowdownSubmissionStatement
public import RicciVerification.SourceSnowflakeEmbeddings
public import RicciVerification.L1FiniteEndpoint
public import RicciVerification.PointedSubmissionStatement
public import RicciVerification.MainSubmissionStatement
public import RicciVerification.ClosedMainSubmissionStatement
public import RicciVerification.ObstructionSubmissionStatement
import Mathlib.Tactic.NormNum

/-!
# Proved statements

This module does not import Challenge. It supplies full Lemma2.1,
Proposition3.1, Lemma3.2, Propositions5.1 and5.2, and Proposition6.1
in the explicit common-ambient sense, together with selected supporting
results. These use exact smooth metrics, genuine Ricci tensors and actual
complete path distances. The seven remaining numbered results are supplied by
the additional full exports below. The abstract
QI obstruction retains its explicit geometric hypotheses.
-/

@[expose] public section

open scoped BigOperators ContDiff Manifold ENNReal Bundle

universe u v

namespace RicciVerification.Checked

/- The Cartesian smooth metric parameter type is inferred from the concrete
IsPaperMetric predicate below. This fixes the same canonical IsManifold
instance in both modules; it changes no mathematical metric or domain.
Fully elaborated parameter types are checked by Lean and Comparator. -/

/-- Domains and positivity of the original scalar functions, for every real radius. -/
theorem scalar_domains (r : ℝ) :
    1 ≤ paperU r ∧ 100 ≤ paperL r ∧ 0 ≤ paperV r ∧ paperV r < 1 ∧
      0 < paperA r ∧ 0 < paperB r := by
  exact ⟨paperU_ge_one r, paperL_ge_hundred r, paperV_nonneg r,
    paperV_lt_one r, paperA_pos r, paperB_pos r⟩

/-- Exact first derivatives of all nonconstant warping functions. -/
theorem scalar_derivatives (r : ℝ) :
    HasDerivAt paperL (2 * r / paperU r) r ∧
    HasDerivAt paperF (paperU r ^ (-(1 : ℝ) / 4) * (1 - paperV r / 2)) r ∧
    HasDerivAt paperA (-(1 / (4 * paperL r)) * paperEta r * paperA r) r ∧
    HasDerivAt paperB (-(1 + 3 / (2 * paperL r)) * paperEta r * paperB r) r := by
  exact ⟨paperL_hasDerivAt r, paperF_hasDerivAt r,
    paperA_hasDerivAt r, paperB_hasDerivAt r⟩

/-- The first logarithmic derivatives, with `r ≠ 0` for division by `f`. -/
theorem scalar_ratios {r : ℝ} (hr : r ≠ 0) :
    deriv paperF r / paperF r = 1 / r - paperEta r / 2 ∧
    deriv paperA r / paperA r = -(1 / (4 * paperL r)) * paperEta r ∧
    deriv paperB r / paperB r = -(1 + 3 / (2 * paperL r)) * paperEta r := by
  exact ⟨paperF_deriv_ratio hr, paperA_deriv_ratio r, paperB_deriv_ratio r⟩

/-- Exact parameter bounds used in Lemma 2.1, with real `0 ≤ m ≤ 2`. -/
theorem parameters {m L : ℝ} (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hL : 100 ≤ L) :
    (0 < qCoeff L ∧ qCoeff L ≤ 1 / 400) ∧
    (1 ≤ hCoeff L ∧ hCoeff L ≤ 203 / 200) ∧
    (0 ≤ aCoeff m L ∧ aCoeff m L ≤ 41 / 40) ∧
    (0 ≤ dqCoeff L ∧ dqCoeff L ≤ 1 / 20000) ∧
    (0 ≤ dhCoeff L ∧ dhCoeff L ≤ 3 / 10000) := by
  exact ⟨qCoeff_bounds hL, hCoeff_bounds hL, aCoeff_bounds hm0 hm2 hL,
    dqCoeff_bounds hL, dhCoeff_bounds hL⟩

/-- Exact rational replacement of the paper's decimal radial estimate. -/
theorem radial_loss {m L : ℝ} (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hL : 100 ≤ L) :
    radialCost m L ≤ 8223 / 4000 ∧ (8223 / 4000 : ℝ) < 206 / 100 := by
  exact ⟨radialCost_bound hm0 hm2 hL, by norm_num⟩

/-- The 2.45 lower bound for equation (2.4) as a real polynomial. -/
theorem group_lower {p A Q d v : ℝ} (hp : 9 ≤ p)
    (hA0 : 0 ≤ A) (hA : A ≤ 41 / 40) (hQ : 0 ≤ Q)
    (hd0 : 0 ≤ d) (hd : d ≤ Q / 50) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (49 / 20) * Q ≤ groupExpr p A Q d v := by
  exact groupExpr_lower hp hA0 hA hQ hd0 hd hv0 hv1

/-- Positivity of the horizontal real expression, not a geometric identification. -/
theorem horizontal_positive {m p L v : ℝ}
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) (hL : 100 ≤ L)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < groupExpr p (aCoeff m L) (qCoeff L) (dqCoeff L) v - qCoeff L / 2 := by
  exact horizontalExpr_positive hm0 hm2 hp hL hv0 hv1

/-- Positivity of the central real expression, not a geometric identification. -/
theorem central_positive {m p L v : ℝ}
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) (hL : 100 ≤ L)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < groupExpr p (aCoeff m L) (hCoeff L) (dhCoeff L) v + m * qCoeff L / 2 := by
  exact centralExpr_positive hm0 hm2 hp hL hv0 hv1

/-- A 0.19425 positive margin for the radial real expression. -/
theorem radial_margin {m p L v : ℝ}
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) (hL : 100 ≤ L)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    777 / 4000 ≤ radialExpr m p L v := by
  exact radialExpr_positive_margin hm0 hm2 hp hL hv0 hv1

/-- The radial expression bound for the paper's actual `L(r)` and `v(r)`.
Its identification with actual Ricci is proved separately. -/
theorem radial_at_radius (r : ℝ) {m p : ℝ}
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hp : 9 ≤ p) :
    777 / 4000 ≤ radialExpr m p (paperL r) (paperV r) := by
  exact radialExpr_positive_margin hm0 hm2 hp (paperL_ge_hundred r)
    (paperV_nonneg r) (paperV_lt_one r).le

/-- The concrete group law, identity and inverse in the paper's coordinates. -/
theorem heisenberg_laws {m : ℕ} (g h k : HeisenbergPoint m) :
    heisenbergMul (heisenbergMul g h) k = heisenbergMul g (heisenbergMul h k) ∧
    heisenbergMul (heisenbergIdentity m) g = g ∧
    heisenbergMul g (heisenbergIdentity m) = g ∧
    heisenbergMul (heisenbergInv g) g = heisenbergIdentity m ∧
    heisenbergMul g (heisenbergInv g) = heisenbergIdentity m := by
  exact ⟨heisenbergMul_assoc g h k, heisenbergIdentity_mul g,
    heisenbergMul_identity g, heisenbergInv_mul g, heisenbergMul_inv g⟩

/-- Dilations preserve the concrete Heisenberg multiplication. -/
theorem dilation {m : ℕ} (t : ℝ) (g h : HeisenbergPoint m) :
    heisenbergDilation t (heisenbergMul g h) =
      heisenbergMul (heisenbergDilation t g) (heisenbergDilation t h) := by
  exact heisenbergDilation_mul t g h

/-- Rectangle commutators produce central area, with the source's sign convention. -/
theorem rectangle {m : ℕ} (j : Fin m) (u v : ℝ) :
    heisenbergCommutator (heisenbergX j u) (heisenbergY j v) =
      heisenbergZ m (u * v) := by
  exact heisenberg_rectangle_commutator j u v

/-- The exact multiplicative estimates after absorbing the additive QI error. -/
theorem qi_pair {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) {x y : X}
    (hsep : 2 * A * B ≤ dist x y)
    (hlower : dist x y / A - B ≤ dist (f x) (f y))
    (hupper : dist (f x) (f y) ≤ A * dist x y + B) :
    dist x y / (2 * A) ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ 2 * A * dist x y := by
  exact quasiIsometry_pair_bounds f hA hB hsep hlower hupper

/-- A single common scale gives distortion at most `4 A²` on separated sets. -/
theorem qi_distortion {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (E : Set X)
    (hqi : ∀ x y, dist x y / A - B ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ A * dist x y + B)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → 2 * A * B ≤ dist x y) :
    HasDistortionAtMostOn f E (4 * A ^ 2) := by
  exact quasiIsometry_distortion_on f hA hB E hqi hsep

/-- An abstract separation criterion, instantiated for the actual Hilbert obstruction. -/
theorem qi_obstruction {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : ℕ → Set X) (lower : ℕ → ℝ)
    (hsep : ∀ R : ℝ, ∀ᶠ n in Filter.atTop,
      ∀ x ∈ E n, ∀ y ∈ E n, x ≠ y → R ≤ dist x y)
    (hdiv : Filter.Tendsto lower Filter.atTop Filter.atTop)
    (hlower : ∀ n (f : X → Y) (D : ℝ),
      HasDistortionAtMostOn f (E n) D → lower n ≤ D) :
    ¬ ∃ (f : X → Y) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      ∀ x y, dist x y / A - B ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ A * dist x y + B := by
  exact separation_distortion_obstruction E lower hsep hdiv hlower


/-- The exact paper metric exists smoothly and completely, and satisfies
all of Proposition 3.1. Positive Ricci, the remaining part of Lemma 2.1,
is a separate result and is not included in this assertion. -/
theorem source_proposition_3_1 {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    (∃ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d) ∧
    ∀ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d → Cartesian.OrbitDistanceBounds p m d := by
  constructor
  · exact ⟨Cartesian.riemannianMetric p m, Cartesian.cartesianMetricSpace p m,
      Cartesian.riemannianMetric_inner p m,
      Cartesian.cartesianMetricSpace_edist_eq p m, Cartesian.cartesianMetricSpace_topology p m,
      Cartesian.cartesianMetricSpace_complete p m⟩
  · intro g d h
    obtain ⟨_, hd⟩ := Cartesian.isPaperMetric_unique g d h
    subst d
    intro t ht
    exact Cartesian.Orbit.source_proposition_3_1 hp hm ht

/-- Full Lemma 2.1 for the particular source tensor and its actual complete
Riemannian path metric, with positive actual Ricci at every point. -/
theorem source_lemma_2_1 {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    (∃ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d) ∧
    ∀ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d → Cartesian.HasPositiveRicci p m g := by
  constructor
  · exact (source_proposition_3_1 (p := p) (m := m) hp hm).1
  · intro g d h
    obtain ⟨hg, _⟩ := Cartesian.isPaperMetric_unique g d h
    subst g
    exact Cartesian.riemannianMetric_ricciTensor_positive hp hm

/-- Full Lemma 3.2, uniformly over all source parameters, all n≥2 and
every pair of points in the source word ball, including equal points. -/
theorem source_lemma_3_2 {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    (∃ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d) ∧
    ∀ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d → Cartesian.LatticeDistanceBounds p m d := by
  constructor
  · exact (source_proposition_3_1 (p := p) (m := m) hp hm).1
  · intro g d h
    obtain ⟨_, hd⟩ := Cartesian.isPaperMetric_unique g d h
    subst d
    intro n hn h k hh hk
    exact LatticeData.source_lemma_3_2 (p := p) (m := m) (n := n)
      (h := h) (k := k) hp hm hn hh hk





/-- The complete appendix Hilbert vertical inequality, with a checked
absolute constant and convergence, in the source's concrete coordinates. -/
theorem appendix_hilbert_vertical {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {m : ℕ}
    (f : LatticeData.Point m →₀ H) (j : Fin m) :
    Summable (fun k : ℕ =>
      (∑' q : LatticeData.Point m,
        ‖f (LatticeData.multiply q ⟨0, 0, ((k + 1 : ℕ) : ℤ)⟩) - f q‖^2) /
          ((k + 1 : ℕ) : ℝ)^2) ∧
    (∑' k : ℕ,
      (∑' q : LatticeData.Point m,
        ‖f (LatticeData.multiply q ⟨0, 0, ((k + 1 : ℕ) : ℤ)⟩) - f q‖^2) /
          ((k + 1 : ℕ) : ℝ)^2) ≤
      4608 * ((∑' q : LatticeData.Point m,
        ‖f (LatticeData.multiply q (LatticeData.Letter.xPos j).value) - f q‖^2) +
        (∑' q : LatticeData.Point m,
          ‖f (LatticeData.multiply q (LatticeData.Letter.yPos j).value) - f q‖^2)) := by
  exact LatticeData.source_rclike_hilbert_vertical_inequality (𝕜 := 𝕜) f j


/-- The full Hilbert component of Proposition 4.1. A single positive
constant works for all real or complex Hilbert targets, all source parameters,
all n>=2, every map on the finite word-ball subtype, and every common scale.
The metric-existence theorem above ensures the exact-metric predicate is
nonempty. The source power-convex Banach clauses appear below; L1 endpoints remain separate. -/
theorem hilbert_finite_obstruction :
    ∃ c : ℝ, 0 < c ∧
      ∀ (𝕜 : Type v) [RCLike 𝕜] (H : Type u)
        [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
        (p m n : ℕ), 9 ≤ p → (m = 1 ∨ m = 2) → 2 ≤ n →
      ∀ (g : _)
        (d : MetricSpace (Cartesian.Space p m)),
        Cartesian.IsPaperMetric p m g d →
      ∀ (f : {h : LatticeData.Point m // h ∈ LatticeData.wordBall m n} → H)
        (D s : ℝ), 0 < s →
        (∀ h k : {h : LatticeData.Point m // h ∈ LatticeData.wordBall m n},
          s * @dist (Cartesian.Space p m) d.toDist
              (LatticeData.dilatedPoint p n h.val) (LatticeData.dilatedPoint p n k.val) ≤
            ‖f k - f h‖ ∧
          ‖f k - f h‖ ≤ D * s * @dist (Cartesian.Space p m) d.toDist
            (LatticeData.dilatedPoint p n h.val) (LatticeData.dilatedPoint p n k.val)) →
        c * Real.log (n : ℝ)^((1 : ℝ)/4) ≤ D := by
  refine ⟨HilbertVertical.hilbertObstructionConstant,
    HilbertVertical.hilbertObstructionConstant_pos, ?_⟩
  intro 𝕜 instK H instH instInner p m n hp hm hn g d hg f D s hs hmap
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  exact LatticeData.source_indexed_hilbert_distortion_lower hp hm hn g d hg f hs hmap


/-- The actual Hilbert nonembedding component of Theorem 1.1, with no
separation, Poincare, or finite-distortion conclusion among the assumptions.
The remaining target-space and limit conclusions of Theorem 1.1 are separate. -/
theorem hilbert_no_quasi_isometry {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    (∃ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d) ∧
    ∀ (g : _)
      (d : MetricSpace (Cartesian.Space p m)),
      Cartesian.IsPaperMetric p m g d →
      ¬ ∃ (f : Cartesian.Space p m → H) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
        ∀ x y, @dist (Cartesian.Space p m) d.toDist x y / A - B ≤ ‖f y - f x‖ ∧
          ‖f y - f x‖ ≤ A * @dist (Cartesian.Space p m) d.toDist x y + B := by
  constructor
  · exact (source_lemma_2_1 hp hm).1
  · intro g d hg
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
    exact Cartesian.source_no_quasi_isometric_hilbert hp hm g d hg




/-- The actual finite source configurations, with their original coordinates,
are finite and have the asserted uniform polynomial cardinality growth. -/
theorem finite_cardinality_growth {p m n : ℕ} (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n) :
    ({q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
      q = LatticeData.dilatedPoint p n h}).Finite ∧
    n^(2*m+2) ≤ (2 * 32^6) * Nat.card {q : Cartesian.Space p m |
      ∃ h ∈ LatticeData.wordBall m n, q = LatticeData.dilatedPoint p n h} ∧
    Nat.card {q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
      q = LatticeData.dilatedPoint p n h} ≤ 3^5 * n^(2*m+2) := by
  exact LatticeData.source_finite_cardinality_growth hm hn


/-- Cardinalities of the actual finite configurations tend to infinity. -/
theorem finite_cardinality_diverges (p : ℕ) {m : ℕ} (hm : m = 1 ∨ m = 2) :
    Filter.Tendsto (fun n : ℕ => Nat.card {q : Cartesian.Space p m |
      ∃ h ∈ LatticeData.wordBall m n, q = LatticeData.dilatedPoint p n h})
        Filter.atTop Filter.atTop := by
  exact LatticeData.source_finite_cardinality_diverges p hm


/-- Exact uniform logarithm comparison used in the cardinality reformulation. -/
theorem finite_log_cardinality {p m n : ℕ} (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ Real.log (Nat.card {q : Cartesian.Space p m |
      ∃ h ∈ LatticeData.wordBall m n, q = LatticeData.dilatedPoint p n h} : ℝ) ∧
    Real.log (Nat.card {q : Cartesian.Space p m |
      ∃ h ∈ LatticeData.wordBall m n, q = LatticeData.dilatedPoint p n h} : ℝ) ≤
        500 * Real.log (n : ℝ) := by
  exact LatticeData.source_finite_log_cardinality hm hn


/-- The source's sharp upper power for every finite 1<s<infinity and for
m=2,s=1, with an absolute constant, actual scalar real Ls target and common
positive scale on every pair. The bound also holds for m=1,s=1 with the
stated exponent 1/4; its sharper bounded endpoint is a separate obligation.
The already proved metric existence ensures nonvacuity of IsPaperMetric. -/
theorem finite_ls_upper :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s : ℝ≥0∞), 1 ≤ s → s ≠ (∞ : ℝ≥0∞) →
      ∀ (p m n : ℕ), 9 ≤ p → (m = 1 ∨ m = 2) → 2 ≤ n →
      ∀ (g : _)
        (d : MetricSpace (Cartesian.Space p m)),
        Cartesian.IsPaperMetric p m g d →
      ∃ (N : ℕ) (μ : MeasureTheory.Measure (Fin N × ℝ))
        (f : {q : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
          q = LatticeData.dilatedPoint p n h} → MeasureTheory.Lp ℝ s μ)
        (a : ℝ), 0 < a ∧
        ∀ x y, a * @dist (Cartesian.Space p m) d.toDist x.val y.val ≤ ‖f y - f x‖ ∧
          ‖f y - f x‖ ≤ (C * Real.log (n : ℝ)^(max 0 (1 / max 2 s.toReal - (1 : ℝ)/4))) * a *
            @dist (Cartesian.Space p m) d.toDist x.val y.val := by
  refine ⟨HilbertUpper.sharpLsUpperConstant, HilbertUpper.sharpLsUpperConstant_pos, ?_⟩
  intro s hs hsTop p m n hp hm hn g d hg
  obtain ⟨N, f, a, ha, hbound⟩ := LatticeData.source_finite_ls_upper hs hsTop hp hm hn g d hg
  exact ⟨N, (MeasureTheory.Measure.count : MeasureTheory.Measure (Fin N)).prod
    (ProbabilityTheory.gaussianReal 0 1), f, a, ha, hbound⟩


section NewComponents
open CompactSubmission
attribute [local instance] CompactSubmission.poleDimension CompactSubmission.hopfDimension

/-- Exact compact source geometry, diameter normalization, sharp GH rate,
and actual total-volume decay. Pointed/growing-chart statements remain separate. -/
theorem compact_geometry_and_volume (p m : ℕ) (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 16 ≤ S →
      ∃ (g : SmoothMetric p m) (d : MetricSpace (Space p m))
        (gHat : SmoothMetric p m) (dHat : MetricSpace (Space p m)),
        IsPaperMetric S g d ∧ HasRicciLower g (1/(2*S^2)) ∧
        Real.pi*S ≤ diameter d ∧
        diameter d ≤ Real.pi*Real.sqrt (2*((p+2*m+2 : ℝ)-1))*S ∧
        IsPathMetric gHat dHat ∧ IsDiameterNormalization g gHat d dHat ∧
        HasRicciLower gHat (Real.pi^2/2) ∧ diameter dHat = 1 ∧
        (∃ htop : dHat.toUniformSpace.toTopologicalSpace = sourceTopology p m,
          1/(150*Real.pi*Real.sqrt S) ≤ intervalGHDistance dHat htop ∧
          intervalGHDistance dHat htop ≤ 4/Real.sqrt S) ∧
        totalVolume gHat ≤ C/Real.sqrt S := by
  exact CompactSubmission.compact_geometry_and_volume p m hp hm

/-- Full original Banach finite lower exponent, uniform in every target and source parameter. -/
theorem banach_finite_obstruction {q κ : ℝ} (hq : 2 ≤ q) (hq4 : q < 4) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      BanachSubmission.HasSpherePowerModulus E q κ →
      ∀ (p m n : ℕ), 9 ≤ p → (m = 1 ∨ m = 2) → 2 ≤ n →
      ∀ (g : _)
        (d : MetricSpace (Cartesian.Space p m)), Cartesian.IsPaperMetric p m g d →
      ∀ (f : {z : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
          z = LatticeData.dilatedPoint p n h} → E) (D a : ℝ), 0 < a →
      (∀ x y, a * @dist (Cartesian.Space p m) d.toDist x.val y.val ≤ ‖f y-f x‖ ∧
        ‖f y-f x‖ ≤ D * a * @dist (Cartesian.Space p m) d.toDist x.val y.val) →
      c*Real.log (n : ℝ)^(1/q-1/4) ≤ D := by
  refine ⟨BanachVertical.banachObstructionConstant q κ,
    BanachVertical.banachObstructionConstant_pos hκ, ?_⟩
  intro E _ _ _ hmod p m n hp hm hn g d hg f D a ha hmap
  exact BanachSubmission.source_finite_banach_lower hq hq4 hκ hmod hp hm hn g d hg f ha hmap

/-- Actual nonembedding for every original power-convex Banach target with q<4. -/
theorem banach_no_quasi_isometry {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q κ : ℝ}
    (hq : 2 ≤ q) (hq4 : q < 4) (hκ : 0 < κ) (h : BanachSubmission.HasSpherePowerModulus E q κ)
    {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (g : _)
    (d : MetricSpace (Cartesian.Space p m)) (hg : Cartesian.IsPaperMetric p m g d) :
    ¬ ∃ (f : Cartesian.Space p m → E) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      ∀ x y, @dist (Cartesian.Space p m) d.toDist x y/A-B ≤ ‖f y-f x‖ ∧
        ‖f y-f x‖ ≤ A * @dist (Cartesian.Space p m) d.toDist x y+B := by
  exact BanachSubmission.source_no_quasi_isometric_banach hq hq4 hκ h hp hm g d hg

/-- Hilbert lower half of the source snowflake corollary as alpha tends to one. -/
theorem hilbert_snowflake_obstruction :
    ∃ c : ℝ, 0 < c ∧
      ∀ (𝕜 : Type v) [RCLike 𝕜] (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
        (p m : ℕ), 9 ≤ p → (m = 1 ∨ m = 2) →
      ∀ (g : _)
        (d : MetricSpace (Cartesian.Space p m)), Cartesian.IsPaperMetric p m g d →
      ∀ (α D a : ℝ), 1/2 ≤ α → α < 1 → 0 < a → 0 ≤ D →
      ∀ (f : Cartesian.Space p m → H),
      (∀ x y, a*(@dist (Cartesian.Space p m) d.toDist x y)^α ≤ ‖f y-f x‖ ∧
        ‖f y-f x‖ ≤ D*a*(@dist (Cartesian.Space p m) d.toDist x y)^α) →
      c*(1-α)^(-(1 : ℝ)/4) ≤ D := by
  refine ⟨HilbertVertical.hilbertSnowflakeConstant, HilbertVertical.hilbertSnowflakeConstant_pos, ?_⟩
  intro 𝕜 _ H _ _ p m hp hm g d hg α D a hα hα1 ha hD f hf
  exact Cartesian.source_hilbert_snowflake_lower (𝕜 := 𝕜) hp hm g d hg hα hα1 ha hD f hf

end NewComponents


section Submission33Components
open ComparisonSubmission
attribute [local instance] ComparisonSubmission.poleDimension ComparisonSubmission.hopfDimension

/-- Full Proposition 5.2: both actual sharp collapse rates, comparison curvature,
and the global Euclidean embedding in precisely dimension d+2. -/
theorem source_proposition_5_2 (p m : ℕ) (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    ∀ S : ℝ, 16 ≤ S →
      (∃ (k : SmoothMetric p m) (d : MetricSpace (Space p m)), IsPaperMetric S k d) ∧
      (∀ (k : SmoothMetric p m) (d : MetricSpace (Space p m)), IsPaperMetric S k d →
        HasNonnegativeSectional k ∧ HasEuclideanEmbedding d ∧
        ∃ (kHat : SmoothMetric p m) (dHat : MetricSpace (Space p m)),
          IsPathMetric kHat dHat ∧ IsDiameterNormalization k kHat d dHat ∧
          HasRicciLower kHat (Real.pi^2/2) ∧ diameter dHat = 1 ∧
          HasNonnegativeSectional kHat ∧ HasEuclideanEmbedding dHat ∧ HasSharpIntervalGHRate S dHat) ∧
      (∃ (g : CompactSubmission.SmoothMetric p m) (d : MetricSpace (Space p m)),
        CompactSubmission.IsPaperMetric S g d) ∧
      (∀ (g : CompactSubmission.SmoothMetric p m) (d : MetricSpace (Space p m)),
        CompactSubmission.IsPaperMetric S g d →
        ∃ (gHat : CompactSubmission.SmoothMetric p m) (dHat : MetricSpace (Space p m)),
          CompactSubmission.IsPathMetric gHat dHat ∧
          CompactSubmission.IsDiameterNormalization g gHat d dHat ∧
          CompactSubmission.diameter dHat = 1 ∧ HasSharpIntervalGHRate S dHat) := by
  exact ComparisonSubmission.source_proposition_5_2 p m hp hm

/-- Full sharp scalar Ls lower power, with c(s)>0 fixed before every measure and source choice. -/
theorem finite_ls_lower (s : ℝ≥0∞) (hs1 : 1 < s.toReal) (hsTop : s ≠ (∞ : ℝ≥0∞)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (α : Type u) [MeasurableSpace α] (μ : MeasureTheory.Measure α)
        (p m n : ℕ), 9 ≤ p → (m = 1 ∨ m = 2) → 2 ≤ n →
      ∀ (g : _)
        (d : MetricSpace (Cartesian.Space p m)), Cartesian.IsPaperMetric p m g d →
      ∀ (f : {z : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
          z = LatticeData.dilatedPoint p n h} → MeasureTheory.Lp ℝ s μ)
        (D a : ℝ), 0 < a →
      (∀ x y, a * @dist (Cartesian.Space p m) d.toDist x.val y.val ≤ ‖f y-f x‖ ∧
        ‖f y-f x‖ ≤ D * a * @dist (Cartesian.Space p m) d.toDist x.val y.val) →
      c * Real.log (n : ℝ)^(max 0 (1/max 2 s.toReal-(1 : ℝ)/4)) ≤ D := by
  exact LsSubmission.finite_ls_lower s hs1 hsTop

/-- Actual nonembedding into every scalar Ls measure space for 1<s<4. -/
theorem ls_no_quasi_isometry {α : Type u} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {s : ℝ≥0∞} (hs1 : 1 < s.toReal) (hs4 : s.toReal < 4) (hsTop : s ≠ (∞ : ℝ≥0∞))
    {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (g : _)
    (d : MetricSpace (Cartesian.Space p m)) (hg : Cartesian.IsPaperMetric p m g d) :
    ¬ ∃ (f : Cartesian.Space p m → MeasureTheory.Lp ℝ s μ) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      ∀ x y, @dist (Cartesian.Space p m) d.toDist x y/A-B ≤ ‖f y-f x‖ ∧
        ‖f y-f x‖ ≤ A * @dist (Cartesian.Space p m) d.toDist x y+B := by
  exact LsSubmission.ls_no_quasi_isometry μ hs1 hs4 hsTop hp hm g d hg

end Submission33Components


/-- Full Proposition5.1: one actual compact family, all-order pointed smooth
and ambient limits, exact growing finite pole images and normalized collapse. -/
theorem source_proposition_5_1 {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    PointedSubmission.FullCompactResult p m := by
  exact PointedSubmission.full_compact_result hp hm

/-- Proposition 7.1: exceptional actual scalar L1 upper endpoint for m=1. -/
theorem finite_l1_upper_m1 :
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := mΩ
    ∃ (μ : MeasureTheory.Measure Ω) (C : ℝ), 0 < C ∧
      ∀ (p n : ℕ), 9 ≤ p → 2 ≤ n →
        ∀ g (d : MetricSpace (RicciVerification.Cartesian.Space p 1)),
          RicciVerification.Cartesian.IsPaperMetric p 1 g d →
          ∃ (f : {q : RicciVerification.Cartesian.Space p 1 |
              ∃ h ∈ RicciVerification.LatticeData.wordBall 1 n,
                q = RicciVerification.LatticeData.dilatedPoint p n h} → MeasureTheory.Lp ℝ 1 μ)
            (a : ℝ), 0 < a ∧
            ∀ x y, a * @dist (RicciVerification.Cartesian.Space p 1) d.toDist x.val y.val ≤ ‖f y-f x‖ ∧
              ‖f y-f x‖ ≤ C*a* @dist (RicciVerification.Cartesian.Space p 1) d.toDist x.val y.val := by
  obtain ⟨J,C,hC,hall⟩ := RicciVerification.L1Endpoint.source_m1_l1_upper
  refine ⟨Fin 3 × (Fin (J+1) × RicciVerification.L1Endpoint.State), inferInstance, ?_⟩
  exact ⟨(MeasureTheory.Measure.count : MeasureTheory.Measure (Fin 3)).prod
      (RicciVerification.L1Endpoint.dilationStateMeasure (J+1)),C,hC,hall⟩

/-- Actual whole-source Assouad existence for every0<alpha<1; the sharp lower bounds are separate. -/
theorem whole_source_snowflake_embedding (p m : ℕ) (hp : p≠0)
    {α : ℝ} (hα0 : 0<α) (hα1 : α<1) :
    ∃(n : ℕ) (D : ℝ),0<D ∧
      ∀g (d : MetricSpace (Cartesian.Space p m)),Cartesian.IsPaperMetric p m g d →
        ∃f : Cartesian.Space p m → EuclideanSpace ℝ (Fin n),Function.Injective f ∧
          ∀x y,(@dist (Cartesian.Space p m) d.toDist x y)^α≤dist (f x) (f y) ∧
            dist (f x) (f y)≤D*(@dist (Cartesian.Space p m) d.toDist x y)^α := by
  exact Cartesian.paper_snowflake_euclidean_embedding p m hp hα0 hα1
/-- Source Proposition6.1: exact completed Grushin product, four common-ambient convergence regimes, realizations and one absolute Euclidean distortion. -/
theorem source_proposition_6_1 : BlowdownSubmission.FullResult := by
  exact BlowdownSubmission.full_result
section Submission38Components
open CompactSubmission
attribute [local instance] CompactSubmission.poleDimension CompactSubmission.hopfDimension
/-- Sharp upper volume exponents for every actual source/diameter-normalized presentation; positive constants precede every scale. -/
theorem source_sharp_volume_bounds (p m : ℕ) :
    ∃ Cr Cn : ℝ,0<Cr ∧ 0<Cn ∧ ∀S : ℝ,1≤S →
      (∃(g : SmoothMetric p m)(d : MetricSpace (Space p m))
        (gHat : SmoothMetric p m)(dHat : MetricSpace (Space p m)),
        IsPaperMetric S g d ∧ IsPathMetric gHat dHat ∧ IsDiameterNormalization g gHat d dHat) ∧
      (∀(g : SmoothMetric p m)(d : MetricSpace (Space p m)),IsPaperMetric S g d →
        totalVolume g≤Cr*S^(((p : ℝ)+m+3)/2)) ∧
      (∀(g gHat : SmoothMetric p m)(d dHat : MetricSpace (Space p m)),
        IsPaperMetric S g d → IsDiameterNormalization g gHat d dHat →
        totalVolume gHat≤Cn*S^(-((p : ℝ)+3*m+1)/2)) := by
  exact CompactSubmission.source_sharp_volume_bounds p m
end Submission38Components
section FullNumberedResults
universe w
theorem source_theorem_1_1 : MainSubmission.FullMainResult.{u,v,w} :=
  MainSubmission.source_theorem_1_1
theorem source_theorem_1_2 : ClosedMainSubmission.FullClosedResult.{u,v,w} :=
  ClosedMainSubmission.source_theorem_1_2
theorem source_theorem_1_3 : MainSubmission.FullOpenAndFiniteResult.{u,v,w} :=
  MainSubmission.source_theorem_1_3
theorem source_proposition_4_1 : ObstructionSubmission.FullLowerDistortionResult.{u,v} :=
  ObstructionSubmission.source_proposition_4_1
theorem source_corollary_5_3 : ClosedMainSubmission.FullVolumeResult.{u,v,w} :=
  ClosedMainSubmission.source_corollary_5_3
theorem source_proposition_7_1 : MainSubmission.FullFiniteProfileResult.{u} :=
  MainSubmission.source_proposition_7_1
theorem source_corollary_7_2 : ObstructionSubmission.FullSnowflakeResult.{u,v,w} :=
  ObstructionSubmission.source_corollary_7_2
end FullNumberedResults
end RicciVerification.Checked
