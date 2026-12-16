module

public import RicciVerification.ComparisonEmbeddingInverse

/-! Proposition 5.2's actual global comparison Euclidean embedding.
The map has exactly d+2 real coordinates, d=p+2m+2, and distortion at most
three for the genuine comparison Riemannian path metric. A positive
ordinary-distance normalization is accompanied by the same target scaling. -/
@[expose] public section
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace RicciVerification.Comparison
noncomputable section

def distortionThreeEmbedding {p m : ℕ} (S : ℝ) (q : Manifold p m) :
    EuclideanSpace ℝ (Fin (p+2*m+4)) :=
  Real.sqrt (1+Real.pi^2/4) • finiteEuclideanEmbedding S q

theorem distortionThreeEmbedding_dist {p m : ℕ} (S : ℝ) (x y : Manifold p m) :
    dist (distortionThreeEmbedding S x) (distortionThreeEmbedding S y) =
      Real.sqrt (1+Real.pi^2/4)*dist (euclideanEmbedding S x) (euclideanEmbedding S y) := by
  rw [dist_eq_norm]
  change ‖Real.sqrt (1+Real.pi^2/4) • finiteEuclideanEmbedding S x-
      Real.sqrt (1+Real.pi^2/4) • finiteEuclideanEmbedding S y‖ = _
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),← dist_eq_norm,
    finiteEuclideanEmbedding_dist]

theorem distortionThreeEmbedding_bounds {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 0 < S)
    (x y : Manifold p m) :
    compactDistance hS x y ≤ dist (distortionThreeEmbedding S x) (distortionThreeEmbedding S y) ∧
      dist (distortionThreeEmbedding S x) (distortionThreeEmbedding S y) ≤ 3*compactDistance hS x y := by
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  rw [distortionThreeEmbedding_dist]
  constructor
  · exact euclideanEmbedding_inverse hp hS x y
  · have hf := (euclideanEmbedding_lipschitz (p := p) (m := m) hS).dist_le_mul x y
    change dist (euclideanEmbedding S x) (euclideanEmbedding S y) ≤
      Real.sqrt 2*compactDistance hS x y at hf
    have hprod := mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg (1+Real.pi^2/4))
    have hc : Real.sqrt (1+Real.pi^2/4)*Real.sqrt 2 ≤ 3 :=
      by simpa only [mul_comm] using embedding_constant_lt_three.le
    have hd0 : 0 ≤ compactDistance hS x y :=
      @dist_nonneg _ (pathMetricSpace p m S hS).toPseudoMetricSpace _ _
    nlinarith only [hprod,mul_le_mul_of_nonneg_right hc hd0]

theorem distortionThreeEmbedding_injective {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 0 < S) :
    Function.Injective (@distortionThreeEmbedding p m S) := by
  intro x y heq
  have h := (distortionThreeEmbedding_bounds hp hS x y).1
  rw [heq,dist_self] at h
  have hz : @dist (Manifold p m) (pathMetricSpace p m S hS).toDist x y = 0 :=
    le_antisymm h (@dist_nonneg _ (pathMetricSpace p m S hS).toPseudoMetricSpace _ _)
  exact @dist_eq_zero (Manifold p m) (pathMetricSpace p m S hS) x y |>.mp hz

theorem euclidean_embedding_distortion_three {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 0 < S) :
    ∃ f : Manifold p m → EuclideanSpace ℝ (Fin (p+2*m+4)),
      Function.Injective f ∧ ∀ x y, compactDistance hS x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ 3*compactDistance hS x y :=
  ⟨distortionThreeEmbedding S,distortionThreeEmbedding_injective hp hS,distortionThreeEmbedding_bounds hp hS⟩

def normalizedEuclideanEmbedding {p m : ℕ} (S D : ℝ) (q : Manifold p m) :
    EuclideanSpace ℝ (Fin (p+2*m+4)) := D⁻¹ • distortionThreeEmbedding S q

theorem normalizedEuclideanEmbedding_bounds {p m : ℕ} (hp : p ≠ 0) {S D : ℝ}
    (hS : 0 < S) (hD : 0 < D) (x y : Manifold p m) :
    compactDistance hS x y/D ≤ dist (normalizedEuclideanEmbedding S D x) (normalizedEuclideanEmbedding S D y) ∧
      dist (normalizedEuclideanEmbedding S D x) (normalizedEuclideanEmbedding S D y) ≤
        3*(compactDistance hS x y/D) := by
  have hd : dist (normalizedEuclideanEmbedding S D x) (normalizedEuclideanEmbedding S D y) =
      dist (distortionThreeEmbedding S x) (distortionThreeEmbedding S y)/D := by
    rw [dist_eq_norm]
    change ‖D⁻¹ • distortionThreeEmbedding S x-D⁻¹ • distortionThreeEmbedding S y‖ = _
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hD.le),← dist_eq_norm]
    ring
  rw [hd]
  have h := distortionThreeEmbedding_bounds hp hS x y
  constructor
  · exact div_le_div_of_nonneg_right h.1 hD.le
  · have hu := div_le_div_of_nonneg_right h.2 hD.le
    convert! hu using 1; ring

end
end RicciVerification.Comparison
