module

public import RicciVerification.GrushinGauge

/-! Preservation of genuine finite-dimensional embedding bounds through the
actual Grushin metric completion. Canonical Mathlib Lipschitz completion
extension and closed-predicate induction are reused (Sebastien Gouezel,
Apache-2.0). A positive-half-plane map still has to be constructed; this
module only proves that the true boundary adds no new embedding hypothesis.
The finite Euclidean dimension is preserved exactly, in particular n=3. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin
noncomputable section
local instance completionEmbeddingPositiveMetric : MetricSpace PositiveSpace := positiveMetricSpace
local instance completionEmbeddingPositivePseudoMetric : PseudoMetricSpace PositiveSpace := positiveMetricSpace.toPseudoMetricSpace
local instance completionEmbeddingPositivePseudoEMetric : PseudoEMetricSpace PositiveSpace := positiveMetricSpace.toPseudoEMetricSpace
local instance completionEmbeddingPositiveUniform : UniformSpace PositiveSpace := positiveMetricSpace.toUniformSpace

/-- The actual canonical extension into the same finite Euclidean target. -/
def completionEmbedding {n : ℕ} (f : PositiveSpace → EuclideanSpace ℝ (Fin n)) :
    HalfPlane → EuclideanSpace ℝ (Fin n) := UniformSpace.Completion.extension f

/-- The map agrees exactly on the genuine dense open half-plane. -/
theorem completionEmbedding_coe {n : ℕ} {f : PositiveSpace → EuclideanSpace ℝ (Fin n)}
    {K : NNReal} (hLip : LipschitzWith K f) (p : PositiveSpace) :
    completionEmbedding f (toHalfPlane p)=f p :=
  UniformSpace.Completion.extension_coe hLip.uniformContinuous p

/-- Upper bounds extend to the genuine completed metric without changing constants. -/
theorem completionEmbedding_lipschitz {n : ℕ} {f : PositiveSpace → EuclideanSpace ℝ (Fin n)}
    {K : NNReal} (hLip : LipschitzWith K f) :
    LipschitzWith K (completionEmbedding f) := hLip.completion_extension

/-- A nonzero lower metric bound also survives on every actual completion point. -/
theorem completionEmbedding_lower {n : ℕ} {f : PositiveSpace → EuclideanSpace ℝ (Fin n)}
    {K : NNReal} (hLip : LipschitzWith K f) {a : ℝ}
    (hLower : ∀ p q, a*dist p q≤dist (f p) (f q)) (x y : HalfPlane) :
    a*dist x y≤dist (completionEmbedding f x) (completionEmbedding f y) := by
  have hF := completionEmbedding_lipschitz hLip
  refine UniformSpace.Completion.induction_on₂
    (p := fun u v : HalfPlane => a*dist u v≤dist (completionEmbedding f u) (completionEmbedding f v)) x y ?_ ?_
  · exact isClosed_le (continuous_const.mul continuous_dist)
      ((hF.continuous.comp continuous_fst).dist (hF.continuous.comp continuous_snd))
  · intro p q
    change a*dist (toHalfPlane p) (toHalfPlane q)≤
      dist (completionEmbedding f (toHalfPlane p)) (completionEmbedding f (toHalfPlane q))
    rw [completionEmbedding_coe hLip,completionEmbedding_coe hLip,toHalfPlane_dist]
    exact hLower p q

/-- A bilipschitz positive map extends injectively in the same literal dimension. -/
theorem completionEmbedding_injective {n : ℕ} {f : PositiveSpace → EuclideanSpace ℝ (Fin n)}
    {K : NNReal} (hLip : LipschitzWith K f) {a : ℝ} (ha : 0<a)
    (hLower : ∀ p q, a*dist p q≤dist (f p) (f q)) :
    Function.Injective (completionEmbedding f) := by
  intro x y hxy
  have hh := completionEmbedding_lower hLip hLower x y
  rw [hxy,dist_self] at hh
  have hd : dist x y=0 := by nlinarith [dist_nonneg (x := x) (y := y)]
  exact dist_eq_zero.mp hd

/-- The extension preserves both global constants, the map and its exact dimension. -/
theorem extend_positive_euclidean_embedding {n : ℕ}
    (f : PositiveSpace → EuclideanSpace ℝ (Fin n)) {K : NNReal}
    (hLip : LipschitzWith K f) {a : ℝ} (ha : 0<a)
    (hLower : ∀ p q, a*dist p q≤dist (f p) (f q)) :
    ∃ F : HalfPlane → EuclideanSpace ℝ (Fin n),
      (∀ p, F (toHalfPlane p)=f p) ∧ Function.Injective F ∧
      ∀ x y, a*dist x y≤dist (F x) (F y) ∧ dist (F x) (F y)≤(K : ℝ)*dist x y := by
  refine ⟨completionEmbedding f,completionEmbedding_coe hLip,
    completionEmbedding_injective hLip ha hLower,?_⟩
  intro x y
  exact ⟨completionEmbedding_lower hLip hLower x y,
    (completionEmbedding_lipschitz hLip).dist_le_mul x y⟩

end
end RicciVerification.Grushin
