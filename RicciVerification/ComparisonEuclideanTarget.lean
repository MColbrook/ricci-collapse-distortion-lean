module

public import RicciVerification.ComparisonEmbeddingForward

/-! The genuine Euclidean product embedding target has exactly d+2 real
coordinates, d=p+2m+2. The standard Mathlib orthonormal-basis representation
provides an actual linear isometry to the canonical real Euclidean space. -/
@[expose] public section
open scoped InnerProductSpace
set_option maxHeartbeats 500000
namespace RicciVerification.Comparison
noncomputable section

theorem embeddingSpace_finrank (p m : ℕ) :
    Module.finrank ℝ (EmbeddingSpace p m) = p+2*m+4 := by
  have h1 := (WithLp.linearEquiv 2 ℝ (ℝ × LatitudeHopfSpace p m)).finrank_eq
  have h2 := (WithLp.linearEquiv 2 ℝ (Cartesian.AngularAmbient p × Compact.HopfAmbient m)).finrank_eq
  rw [Module.finrank_prod,Module.finrank_self] at h1
  rw [Module.finrank_prod] at h2
  simp only [Cartesian.AngularAmbient,Compact.HopfAmbient,finrank_euclideanSpace,
    Fintype.card_fin,TauCeti.finrank_real_euclideanSpace_complex] at h2
  change Module.finrank ℝ (EmbeddingSpace p m) = _ at h1
  change Module.finrank ℝ (LatitudeHopfSpace p m) = _ at h2
  omega

def embeddingTargetIsometry (p m : ℕ) :
    EmbeddingSpace p m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (p+2*m+4)) :=
  ((stdOrthonormalBasis ℝ (EmbeddingSpace p m)).reindex (finCongr (embeddingSpace_finrank p m))).repr

def finiteEuclideanEmbedding {p m : ℕ} (S : ℝ) (q : Manifold p m) :
    EuclideanSpace ℝ (Fin (p+2*m+4)) :=
  embeddingTargetIsometry p m (euclideanEmbedding S q)

theorem finiteEuclideanEmbedding_dist {p m : ℕ} (S : ℝ) (x y : Manifold p m) :
    dist (finiteEuclideanEmbedding S x) (finiteEuclideanEmbedding S y) =
      dist (euclideanEmbedding S x) (euclideanEmbedding S y) :=
  (embeddingTargetIsometry p m).dist_map _ _

end
end RicciVerification.Comparison
