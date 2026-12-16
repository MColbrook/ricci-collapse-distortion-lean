module

public import RicciVerification.FarBallCovers
public import RicciVerification.SnowflakeAssouad
public import RicciVerification.MetricUniqueness

/-! Genuine finite Euclidean embeddings of every snowflake of the whole
paper metric, obtained by applying the independently checked constructive
Assouad theorem to the now-proved actual all-center covers. The constants
precede every exact metric realization of the paper tensor. This existence
claim is separate from the sharp Hilbert and L1 lower bounds.
-/
@[expose] public section
open Bundle Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Cartesian
noncomputable section

 theorem source_has_half_ball_covers (p m : ℕ) (hp : p≠0) :
    ∃N : ℕ,@Snowflake.HasHalfBallCovers (Space p m) (cartesianMetricSpace p m) N := by
  obtain ⟨N,hN⟩ := source_uniform_half_covers p m hp
  refine ⟨N,?_⟩
  intro q T hT
  obtain ⟨C,hcard,hC⟩ := hN q T hT
  refine ⟨C,hcard,?_⟩
  intro x hx
  apply hC x
  simpa only [@dist_comm (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace] using hx

 theorem source_snowflake_euclidean_embedding (p m : ℕ) (hp : p≠0)
    {α : ℝ} (hα0 : 0<α) (hα1 : α<1) :
    ∃(n : ℕ) (D : ℝ),0<D ∧ ∃f : Space p m → EuclideanSpace ℝ (Fin n),
      Function.Injective f ∧ ∀x y,
        (@dist (Space p m) (cartesianMetricSpace p m).toDist x y)^α≤dist (f x) (f y) ∧
          dist (f x) (f y)≤D*(@dist (Space p m) (cartesianMetricSpace p m).toDist x y)^α := by
  letI : MetricSpace (Space p m) := cartesianMetricSpace p m
  obtain ⟨N,hcover⟩ := source_has_half_ball_covers p m hp
  obtain ⟨n,D,hD,h⟩ := Snowflake.assouad_embedding_uniform N hα0 hα1
  exact ⟨n,D,hD,h (Space p m) hcover⟩

 theorem paper_snowflake_euclidean_embedding (p m : ℕ) (hp : p≠0)
    {α : ℝ} (hα0 : 0<α) (hα1 : α<1) :
    ∃(n : ℕ) (D : ℝ),0<D ∧
      ∀(g : ContMDiffRiemannianMetric 𝓘(ℝ,Space p m) (∞ : ℕ∞ω)
        (Space p m) (fun q : Space p m => TangentSpace 𝓘(ℝ,Space p m) q))
        (d : MetricSpace (Space p m)),IsPaperMetric p m g d →
        ∃f : Space p m → EuclideanSpace ℝ (Fin n),Function.Injective f ∧
          ∀x y,(@dist (Space p m) d.toDist x y)^α≤dist (f x) (f y) ∧
            dist (f x) (f y)≤D*(@dist (Space p m) d.toDist x y)^α := by
  obtain ⟨n,D,hD,f,hf,hbounds⟩ := source_snowflake_euclidean_embedding p m hp hα0 hα1
  refine ⟨n,D,hD,?_⟩
  intro g d hg
  obtain ⟨_,hd⟩ := isPaperMetric_unique g d hg
  subst d
  exact ⟨f,hf,hbounds⟩

#print axioms source_has_half_ball_covers
#print axioms source_snowflake_euclidean_embedding
#print axioms paper_snowflake_euclidean_embedding
end
end RicciVerification.Cartesian
