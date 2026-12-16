module

public import RicciVerification.EuclideanRealization
public import RicciVerification.HilbertNonembedding

/-! Actual complete positive-Ricci, Hilbert-nonembedding models on literal
standard real Euclidean spaces. Canonical smooth pullback, induced path
metric, completeness and Ricci naturality are reused from the owned
EuclideanRealization, retaining its Tau Ceti/Mathlib attribution. The
same Cartesian metric supplies nonembedding. This packages those clauses
of Theorem1.1; its arbitrary-measure L1 and limit clauses remain separate. -/
@[expose] public section
open Bundle Manifold
open scoped ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.EuclideanRealization
noncomputable section

 theorem metricSpace_dist_eq (p m : ℕ) (x y : Space p m) :
    @dist (Space p m) (metricSpace p m).toDist x y=
      @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
        (diffeomorph p m x) (diffeomorph p m y) := rfl

 theorem no_quasi_isometric_hilbert {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {p m : ℕ}
    (hp : 9≤p) (hm : m=1 ∨ m=2) :
    ¬∃(f : Space p m → H)(A B : ℝ),1≤A ∧ 0≤B ∧
      ∀x y,@dist (Space p m) (metricSpace p m).toDist x y/A-B≤‖f y-f x‖ ∧
        ‖f y-f x‖≤A*@dist (Space p m) (metricSpace p m).toDist x y+B := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  rintro ⟨f,A,B,hA,hB,hf⟩
  apply HilbertVertical.source_no_quasi_isometric_hilbert (H := H) hp hm
  refine ⟨fun x => f ((diffeomorph p m).symm x),A,B,hA,hB,?_⟩
  intro x y
  have h := hf ((diffeomorph p m).symm x) ((diffeomorph p m).symm y)
  simpa only [metricSpace_dist_eq,Diffeomorph.apply_symm_apply] using h

 theorem exists_dimension_model (d m : ℕ) (hm : m=1 ∨ m=2) (hd : 2*m+11≤d) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) ∞
        (EuclideanSpace ℝ (Fin d))
        (fun q : EuclideanSpace ℝ (Fin d) => TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) q),
      ∃dX : MetricSpace (EuclideanSpace ℝ (Fin d)),
        @CompleteSpace (EuclideanSpace ℝ (Fin d)) dX.toUniformSpace ∧
        dX.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace (EuclideanSpace ℝ (Fin d))) ∧
        (∀x y : EuclideanSpace ℝ (Fin d),@edist _ dX.toEDist x y=
          letI : RiemannianBundle (fun q : EuclideanSpace ℝ (Fin d) =>
            TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) q) := ⟨g.toRiemannianMetric⟩
          riemannianEDist 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) x y) ∧
        (∀(x : EuclideanSpace ℝ (Fin d)) (v : TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) x),
          v≠0 → 0<g.ricciTensor x v v) ∧
        (∀(𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H],
          ¬∃(f : EuclideanSpace ℝ (Fin d) → H)(A B : ℝ),1≤A ∧ 0≤B ∧
            ∀x y,@dist _ dX.toDist x y/A-B≤‖f y-f x‖ ∧
              ‖f y-f x‖≤A*@dist _ dX.toDist x y+B) := by
  let p := d-(2*m+2)
  have hp : 9≤p := by dsimp [p];omega
  have hdim : p+2*m+2=d := by dsimp [p];omega
  rw [←hdim]
  refine ⟨metric p m,metricSpace p m,metricSpace_complete p m,metricSpace_topology p m,
    metricSpace_edist_eq p m,positiveRicci hp hm,?_⟩
  intro 𝕜 H _ _ _
  exact no_quasi_isometric_hilbert (𝕜 := 𝕜) (H := H) hp hm

end
end RicciVerification.EuclideanRealization

#print axioms RicciVerification.EuclideanRealization.metricSpace_dist_eq
#print axioms RicciVerification.EuclideanRealization.no_quasi_isometric_hilbert
#print axioms RicciVerification.EuclideanRealization.exists_dimension_model