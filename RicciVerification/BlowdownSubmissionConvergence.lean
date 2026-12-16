module

public import RicciVerification.BlowdownSubmissionModels

/-! Full convergence clauses of independently stated source Proposition6.1.
The actual source tensor determines its metric uniquely. All original
sequence, single-subsequence and real-scale quantifiers are preserved. -/
@[expose] public section
open Filter
open scoped ContDiff Manifold Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace RicciVerification.BlowdownSubmission
noncomputable section

 theorem actual_ratio_convergence {p m : ℕ} (hp : p≠0) :
    RatioConvergence Grushin.positiveMetricSpace (Grushin.boundary 0) p m
      (Cartesian.cartesianMetricSpace p m) := by
  intro R hR hRtop q
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu
    exact (actual_sequence_converges_iff (Blowdown.limitMetric m) R hR q
      (Blowdown.pointAtHeight m u)).mpr
      (Blowdown.full_finite_ratio_common_ambient hp R hR hRtop q hu)
  · intro hescape hzero
    exact (actual_sequence_converges_iff (inferInstance : MetricSpace (FlatSpace m)) R hR q 0).mpr
      (Blowdown.full_collapsed_ratio_common_ambient hp R hR hRtop q hescape hzero)
  · intro σ hσ hescape hfinite
    have hd : sphereDistance p m σ=
        @dist (Blowdown.SphereProductSpace p m) (Blowdown.sphereProductPathMetric hp m σ hσ).toDist :=
      funext fun x => funext fun y => actual_sphere_distance hp hσ x y
    rw [hd,actual_sphere_mark]
    exact (actual_sequence_converges_iff (Blowdown.sphereProductPathMetric hp m σ hσ)
      R hR q (Blowdown.sphereProductBasepoint p m)).mpr
      (Blowdown.full_finite_sphere_ratio_common_ambient hp R hR hRtop q hσ hescape hfinite)
  · intro hescape hinfinite
    exact (actual_sequence_converges_iff (inferInstance : MetricSpace (InfiniteFlatSpace p m))
      R hR q 0).mpr
      (Blowdown.full_infinite_sphere_ratio_common_ambient R hR hRtop q hescape hinfinite)

 theorem actual_subsequence_classification {p m : ℕ} (hp : p≠0) :
    SubsequenceClassification Grushin.positiveMetricSpace (Grushin.boundary 0) p m
      (Cartesian.cartesianMetricSpace p m) := by
  intro R hR hRtop q
  obtain ⟨φ,hφ,hcases⟩ := Blowdown.full_source_common_ambient_subsequence_classification hp R hR hRtop q
  refine ⟨φ,hφ,?_⟩
  rcases hcases with ⟨u,hu,hlim,happrox⟩|⟨hescape,hzero,happrox⟩|
    ⟨σ,hσ,hescape,hfinite,happrox⟩|⟨hescape,hinfinite,happrox⟩
  · exact Or.inl ⟨u,hu,hlim,(actual_sequence_converges_iff (Blowdown.limitMetric m)
      (R ∘ φ) (fun i => hR (φ i)) (q ∘ φ) (Blowdown.pointAtHeight m u)).mpr happrox⟩
  · exact Or.inr (Or.inl ⟨hescape,hzero,(actual_sequence_converges_iff
      (inferInstance : MetricSpace (FlatSpace m)) (R ∘ φ) (fun i => hR (φ i)) (q ∘ φ) 0).mpr happrox⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨σ,hσ,hescape,hfinite,?_⟩))
    have hd : sphereDistance p m σ=
        @dist (Blowdown.SphereProductSpace p m) (Blowdown.sphereProductPathMetric hp m σ hσ).toDist :=
      funext fun x => funext fun y => actual_sphere_distance hp hσ x y
    rw [hd,actual_sphere_mark]
    exact (actual_sequence_converges_iff (Blowdown.sphereProductPathMetric hp m σ hσ)
      (R ∘ φ) (fun i => hR (φ i)) (q ∘ φ) (Blowdown.sphereProductBasepoint p m)).mpr happrox
  · exact Or.inr (Or.inr (Or.inr ⟨hescape,hinfinite,(actual_sequence_converges_iff
      (inferInstance : MetricSpace (InfiniteFlatSpace p m)) (R ∘ φ) (fun i => hR (φ i)) (q ∘ φ) 0).mpr happrox⟩))

 theorem actual_escaping_models_occur {p m : ℕ} (hp : p≠0) :
    AllEscapingModelsOccur p m (Cartesian.cartesianMetricSpace p m) := by
  intro σ hσ T hT ε hε
  obtain ⟨h0,hs,hInf⟩ := Blowdown.three_sphere_common_ambient_regimes hp σ hσ hT hε
  refine ⟨?_,?_,?_⟩
  · filter_upwards [h0] with R hi hR
    rw [actual_radial_mark]
    exact (actual_at_scale_iff (inferInstance : MetricSpace (FlatSpace m)) hR _ _ T ε).mpr (hi hR)
  · filter_upwards [hs] with R hi hR
    have hd : sphereDistance p m σ=
        @dist (Blowdown.SphereProductSpace p m) (Blowdown.sphereProductPathMetric hp m σ hσ).toDist :=
      funext fun x => funext fun y => actual_sphere_distance hp hσ x y
    rw [hd,actual_radial_mark,actual_sphere_mark]
    exact (actual_at_scale_iff (Blowdown.sphereProductPathMetric hp m σ hσ) hR _ _ T ε).mpr (hi hR)
  · filter_upwards [hInf] with R hi hR
    rw [actual_radial_mark]
    exact (actual_at_scale_iff (inferInstance : MetricSpace (InfiniteFlatSpace p m)) hR _ _ T ε).mpr (hi hR)

 theorem actual_fixed_pole_convergence {p m : ℕ} (hp : p≠0) :
    ∀T : ℝ,0<T → ∀ε : ℝ,0<ε → ∀ᶠ R : ℝ in atTop,∀hR : 0<R,
      AtScale (Cartesian.cartesianMetricSpace p m) (yDistance Grushin.positiveMetricSpace m)
        R 0 (atHeight Grushin.positiveMetricSpace (Grushin.boundary 0) m 0) T ε := by
  intro T hT ε hε
  filter_upwards [Blowdown.full_fixed_pole_common_ambient (p:=p) (m:=m) hp hT hε] with R hi hR
  exact (actual_at_scale_iff (Blowdown.limitMetric m) hR 0 (Blowdown.limitBasepoint m) T ε).mpr (hi hR)

 theorem actual_source_convergence {p m : ℕ} (hp : p≠0) :
    SourceConvergence Grushin.positiveMetricSpace (Grushin.boundary 0) p m
      (Cartesian.cartesianMetricSpace p m) :=
    ⟨actual_fixed_pole_convergence hp,actual_ratio_convergence hp,
      actual_subsequence_classification hp,actual_escaping_models_occur hp⟩

 theorem source_convergence_of_paper_metric {p m : ℕ} (hp : p≠0)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,Cartesian.Space p m) ∞ (Cartesian.Space p m)
      (fun q : Cartesian.Space p m => TangentSpace 𝓘(ℝ,Cartesian.Space p m) q))
    (d : MetricSpace (Cartesian.Space p m)) (h : Cartesian.IsPaperMetric p m g d) :
    SourceConvergence Grushin.positiveMetricSpace (Grushin.boundary 0) p m d := by
  have hd := (Cartesian.isPaperMetric_unique g d h).2
  subst d
  exact actual_source_convergence hp

end
end RicciVerification.BlowdownSubmission

#print axioms RicciVerification.BlowdownSubmission.actual_ratio_convergence
#print axioms RicciVerification.BlowdownSubmission.actual_subsequence_classification
#print axioms RicciVerification.BlowdownSubmission.actual_escaping_models_occur
#print axioms RicciVerification.BlowdownSubmission.actual_fixed_pole_convergence
#print axioms RicciVerification.BlowdownSubmission.actual_source_convergence
#print axioms RicciVerification.BlowdownSubmission.source_convergence_of_paper_metric
