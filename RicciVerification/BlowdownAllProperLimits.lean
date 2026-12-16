module

public import RicciVerification.ProperPointedLimitUniqueness
public import RicciVerification.SourceCommonAmbient
public import RicciVerification.AllLimitEuclideanEmbeddings
public import RicciVerification.BlowdownLimitProper

/-! Every proper limit supplied with the actual common-ambient blowdown
convergence admits a Euclidean embedding with ONE absolute distortion.
The original limit persists along the ONE classification subsequence,
marked proper-limit uniqueness identifies it with the actual selected
model, and its actual model embedding is transported without changing
its constant. No arbitrary-limit identification is an assumption. -/
@[expose] public section
open Filter
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
universe u
namespace RicciVerification.Blowdown
noncomputable section

 theorem euclidean_embedding_precompose_isometry {X Z : Type*}
    [MetricSpace X] [MetricSpace Z] {n : ℕ} {C : ℝ}
    (E : X ≃ᵢ Z) (f : Z → EuclideanSpace ℝ (Fin n)) (hfi : Function.Injective f)
    (hf : ∀x y,dist x y≤dist (f x) (f y) ∧ dist (f x) (f y)≤C*dist x y) :
    ∃g : X → EuclideanSpace ℝ (Fin n),Function.Injective g ∧
      ∀x y,dist x y≤dist (g x) (g y) ∧ dist (g x) (g y)≤C*dist x y := by
  refine ⟨f ∘ E,hfi.comp E.injective,?_⟩
  intro x y
  simpa only [Function.comp_apply,E.dist_eq] using hf (E x) (E y)

 theorem all_proper_common_ambient_blowdown_limits_embed :
    ∃C : ℝ,1≤C ∧ ∀(p m : ℕ)(hp : p≠0)(R : ℕ → ℝ)
      (hR : ∀i,0<R i)(hRtop : Tendsto R atTop atTop)(q : ℕ → Cartesian.Space p m)
      (Y : Type u) [MetricSpace Y] [ProperSpace Y] (y0 : Y),
      FullSourceSequenceCommonAmbient p m R hR q inferInstance y0 →
      ∃(n : ℕ)(f : Y → EuclideanSpace ℝ (Fin n)),Function.Injective f ∧
        ∀x y,dist x y≤dist (f x) (f y) ∧ dist (f x) (f y)≤C*dist x y := by
  obtain ⟨C,hC,hYEmbed,hSphereEmbed,hFlatEmbed⟩ := all_limit_models_absolute_euclidean_embedding
  refine ⟨C,hC,?_⟩
  intro p m hp R hR hRtop q Y dY hYProper y0 hYLimit
  obtain ⟨φ,hφ,hcases⟩ := full_source_common_ambient_subsequence_classification hp R hR hRtop q
  have hYφ : FullSourceSequenceCommonAmbient p m (R ∘ φ) (fun i => hR (φ i))
      (q ∘ φ) inferInstance y0 := by
    intro T hT ε hε
    exact hφ.tendsto_atTop.eventually (hYLimit T hT ε hε)
  rcases hcases with ⟨a,ha,hρ,hmodel⟩|⟨hρ,hzero,hmodel⟩|
    ⟨σ,hσ,hρ,hfinite,hmodel⟩|⟨hρ,hinfinite,hmodel⟩
  · obtain ⟨E,_hmark⟩ := Geometry.proper_common_ambient_limit_unique atTop
      (fun i => fullRescaledMetricSpace p m (hR (φ i))) (q ∘ φ) y0 (pointAtHeight m a) hYφ hmodel
    obtain ⟨f,hfi,hf⟩ := hYEmbed m
    obtain ⟨g,hgi,hg⟩ := euclidean_embedding_precompose_isometry E f hfi hf
    exact ⟨2*m+3,g,hgi,hg⟩
  · obtain ⟨E,_hmark⟩ := Geometry.proper_common_ambient_limit_unique atTop
      (fun i => fullRescaledMetricSpace p m (hR (φ i))) (q ∘ φ) y0 (0 : FlatSpace m) hYφ hmodel
    obtain ⟨f,hfi,hf⟩ := hFlatEmbed (2*m+2)
    obtain ⟨g,hgi,hg⟩ := euclidean_embedding_precompose_isometry E f hfi hf
    exact ⟨2*m+2,g,hgi,hg⟩
  · letI : MetricSpace (SphereProductSpace p m) := sphereProductPathMetric hp m σ hσ
    letI : PseudoMetricSpace (SphereProductSpace p m) :=
      (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace
    letI : PseudoEMetricSpace (SphereProductSpace p m) :=
      (sphereProductPathMetric hp m σ hσ).toPseudoEMetricSpace
    letI : UniformSpace (SphereProductSpace p m) :=
      (sphereProductPathMetric hp m σ hσ).toUniformSpace
    letI : Dist (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toDist
    letI : EDist (SphereProductSpace p m) := (sphereProductPathMetric hp m σ hσ).toEDist
    letI : ProperSpace (SphereProductSpace p m) := sphereProductPathMetric_proper hp m hσ
    obtain ⟨E,_hmark⟩ := Geometry.proper_common_ambient_limit_unique atTop
      (fun i => fullRescaledMetricSpace p m (hR (φ i))) (q ∘ φ) y0 (sphereProductBasepoint p m) hYφ hmodel
    obtain ⟨f,hfi,hf⟩ := hSphereEmbed p m hp σ hσ
    obtain ⟨g,hgi,hg⟩ := euclidean_embedding_precompose_isometry E f hfi hf
    exact ⟨p+2*m+3,g,hgi,hg⟩
  · obtain ⟨E,_hmark⟩ := Geometry.proper_common_ambient_limit_unique atTop
      (fun i => fullRescaledMetricSpace p m (hR (φ i))) (q ∘ φ) y0 (0 : InfiniteFlatSpace p m) hYφ hmodel
    obtain ⟨f,hfi,hf⟩ := hFlatEmbed (p+2*m+2)
    obtain ⟨g,hgi,hg⟩ := euclidean_embedding_precompose_isometry E f hfi hf
    exact ⟨p+2*m+2,g,hgi,hg⟩

end
end RicciVerification.Blowdown

#print axioms RicciVerification.Blowdown.euclidean_embedding_precompose_isometry
#print axioms RicciVerification.Blowdown.all_proper_common_ambient_blowdown_limits_embed
