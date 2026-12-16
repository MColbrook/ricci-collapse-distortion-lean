module

public import RicciVerification.BlowdownSubsequenceClassification
public import RicciVerification.PointedMetricCouplingInverse

/-! Actual common-ambient source convergence and exhaustive subsequence
alternatives. The generic proved equivalence is applied to the actual
source metrics and moving marks, preserving all four literal models.
The fixed pole conclusion holds at every sufficiently large positive
real scale, without subsequence extraction. No Wu embedding or abstract
uniqueness/identification theorem for other formal limit notions is
assumed or claimed by this module. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace RicciVerification.Blowdown
noncomputable section

 def FullSourceSequenceCommonAmbient {Y : Type*} (p m : ℕ) (R : ℕ → ℝ)
    (hR : ∀i,0<R i) (q : ℕ → Cartesian.Space p m) (dY : MetricSpace Y) (oY : Y) : Prop :=
    ∀T : ℝ,0<T → ∀ε : ℝ,0<ε →
      ∀ᶠ i : ℕ in atTop,
        Geometry.IsPointedCommonAmbientApproximation (fullRescaledMetricSpace p m (hR i)) dY (q i) oY T ε

 theorem full_source_sequence_common_ambient_iff {Y : Type*} (p m : ℕ) (R : ℕ → ℝ)
    (hR : ∀i,0<R i) (q : ℕ → Cartesian.Space p m) (dY : MetricSpace Y) (oY : Y) :
    FullSourceSequenceApproximates p m R hR q dY oY ↔
      FullSourceSequenceCommonAmbient p m R hR q dY oY :=
    Geometry.pointed_approximation_iff_common_ambient atTop
      (fun i => fullRescaledMetricSpace p m (hR i)) dY q oY

 theorem full_fixed_pole_common_ambient {p m : ℕ} (hp : p≠0)
    {T ε : ℝ} (hT : 0<T) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,∀hR : 0<R,
      Geometry.IsPointedCommonAmbientApproximation (fullRescaledMetricSpace p m hR) (limitMetric m)
        (0 : Cartesian.Space p m) (limitBasepoint m) T ε := by
  have hη : 0<ε/4 := by linarith only [hε]
  filter_upwards [fullToLimit_eventually_pointed_approximation (p := p) (m := m) hp
    (show 0<T+ε by linarith only [hT,hε]) hη] with R hi hR
  exact Geometry.commonAmbient_of_pointedApproximation (fullRescaledMetricSpace p m hR)
    (limitMetric m) 0 (limitBasepoint m) (fullToLimit R) hT hε hη
    (by linarith only [hε]) (hi hR)

 theorem full_source_common_ambient_subsequence_classification {p m : ℕ} (hp : p≠0)
    (R : ℕ → ℝ) (hR : ∀i,0<R i) (hRtop : Tendsto R atTop atTop)
    (q : ℕ → Cartesian.Space p m) :
    let ρ := fun i => Real.sqrt (Cartesian.radiusSquared (q i))/R i
    let θ := fun i => paperF (Real.sqrt (Cartesian.radiusSquared (q i)))/R i
    ∃φ : ℕ → ℕ,StrictMono φ ∧
      ((∃u : ℝ,0≤u ∧ Tendsto (ρ ∘ φ) atTop (𝓝 u) ∧
        FullSourceSequenceCommonAmbient p m (R ∘ φ) (fun i => hR (φ i)) (q ∘ φ)
          (limitMetric m) (pointAtHeight m u)) ∨
      (Tendsto (ρ ∘ φ) atTop atTop ∧ Tendsto (θ ∘ φ) atTop (𝓝 0) ∧
        FullSourceSequenceCommonAmbient p m (R ∘ φ) (fun i => hR (φ i)) (q ∘ φ)
          (inferInstance : MetricSpace (FlatSpace m)) 0) ∨
      (∃(σ : ℝ) (hσ : 0<σ),Tendsto (ρ ∘ φ) atTop atTop ∧ Tendsto (θ ∘ φ) atTop (𝓝 σ) ∧
        FullSourceSequenceCommonAmbient p m (R ∘ φ) (fun i => hR (φ i)) (q ∘ φ)
          (sphereProductPathMetric hp m σ hσ) (sphereProductBasepoint p m)) ∨
      (Tendsto (ρ ∘ φ) atTop atTop ∧ Tendsto (θ ∘ φ) atTop atTop ∧
        FullSourceSequenceCommonAmbient p m (R ∘ φ) (fun i => hR (φ i)) (q ∘ φ)
          (inferInstance : MetricSpace (InfiniteFlatSpace p m)) 0)) := by
  obtain ⟨φ,hφ,hcases⟩ := full_source_subsequence_classification hp R hR hRtop q
  refine ⟨φ,hφ,?_⟩
  rcases hcases with ⟨u,hu,hlim,happrox⟩|⟨hescape,hzero,happrox⟩|
    ⟨σ,hσ,hescape,hfinite,happrox⟩|⟨hescape,hinfinite,happrox⟩
  · exact Or.inl ⟨u,hu,hlim,(full_source_sequence_common_ambient_iff p m (R ∘ φ)
      (fun i => hR (φ i)) (q ∘ φ) (limitMetric m) (pointAtHeight m u)).mp happrox⟩
  · exact Or.inr (Or.inl ⟨hescape,hzero,(full_source_sequence_common_ambient_iff p m (R ∘ φ)
      (fun i => hR (φ i)) (q ∘ φ) (inferInstance : MetricSpace (FlatSpace m)) 0).mp happrox⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨σ,hσ,hescape,hfinite,
      (full_source_sequence_common_ambient_iff p m (R ∘ φ) (fun i => hR (φ i)) (q ∘ φ)
        (sphereProductPathMetric hp m σ hσ) (sphereProductBasepoint p m)).mp happrox⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hescape,hinfinite,
      (full_source_sequence_common_ambient_iff p m (R ∘ φ) (fun i => hR (φ i)) (q ∘ φ)
        (inferInstance : MetricSpace (InfiniteFlatSpace p m)) 0).mp happrox⟩))

#print axioms full_source_sequence_common_ambient_iff
#print axioms full_fixed_pole_common_ambient
#print axioms full_source_common_ambient_subsequence_classification
end
end RicciVerification.Blowdown
