module

public import RicciVerification.NonnegativeSubsequences
public import RicciVerification.BlowdownFiniteMoving
public import RicciVerification.MovingBlowdownCollapsedLimit
public import RicciVerification.MovingFiniteSphereArbitrary
public import RicciVerification.InfiniteMovingArbitrary

/-! Exhaustive actual source subsequence classification in the explicit
radius-loss pointed-approximation sense. Every original basepoint,
rescaled metric, radial ratio and sphere ratio is retained. Canonical
extended-real compactness extracts subsequences; the four separately
proved actual geometric approximation theorems identify their metrics.
This proves no equivalence with a different formal common-ambient pGH
notion and supplies no Wu embedding or uniform distortion conclusion. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace RicciVerification.Blowdown
noncomputable section

 /-- All-radius/all-error approximations for an actual positive source
sequence, with its actual moving source marks and supplied target metric. -/
 def FullSourceSequenceApproximates {Y : Type*} (p m : ℕ) (R : ℕ → ℝ)
    (hR : ∀i,0<R i) (q : ℕ → Cartesian.Space p m) (dY : MetricSpace Y) (oY : Y) : Prop :=
    ∀T : ℝ,0<T → ∀ε : ℝ,0<ε →
      ∀ᶠ i : ℕ in atTop,∃ψ : Cartesian.Space p m → Y,
        Geometry.IsPointedMetricApproximation (fullRescaledMetricSpace p m (hR i)) dY (q i) oY ψ T ε

 theorem full_source_subsequence_classification {p m : ℕ} (hp : p≠0)
    (R : ℕ → ℝ) (hR : ∀i,0<R i) (hRtop : Tendsto R atTop atTop)
    (q : ℕ → Cartesian.Space p m) :
    let ρ := fun i => Real.sqrt (Cartesian.radiusSquared (q i))/R i
    let θ := fun i => paperF (Real.sqrt (Cartesian.radiusSquared (q i)))/R i
    ∃φ : ℕ → ℕ,StrictMono φ ∧
      ((∃u : ℝ,0≤u ∧ Tendsto (ρ ∘ φ) atTop (𝓝 u) ∧
        FullSourceSequenceApproximates p m (R ∘ φ) (fun i => hR (φ i)) (q ∘ φ)
          (limitMetric m) (pointAtHeight m u)) ∨
      (Tendsto (ρ ∘ φ) atTop atTop ∧ Tendsto (θ ∘ φ) atTop (𝓝 0) ∧
        FullSourceSequenceApproximates p m (R ∘ φ) (fun i => hR (φ i)) (q ∘ φ)
          (inferInstance : MetricSpace (FlatSpace m)) 0) ∨
      (∃(σ : ℝ) (hσ : 0<σ),Tendsto (ρ ∘ φ) atTop atTop ∧ Tendsto (θ ∘ φ) atTop (𝓝 σ) ∧
        FullSourceSequenceApproximates p m (R ∘ φ) (fun i => hR (φ i)) (q ∘ φ)
          (sphereProductPathMetric hp m σ hσ) (sphereProductBasepoint p m)) ∨
      (Tendsto (ρ ∘ φ) atTop atTop ∧ Tendsto (θ ∘ φ) atTop atTop ∧
        FullSourceSequenceApproximates p m (R ∘ φ) (fun i => hR (φ i)) (q ∘ φ)
          (inferInstance : MetricSpace (InfiniteFlatSpace p m)) 0)) := by
  let ρ := fun i => Real.sqrt (Cartesian.radiusSquared (q i))/R i
  let θ := fun i => paperF (Real.sqrt (Cartesian.radiusSquared (q i)))/R i
  have hρ (i : ℕ) : 0≤ρ i := div_nonneg (Real.sqrt_nonneg _) (hR i).le
  have hθ (i : ℕ) : 0≤θ i := div_nonneg (paperF_nonneg (Real.sqrt_nonneg _)) (hR i).le
  obtain ⟨φ,hφ,hcases⟩ := two_nonnegative_subsequence_regimes ρ θ hρ hθ
  refine ⟨φ,hφ,?_⟩
  have hRφ : Tendsto (R ∘ φ) atTop atTop := hRtop.comp hφ.tendsto_atTop
  rcases hcases with ⟨u,hu,hlim⟩|⟨hescape,hzero⟩|⟨σ,hσ,hescape,hfinite⟩|⟨hescape,hinfinite⟩
  · refine Or.inl ⟨u,hu,hlim,?_⟩
    exact full_moving_finite_approximations hp (R ∘ φ) (fun i => hR (φ i)) hRφ (q ∘ φ) hlim
  · refine Or.inr (Or.inl ⟨hescape,hzero,?_⟩)
    intro T hT ε hε
    filter_upwards [arbitrary_escaping_collapsed_pointed_approximations hp (q ∘ φ)
      hRφ hescape hzero hT hε] with i hi
    exact ⟨(fun x => movingFullToFlat (Real.sqrt (Cartesian.radiusSquared (q (φ i)))) (R (φ i))
      (sourceNormalize (q (φ i)) x)),hi (hR (φ i))⟩
  · refine Or.inr (Or.inr (Or.inl ⟨σ,hσ,hescape,hfinite,?_⟩))
    intro T hT ε hε
    filter_upwards [arbitrary_escaping_finite_sphere_pointed_approximations hp (q ∘ φ)
      hRφ hescape hfinite hσ hT hε] with i hi
    exact hi (hR (φ i))
  · refine Or.inr (Or.inr (Or.inr ⟨hescape,hinfinite,?_⟩))
    intro T hT ε hε
    filter_upwards [arbitrary_escaping_infinite_sphere_pointed_approximations (q ∘ φ)
      hRφ hescape hinfinite hT hε] with i hi
    exact hi (hR (φ i))

#print axioms full_source_subsequence_classification
end
end RicciVerification.Blowdown