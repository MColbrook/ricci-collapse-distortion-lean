module

public import RicciVerification.ProperIsometryLimit
public import TauCeti.Topology.MetricSpace.Isometry.CompactLimit

/-! Two-sided coverage promotes the proper-target limit map to an actual
marked isometry equivalence. Uniform convergence on each compact source
ball and image-closure arguments reuse the pinned TauCeti CompactLimit
and UniformConvergence.Range proofs (Axel Delaval, Zhiyuan Zhang,
Leheng Chen,2026,Apache2). No surjectivity conclusion is an assumption. -/
@[expose] public section
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Geometry
noncomputable section

 theorem isometry_surjective_of_local_approximations {A B ι : Type*}
    [MetricSpace A] [ProperSpace A] [MetricSpace B]
    {l : Filter ι} (f : ι → A → B) (e : A → B) (he : Isometry e) (a : A)
    (hpoint : ∀x,Tendsto (fun i => f i x) l (𝓝 (e x)))
    (hdist : ∀R : ℝ,0≤R →
      TendstoUniformly (fun i (q : Metric.closedBall a R × Metric.closedBall a R) =>
        dist (f i q.1) (f i q.2)) (fun q => dist (q.1 : A) (q.2 : A)) l)
    (hcover : ∀z : B,∃R : ℝ,0≤R ∧ ∀ε : ℝ,0<ε →
      ∃ᶠ i in l,∃x : A,x ∈ Metric.closedBall a R ∧ dist (f i x) z<ε) :
    Function.Surjective e := by
  intro z
  obtain ⟨R,hR,hnear⟩ := hcover z
  let K := Metric.closedBall a R
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall a R)
  have hlocal : Isometry (fun x : K => e x) := he.comp isometry_subtypeVal
  have hlim : TendstoUniformly (fun i (x : K) => f i x) (fun x => e x) l :=
    hlocal.tendstoUniformly_of_distortion_and_pointwise (fun x => hpoint x) (hdist R hR)
  have happrox : ∀ε : ℝ,0<ε → ∃ᶠ i in l,∃x : K,dist (f i x) z<ε := by
    intro ε hε
    apply (hnear ε hε).mono
    rintro i ⟨x,hx,hclose⟩
    exact ⟨⟨x,hx⟩,hclose⟩
  obtain ⟨x,hx⟩ := hlocal.continuous.mem_range_of_uniform_limit_and_approximation hlim happrox
  exact ⟨x,hx⟩

 theorem exists_marked_isometry_equiv_of_local_approximations {A B ι : Type*}
    [MetricSpace A] [ProperSpace A] [MetricSpace B] [ProperSpace B]
    {l : Filter ι} [l.NeBot] (f : ι → A → B) (a : A) (b : B) (r : A → ℝ)
    (hmark : ∀i,f i a=b) (hbound : ∀i x,dist b (f i x)≤r x)
    (hdist : ∀R : ℝ,0≤R →
      TendstoUniformly (fun i (q : Metric.closedBall a R × Metric.closedBall a R) =>
        dist (f i q.1) (f i q.2)) (fun q => dist (q.1 : A) (q.2 : A)) l)
    (hcover : ∀z : B,∃R : ℝ,0≤R ∧ ∀ε : ℝ,0<ε →
      ∀ᶠ i in l,∃x : A,x ∈ Metric.closedBall a R ∧ dist (f i x) z<ε) :
    ∃e : A ≃ᵢ B,e a=b := by
  have hpair (x y : A) : Tendsto (fun i => dist (f i x) (f i y)) l (𝓝 (dist x y)) := by
    let R := max (dist a x) (dist a y)
    have hR : 0≤R := (dist_nonneg (x:=a) (y:=x)).trans (le_max_left _ _)
    let x' : Metric.closedBall a R := ⟨x,by
      change dist x a≤R
      simpa only [dist_comm] using (le_max_left (dist a x) (dist a y))⟩
    let y' : Metric.closedBall a R := ⟨y,by
      change dist y a≤R
      simpa only [dist_comm] using (le_max_right (dist a x) (dist a y))⟩
    exact (hdist R hR).tendsto_at (x',y')
  obtain ⟨U,hU,e,he,hmarkE,hpoint⟩ :=
    exists_marked_bounded_isometric_limit f a b r hmark hbound hpair
  have hdistU (R : ℝ) (hR : 0≤R) :
      TendstoUniformly (fun i (q : Metric.closedBall a R × Metric.closedBall a R) =>
        dist (f i q.1) (f i q.2)) (fun q => dist (q.1 : A) (q.2 : A)) (U : Filter ι) := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    exact hU (Metric.tendstoUniformly_iff.mp (hdist R hR) ε hε)
  have hcoverU (z : B) : ∃R : ℝ,0≤R ∧ ∀ε : ℝ,0<ε →
      ∃ᶠ i in (U : Filter ι),∃x : A,x ∈ Metric.closedBall a R ∧ dist (f i x) z<ε := by
    obtain ⟨R,hR,hh⟩ := hcover z
    exact ⟨R,hR,fun ε hε => Filter.Eventually.frequently (hU (hh ε hε))⟩
  have hsurj := isometry_surjective_of_local_approximations f e he a hpoint hdistU hcoverU
  let E : A ≃ᵢ B :=
    { Equiv.ofBijective e ⟨he.injective,hsurj⟩ with isometry_toFun := he }
  exact ⟨E,hmarkE⟩

end
end RicciVerification.Geometry

#print axioms RicciVerification.Geometry.isometry_surjective_of_local_approximations
#print axioms RicciVerification.Geometry.exists_marked_isometry_equiv_of_local_approximations
