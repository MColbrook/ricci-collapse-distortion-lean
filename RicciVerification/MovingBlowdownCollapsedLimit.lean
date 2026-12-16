module

public import RicciVerification.MovingBlowdownCollapsedDistance
public import RicciVerification.MovingBlowdownFlatLimit
public import RicciVerification.BlowdownSourceNormalization
public import RicciVerification.PointedMetricRecenter

/-! Full escaping sphere-collapse case of source Proposition 6.1.
The actual full source metrics d_g/R_i converge, in the explicitly
reviewed radius-loss pointed epsilon-approximation sense, to literal
standard R^(2m+2) when r_i/R_i -> infinity and f(r_i)/R_i -> 0.
Arbitrary angular and Heisenberg basepoints are handled by genuine
surjective ambient isometries, not an assumed homogeneity property. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 theorem full_escaping_collapsed_pointed_approximations {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {p m : ℕ} (hp : p≠0)
    (hscale : Tendsto scale l atTop) (hescape : Tendsto (fun i => r i/scale i) l atTop)
    (hf : Tendsto (fun i => paperF (r i)/scale i) l (𝓝 0))
    {T ε : ℝ} (hT : 0<T) (hε : 0<ε) :
    ∀ᶠ i in l,∀hR : 0<scale i,
      Geometry.IsPointedMetricApproximation (fullRescaledMetricSpace p m hR)
        (inferInstance : MetricSpace (FlatSpace m)) (movingFullBasepoint p m (r i)) 0
        (movingFullToFlat (r i) (scale i)) T ε := by
  obtain ⟨hr,hrel⟩ := escaping_radius_parameters hscale hescape
  have hne := (hscale.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ h => h.ne'
  have hd := movingFullToFlat_eventually_distance_error (p := p) (m := m) hp hr hrel hne hf hT hε
  have hb := escaping_movingBase_flat_approximations (m := m) hscale hescape hT hε
  have hc := movingMetricBall_eventually_in_flatBall (m := m) hr hrel hne hT
  filter_upwards [hd,hb,hc,hr.eventually (eventually_gt_atTop (0 : ℝ)),
    hescape.eventually (eventually_ge_atTop (2*T))] with i hi hbi hci hri hratio hR
  refine ⟨movingFullToFlat_basepoint hR.ne' hri.le,hi hR,?_⟩
  intro y hy
  obtain ⟨a,ha,hnear⟩ := (hbi hR).2.2 y hy
  have habox := hci hR a ha
  have har : |Reduced.radial a|<2*T := (radial_abs_le_flat_distance a).trans_lt habox
  have hphysical : (2*T)*scale i≤r i := (le_div_iff₀ hR).mp hratio
  have ha0 : 0≤r i+scale i*Reduced.radial a := by
    have hh : 0≤scale i*(Reduced.radial a+2*T) := mul_nonneg hR.le (by
      have hh := (abs_lt.mp har).1
      linarith)
    nlinarith only [hh,hphysical]
  have hz0 : 0≤r i+scale i*Reduced.radial (0 : Reduced.Space m) := by
    simpa [Reduced.radial] using hri.le
  have hs := movingFullSection_dist (p := p) (r := r i) hR (0 : Reduced.Space m) a hz0 ha0
  rw [movingFullSection_zero] at hs
  refine ⟨movingFullSection p (r i) (scale i) a,by rw [hs];exact ha,?_⟩
  change dist (flatCoordinates m (movingFullCoordinates (r i) (scale i)
    (movingFullSection p (r i) (scale i) a))) y<ε
  rw [movingFullCoordinates_section hR.ne' a ha0]
  exact hnear

 theorem arbitrary_escaping_collapsed_pointed_approximations {ι : Type*} {l : Filter ι}
    {scale : ι → ℝ} {p m : ℕ} (hp : p≠0) (q : ι → Cartesian.Space p m)
    (hscale : Tendsto scale l atTop)
    (hescape : Tendsto (fun i => Real.sqrt (Cartesian.radiusSquared (q i))/scale i) l atTop)
    (hf : Tendsto (fun i => paperF (Real.sqrt (Cartesian.radiusSquared (q i)))/scale i) l (𝓝 0))
    {T ε : ℝ} (hT : 0<T) (hε : 0<ε) :
    ∀ᶠ i in l,∀hR : 0<scale i,
      Geometry.IsPointedMetricApproximation (fullRescaledMetricSpace p m hR)
        (inferInstance : MetricSpace (FlatSpace m)) (q i) 0
        (fun x => movingFullToFlat (Real.sqrt (Cartesian.radiusSquared (q i))) (scale i)
          (sourceNormalize (q i) x)) T ε := by
  filter_upwards [full_escaping_collapsed_pointed_approximations (p := p) (m := m) hp
    hscale hescape hf hT hε] with i hi hR
  have hpoint : sourceNormalize (q i) (q i)=
      movingFullBasepoint p m (Real.sqrt (Cartesian.radiusSquared (q i))) := by
    rw [sourceNormalize_at_point]
    rfl
  exact Geometry.pointedApproximation_precompose (fullRescaledMetricSpace p m hR)
    (fullRescaledMetricSpace p m hR) (inferInstance : MetricSpace (FlatSpace m)) (q i)
    (movingFullBasepoint p m (Real.sqrt (Cartesian.radiusSquared (q i)))) 0
    (sourceNormalize (q i)) (movingFullToFlat (Real.sqrt (Cartesian.radiusSquared (q i))) (scale i))
    hpoint (sourceNormalize_divided_distance hR (q i)) (sourceNormalize_surjective (q i)) (hi hR)

#print axioms full_escaping_collapsed_pointed_approximations
#print axioms arbitrary_escaping_collapsed_pointed_approximations
end
end RicciVerification.Blowdown