module

public import RicciVerification.MovingBlowdownFullMaps
public import RicciVerification.MovingBlowdownBallConfinement
public import RicciVerification.MovingBlowdownSphericalError

/-! True spherical-fibre errors on balls centered at escaping radii.
The radius control comes from genuine quotient contraction and the
proved moving-ball confinement. Every ambient pair error retains the
actual source metric and actual axis-inclusive spherical section. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 theorem movingFullCoordinates_eventually_flat_bound {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {p m : ℕ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hscale : ∀ᶠ i in l,scale i≠0) {T : ℝ} (hT : 0<T) :
    ∀ᶠ i in l,∀hR : 0<scale i,∀q : Cartesian.Space p m,
      @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
        (movingFullBasepoint p m (r i)) q<T →
      @dist (Reduced.Space m) (flatMetricSpace m).toDist 0 (movingFullCoordinates (r i) (scale i) q)<2*T := by
  filter_upwards [movingMetricBall_eventually_in_flatBall (m := m) hr hrel hscale hT,
    hr.eventually (eventually_gt_atTop (0 : ℝ))] with i hi hri hR q hq
  have hd := movingFullCoordinates_dist_le (r := r i) hR (movingFullBasepoint p m (r i)) q
  rw [movingFullCoordinates_basepoint hR.ne' hri.le] at hd
  exact hi hR _ (hd.trans_lt hq)

 theorem movingFullRadius_eventually_le {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {p m : ℕ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hscale : ∀ᶠ i in l,scale i≠0) {T : ℝ} (hT : 0<T) :
    ∀ᶠ i in l,∀hR : 0<scale i,∀q : Cartesian.Space p m,
      @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist
        (movingFullBasepoint p m (r i)) q<T →
      Real.sqrt (Cartesian.radiusSquared q)≤r i+scale i*(2*T) := by
  filter_upwards [movingFullCoordinates_eventually_flat_bound (p := p) (m := m) hr hrel hscale hT]
    with i hi hR q hq
  have hb := hi hR q hq
  have ha := radial_abs_le_flat_distance (movingFullCoordinates (r i) (scale i) q)
  have har := (le_abs_self (Reduced.radial (movingFullCoordinates (r i) (scale i) q))).trans ha
  rw [movingFullCoordinates_radius (r := r i) hR.ne']
  exact add_le_add (le_refl (r i)) (mul_le_mul_of_nonneg_left (har.trans hb.le) hR.le)

 theorem movingFullCoordinates_pair_error {p m : ℕ} (hp : p≠0) {r R B : ℝ} (hR : 0<R)
    (x y : Cartesian.Space p m)
    (hx : Real.sqrt (Cartesian.radiusSquared x)≤r+R*B)
    (hy : Real.sqrt (Cartesian.radiusSquared y)≤r+R*B) :
    |@dist (Reduced.Space m) (movingMetricSpace m r R hR).toDist
        (movingFullCoordinates r R x) (movingFullCoordinates r R y)-
      @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist x y|≤2*movingSphericalError r R B := by
  have hf (q : Cartesian.Space p m) (hq : Real.sqrt (Cartesian.radiusSquared q)≤r+R*B) :
      @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
        q (axisSection p m (radialMap q))/R≤movingSphericalError r R B := by
    have hb := fibre_section_distance hp q
    rw [completedSection_projection] at hb
    apply (div_le_div_of_nonneg_right hb hR.le).trans
    unfold movingSphericalError
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (paperF_strictMono.monotone hq) Real.pi_pos.le) hR.le
  have hfx := hf x hx
  have hfy := hf y hy
  have h := @dist_dist_dist_le (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
    x y (axisSection p m (radialMap x)) (axisSection p m (radialMap y))
  rw [Real.dist_eq,axisSection_dist (p := p) (radialMap x) (radialMap y)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at h
  have hdiv := div_le_div_of_nonneg_right h hR.le
  have habs (d : ℝ) : |d/R|=|d|/R := by rw [abs_div,abs_of_pos hR]
  rw [add_div,←habs,sub_div] at hdiv
  rw [movingFullCoordinates_dist_eq hR,fullRescaledMetricSpace_dist hR,abs_sub_comm]
  linarith only [hdiv,hfx,hfy]

#print axioms movingFullCoordinates_eventually_flat_bound
#print axioms movingFullRadius_eventually_le
#print axioms movingFullCoordinates_pair_error
end
end RicciVerification.Blowdown