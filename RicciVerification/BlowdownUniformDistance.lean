module

public import RicciVerification.BlowdownTruncatedComparison
public import RicciVerification.BlowdownBoundaryCoordinates
public import RicciVerification.BlowdownDistanceError

/-! Actual uniform ambient distance convergence of the rescaled radial
bases to the literal completed Grushin product, including the axis. The
proof clamps to a positive radius, uses both true near-minimizer bounds,
and pays the actual radial-motion error in both metrics. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

 theorem baseToLimit_eventually_distance_error (m : ℕ) {T ε : ℝ} (hT : 0<T) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,∀hR : 0<R,∀a b : Reduced.Space m,
      0≤Reduced.radial a → 0≤Reduced.radial b →
      @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 a<T →
      @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 b<T →
        |dist (baseToLimit a) (baseToLimit b)-
          @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist a b|<ε := by
  let δ : ℝ := ε/16
  let C : ℝ := 1+ε/(8*(T+1))
  obtain ⟨hδ,hC,htol⟩ := explicit_comparison_tolerance hε hT
  change 0<δ at hδ
  change 1<C at hC
  change 4*δ+(C-1)*(2*T)<ε at htol
  have hhalf : 0<δ/2 := by positivity
  have hTd : 0<T+δ := add_pos hT hδ
  have hl := truncated_limit_distance_eventually_le m hhalf hTd hC
  have hr := truncated_rescaled_distance_eventually_le m hhalf hTd hC
  filter_upwards [hl,hr] with R hl hr hR a b ha hb hda hdb
  let a' : TruncatedBase (δ/2) m := ⟨radialClamp δ a,by
    change δ/2<Reduced.radial (radialClamp δ a)
    exact (by linarith : δ/2<δ).trans_le (radialClamp_radial_ge δ a)⟩
  let b' : TruncatedBase (δ/2) m := ⟨radialClamp δ b,by
    change δ/2<Reduced.radial (radialClamp δ b)
    exact (by linarith : δ/2<δ).trans_le (radialClamp_radial_ge δ b)⟩
  have hda' : @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 a'.val<T+δ :=
    (rescaled_radialClamp_origin_dist_le hR hδ a ha).trans_lt (by linarith only [hda])
  have hdb' : @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 b'.val<T+δ :=
    (rescaled_radialClamp_origin_dist_le hR hδ b hb).trans_lt (by linarith only [hdb])
  have hED := hl hR a' b' hda' hdb'
  have hDE := hr hR a' b' hda' hdb'
  rw [←truncatedToLimit_dist_eq hhalf a' b'] at hED hDE
  have hD' : @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist a'.val b'.val≤2*T := by
    have hcontract := rescaled_radialClamp_dist_le hR hδ a b
    have htri := @dist_triangle (Reduced.Space m) (rescaledMetricSpace m R hR).toPseudoMetricSpace a 0 b
    rw [@dist_comm (Reduced.Space m) (rescaledMetricSpace m R hR).toPseudoMetricSpace a 0] at htri
    change @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist
      (radialClamp δ a) (radialClamp δ b)≤2*T
    linarith only [hcontract,htri,hda,hdb]
  have herror := clamp_factor_error hC.le hD'
    (rescaled_radialClamp_pair_error hR hδ a b ha hb)
    (baseToLimit_radialClamp_pair_error hδ a b ha hb) hED hDE
  exact herror.trans_lt htol

#print axioms baseToLimit_eventually_distance_error
end
end RicciVerification.Blowdown
