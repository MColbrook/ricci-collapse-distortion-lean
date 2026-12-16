module

public import RicciVerification.BlowdownFullMaps
public import RicciVerification.BlowdownNormBoxDistance
public import RicciVerification.BlowdownTargetCoordinates

/-! Uniform target-ball coverage by the actual full source blowdown maps.
Positive coordinates are dense in the genuine completion. Clamping them
has actual small target cost, and the proved norm-box near-minimizer
comparison bounds the source distance of their exact fixed-angle lifts.
No target coverage or distance convergence is assumed. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace RicciVerification.Blowdown
noncomputable section

 theorem fullToLimit_eventually_covers_ball (p m : ℕ) {T ε : ℝ} (hT : 0<T) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,∀hR : 0<R,∀y : LimitSpace m,
      dist (limitBasepoint m) y<T →
        ∃x : Cartesian.Space p m,
          @dist (Cartesian.Space p m) (fullRescaledMetricSpace p m hR).toDist 0 x<T+ε ∧
          dist (fullToLimit R x) y<ε := by
  let δ : ℝ := ε/32
  let C : ℝ := 1+ε/(16*(T+1)+ε)
  have hδ : 0<δ := by dsimp [δ];positivity
  have hden : 0<16*(T+1)+ε := by positivity
  have hfrac : 0<ε/(16*(T+1)+ε) := div_pos hε hden
  have hC : 1<C := by dsimp [C];linarith only [hfrac]
  have hC0 : 0<C := by linarith
  have hC2 : C≤2 := by
    dsimp [C]
    have hf : ε/(16*(T+1)+ε)<1 := (div_lt_iff₀ hden).mpr (by linarith)
    linarith
  have hprod := div_mul_cancel₀ ε hden.ne'
  have hCt : (C-1)*T<ε/16 := by
    dsimp [C]
    nlinarith only [hprod,hfrac,mul_nonneg hfrac.le hε.le]
  have hδeq : 32*δ=ε := by dsimp [δ];ring
  have hbudget : δ+C*(T+3*δ)<T+ε := by
    have hc := mul_le_mul_of_nonneg_right hC2 (show 0≤3*δ by positivity)
    nlinarith only [hCt,hc,hδeq,hε]
  have htwo : 2*δ<ε := by dsimp [δ];linarith
  let B : ℝ := max δ (limitBallBoxBound (T+δ+1))
  have hB : 0≤B := hδ.le.trans (le_max_left _ _)
  have hhalf : 0<δ/2 := by positivity
  have hc := truncated_rescaled_distance_eventually_le_on_box m hhalf hB hC
  filter_upwards [hc] with R hc hR y hy
  obtain ⟨q,hq⟩ := Metric.denseRange_iff.mp (positiveBaseToLimit_denseRange m) y δ hδ
  let u : Reduced.Space m := Cartesian.warpedBaseToReduced q
  have hu : 0≤Reduced.radial u := q.1.property.le
  have huy : dist (baseToLimit u) y<δ := by simpa only [dist_comm] using hq
  have hqu : dist (limitBasepoint m) (baseToLimit u)<T+δ := by
    have ht := dist_triangle (limitBasepoint m) y (baseToLimit u)
    linarith only [ht,hy,hq]
  have hnormu : ‖u‖≤limitBallBoxBound (T+δ+1) := positive_limit_ball_norm_bound q hqu
  let a' : TruncatedBase (δ/2) m := ⟨radialClamp δ (0 : Reduced.Space m),by
    change δ/2<Reduced.radial (radialClamp δ (0 : Reduced.Space m))
    exact (by linarith : δ/2<δ).trans_le (radialClamp_radial_ge δ 0)⟩
  let b' : TruncatedBase (δ/2) m := ⟨radialClamp δ u,by
    change δ/2<Reduced.radial (radialClamp δ u)
    exact (by linarith : δ/2<δ).trans_le (radialClamp_radial_ge δ u)⟩
  have hnorma : ‖a'.val‖≤B := by
    have h := radialClamp_norm_le hδ.le (0 : Reduced.Space m) (le_refl ‖(0 : Reduced.Space m)‖)
    rw [norm_zero,max_eq_left hδ.le] at h
    exact h.trans (le_max_left _ _)
  have hnormb : ‖b'.val‖≤B := radialClamp_norm_le hδ.le u hnormu
  have hcompare := hc hR a' b' hnorma hnormb
  rw [←truncatedToLimit_dist_eq hhalf a' b'] at hcompare
  have hma := baseToLimit_radialClamp_moves_le hδ (0 : Reduced.Space m) (by simp [Reduced.radial])
  rw [baseToLimit_zero] at hma
  have hma' : dist (baseToLimit a'.val) (limitBasepoint m)≤δ := by simpa only [dist_comm] using hma
  have hmb := baseToLimit_radialClamp_moves_le hδ u hu
  have hpair : dist (baseToLimit a'.val) (baseToLimit b'.val)<T+3*δ := by
    have h1 := dist_triangle (baseToLimit a'.val) (limitBasepoint m) (baseToLimit b'.val)
    have h2 := dist_triangle (limitBasepoint m) (baseToLimit u) (baseToLimit b'.val)
    linarith only [h1,h2,hma',hmb,hqu]
  have hmove := rescaled_radialClamp_moves_le hR hδ (0 : Reduced.Space m) (by simp [Reduced.radial])
  have hsource : @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 b'.val<T+ε := by
    have ht := @dist_triangle (Reduced.Space m) (rescaledMetricSpace m R hR).toPseudoMetricSpace 0 a'.val b'.val
    have hm := mul_lt_mul_of_pos_left hpair hC0
    have hb : @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 b'.val<δ+C*(T+3*δ) := by
      linarith only [ht,hmove,hcompare,hm]
    exact hb.trans hbudget
  have hbr : 0≤Reduced.radial b'.val := hδ.le.trans (radialClamp_radial_ge δ u)
  have hs0 : fullAxisSection p R (0 : Reduced.Space m)=0 := by
    change (axisSection p m) ((rescaling m R) 0)=0
    rw [(rescaling m R).map_zero,(axisSection p m).map_zero]
  have hsection := fullAxisSection_dist (p := p) hR (0 : Reduced.Space m) b'.val (by simp [Reduced.radial]) hbr
  rw [hs0] at hsection
  refine ⟨fullAxisSection p R b'.val,?_,?_⟩
  · rw [hsection]
    exact hsource
  · rw [fullToLimit_section hR b'.val hbr]
    have ht := dist_triangle (baseToLimit b'.val) (baseToLimit u) y
    have hmb' : dist (baseToLimit b'.val) (baseToLimit u)≤δ := by simpa only [dist_comm] using hmb
    linarith only [ht,hmb',huy,htwo]

#print axioms fullToLimit_eventually_covers_ball
end
end RicciVerification.Blowdown
