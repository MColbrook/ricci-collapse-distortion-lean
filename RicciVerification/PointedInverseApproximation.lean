module

public import RicciVerification.PointedMetricApproximation
import Mathlib.Tactic.Linarith

/-! A proved inverse-map pointed epsilon-approximation criterion.
A model-to-source map is assumed only on an explicit larger model ball;
actual distortion, injectivity, and actual source-ball coverage are
separate hypotheses. A selected inverse gives an approximation in the
source-to-model direction. No metric/GH conclusion is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Geometry
noncomputable section

 theorem pointedApproximation_of_inverse_ball_cover {X Y : Type*}
    (dX : MetricSpace X) (dY : MetricSpace Y) (x0 : X) (y0 : Y) (f : Y → X)
    {T B ε : ℝ} (hT : 0<T) (hε : 0<ε) (hB : T≤B)
    (hf0 : f y0=x0)
    (hinj : Set.InjOn f (@Metric.ball Y dY.toPseudoMetricSpace y0 B))
    (hpair : ∀y z : Y,@dist Y dY.toDist y0 y<B → @dist Y dY.toDist y0 z<B →
      |@dist X dX.toDist (f y) (f z)-@dist Y dY.toDist y z|<ε/2)
    (hcover : ∀x : X,@dist X dX.toDist x0 x<T →
      ∃y : Y,@dist Y dY.toDist y0 y<B ∧ f y=x) :
    ∃ψ : X → Y,IsPointedMetricApproximation dX dY x0 y0 ψ T ε := by
  classical
  letI : MetricSpace X := dX
  letI : MetricSpace Y := dY
  let ψ (x : X) : Y := if hx : dist x0 x<T then Classical.choose (hcover x hx) else y0
  have hψ (x : X) (hx : dist x0 x<T) : dist y0 (ψ x)<B ∧ f (ψ x)=x := by
    have he : ψ x=Classical.choose (hcover x hx) := by simp only [ψ,dif_pos hx]
    rw [he]
    exact Classical.choose_spec (hcover x hx)
  have hy0 : dist y0 y0<B := by rw [dist_self];exact hT.trans_le hB
  have hmem {y : Y} (hy : dist y0 y<B) : y∈@Metric.ball Y dY.toPseudoMetricSpace y0 B := by
    apply Metric.mem_ball.mpr
    simpa only [dist_comm] using hy
  have hψ0 : ψ x0=y0 := by
    have hx0 : dist x0 x0<T := by rw [dist_self];exact hT
    have hs := hψ x0 hx0
    exact hinj (hmem hs.1) (hmem hy0) (hs.2.trans hf0.symm)
  refine ⟨ψ,hψ0,?_,?_⟩
  · intro x x' hx hx'
    have hs := hψ x hx
    have hs' := hψ x' hx'
    have hp := hpair (ψ x) (ψ x') hs.1 hs'.1
    rw [hs.2,hs'.2,abs_sub_comm] at hp
    exact hp.trans (by linarith : ε/2<ε)
  · intro y hy
    have hyB : dist y0 y<B := by linarith only [hy,hB,hε]
    have hp := hpair y0 y hy0 hyB
    rw [hf0] at hp
    have hx : dist x0 (f y)<T := by
      have hh := (abs_lt.mp hp).2
      linarith only [hh,hy,hε]
    have hs := hψ (f y) hx
    have he : ψ (f y)=y := hinj (hmem hs.1) (hmem hyB) hs.2
    refine ⟨f y,hx,?_⟩
    rw [he,dist_self]
    exact hε

#print axioms pointedApproximation_of_inverse_ball_cover
end
end RicciVerification.Geometry