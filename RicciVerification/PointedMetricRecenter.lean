module

public import RicciVerification.PointedMetricApproximation
import Mathlib.Tactic.Linarith

/-! Actual metric approximation transfer under a nearby basepoint and a
surjective distance-preserving source map. The target map is modified
only at its new marked point, with its exact error proved explicitly.
No moving-space convergence or isometry is assumed as a conclusion. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Geometry
noncomputable section

 def retargetPoint {X Y : Type*} (f : X → Y) (x0 : X) (y0 : Y) : X → Y := by
  classical
  exact fun x => if x=x0 then y0 else f x

 theorem pointedApproximation_recenter {X Y : Type*} (dX : MetricSpace X) (dY : MetricSpace Y)
    (oX x0 : X) (oY y0 : Y) (f : X → Y) {T M ε : ℝ} (hT : 0<T) (hε : 0<ε)
    (hX : @dist X dX.toDist oX x0≤M) (hY : @dist Y dY.toDist oY y0≤M)
    (hcenter : @dist Y dY.toDist (f x0) y0<ε/8)
    (hbase : IsPointedMetricApproximation dX dY oX oY f (T+M+1) (ε/4)) :
    IsPointedMetricApproximation dX dY x0 y0 (retargetPoint f x0 y0) T ε := by
  classical
  letI : MetricSpace X := dX
  letI : MetricSpace Y := dY
  obtain ⟨hf0,hd,hc⟩ := hbase
  have hchange (x : X) : dist (retargetPoint f x0 y0 x) (f x)≤ε/8 := by
    by_cases hx : x=x0
    · subst x
      have hrev : dist y0 (f x0)<ε/8 := by simpa only [dist_comm] using hcenter
      simpa [retargetPoint] using hrev.le
    · simp only [retargetPoint,if_neg hx,dist_self]
      linarith only [hε]
  have hins (x : X) (hx : dist x0 x<T) : dist oX x<T+M+1 := by
    have ht := dist_triangle oX x0 x
    linarith only [ht,hX,hx]
  have hx0 : dist oX x0<T+M+1 := by linarith only [hX,hT]
  refine ⟨by simp [retargetPoint],?_,?_⟩
  · intro x y hx hy
    have hdf := hd x y (hins x hx) (hins y hy)
    have hxg := hchange x
    have hyg := hchange y
    have hfour := dist_dist_dist_le (retargetPoint f x0 y0 x) (retargetPoint f x0 y0 y) (f x) (f y)
    simp only [Real.dist_eq] at hfour
    have ht := abs_sub_le (dist (retargetPoint f x0 y0 x) (retargetPoint f x0 y0 y))
      (dist (f x) (f y)) (dist x y)
    linarith only [hfour,ht,hxg,hyg,hdf,hε]
  · intro y hy
    have horigin : dist oY y<T+M+1-ε/4 := by
      have ht := dist_triangle oY y0 y
      linarith only [ht,hY,hy,hε]
    obtain ⟨x,hx,hnear⟩ := hc y horigin
    have hdf := hd x0 x hx0 hx
    have hn := neg_le_abs (dist (f x0) (f x)-dist x0 x)
    have ht1 := dist_triangle (f x0) y0 (f x)
    have ht2 := dist_triangle y0 y (f x)
    have hnear' : dist y (f x)<ε/4 := by simpa only [dist_comm] using hnear
    have hxnew : dist x0 x<T := by
      linarith only [hdf,hn,ht1,ht2,hcenter,hnear',hy,hε]
    refine ⟨x,hxnew,?_⟩
    have ht := dist_triangle (retargetPoint f x0 y0 x) (f x) y
    have hxg := hchange x
    linarith only [ht,hxg,hnear,hε]

 theorem pointedApproximation_precompose {X Z Y : Type*}
    (dX : MetricSpace X) (dZ : MetricSpace Z) (dY : MetricSpace Y)
    (oX : X) (oZ : Z) (oY : Y) (e : X → Z) (f : Z → Y) {T ε : ℝ}
    (hpoint : e oX=oZ)
    (he : ∀x y,@dist Z dZ.toDist (e x) (e y)=@dist X dX.toDist x y)
    (hs : Function.Surjective e)
    (hf : IsPointedMetricApproximation dZ dY oZ oY f T ε) :
    IsPointedMetricApproximation dX dY oX oY (f ∘ e) T ε := by
  obtain ⟨hf0,hd,hc⟩ := hf
  refine ⟨by simpa only [Function.comp_apply,hpoint] using hf0,?_,?_⟩
  · intro x y hx hy
    have hx' : @dist Z dZ.toDist oZ (e x)<T := by rw [←hpoint,he];exact hx
    have hy' : @dist Z dZ.toDist oZ (e y)<T := by rw [←hpoint,he];exact hy
    have h := hd (e x) (e y) hx' hy'
    rw [he] at h
    exact h
  · intro y hy
    obtain ⟨z,hz,hnear⟩ := hc y hy
    obtain ⟨x,rfl⟩ := hs z
    refine ⟨x,?_,hnear⟩
    rw [←he, hpoint]
    exact hz

#print axioms pointedApproximation_recenter
#print axioms pointedApproximation_precompose
end
end RicciVerification.Geometry
