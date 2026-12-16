module

public import RicciVerification.PointedMetricApproximation
public import Mathlib.Tactic.Linarith

/-! Quantitative comparison of two targets approximated by the same
pointed source. Approximate inverse choices are constructed from actual
coverage. All metrics, marks, radii and errors are explicit; no inverse
map, target comparison or limit identification is supplied as a premise. -/
@[expose] public section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Geometry
noncomputable section

 theorem pointedApproximation_radius_error {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {x0 : X} {y0 : Y} {f : X → Y} {T ε : ℝ} (hT : 0<T)
    (hf : IsPointedMetricApproximation inferInstance inferInstance x0 y0 f T ε)
    (x : X) (hx : dist x0 x<T) : |dist y0 (f x)-dist x0 x|<ε := by
  have h := hf.2.1 x0 x (by simpa only [dist_self] using hT) hx
  simpa only [hf.1] using h

 theorem pointed_comparison_of_shared_source {X Y Z : Type*}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (x0 : X) (y0 : Y) (z0 : Z) (f : X → Y) (k : X → Z)
    {R η : ℝ} (hR : 0<R) (hη : 0<η)
    (hf : IsPointedMetricApproximation inferInstance inferInstance x0 y0 f (R+10*η) η)
    (hk : IsPointedMetricApproximation inferInstance inferInstance x0 z0 k (R+10*η) η) :
    ∃F : Y → Z,IsPointedMetricApproximation inferInstance inferInstance y0 z0 F R (5*η) := by
  classical
  let T := R+10*η
  have hT : 0<T := by dsimp only [T];linarith only [hR,hη]
  have hpull (y : Y) (hy : dist y0 y<R) :
      ∃x : X,dist x0 x<T ∧ dist (f x) y<η :=
    hf.2.2 y (by linarith only [hy,hη])
  let g (y : Y) : X := if y=y0 then x0 else
    if hy : dist y0 y<R then Classical.choose (hpull y hy) else x0
  have hg0 : g y0=x0 := by simp only [g,if_pos rfl]
  have hnear (y : Y) (hy : dist y0 y<R) :
      dist x0 (g y)<T ∧ dist (f (g y)) y<η := by
    by_cases he : y=y0
    · subst y
      rw [hg0,hf.1]
      exact ⟨by simpa only [dist_self] using hT,by simpa only [dist_self] using hη⟩
    · dsimp only [g]
      rw [if_neg he,dif_pos hy]
      exact Classical.choose_spec (hpull y hy)
  let F : Y → Z := k ∘ g
  refine ⟨F,?_,?_,?_⟩
  · change k (g y0)=z0
    rw [hg0,hk.1]
  · intro y z hy hz
    obtain ⟨hgy,hfy⟩ := hnear y hy
    obtain ⟨hgz,hfz⟩ := hnear z hz
    have hfd := abs_lt.mp (hf.2.1 (g y) (g z) hgy hgz)
    have hkd := abs_lt.mp (hk.2.1 (g y) (g z) hgy hgz)
    have htri1 := dist_triangle4 y (f (g y)) (f (g z)) z
    have htri2 := dist_triangle4 (f (g y)) y z (f (g z))
    rw [dist_comm y (f (g y))] at htri1
    rw [dist_comm z (f (g z))] at htri2
    change |dist (k (g y)) (k (g z))-dist y z|<5*η
    exact abs_lt.mpr ⟨by linarith only [hfd.2,hkd.1,htri1,hfy,hfz,hη],
      by linarith only [hfd.1,hkd.2,htri2,hfy,hfz,hη]⟩
  · intro z hz
    have hzT : dist z0 z<R+10*η-η := by linarith only [hz,hη]
    obtain ⟨x,hxT,hxz⟩ := hk.2.2 z hzT
    have hkr := abs_lt.mp (pointedApproximation_radius_error hT hk x hxT)
    have hktri := dist_triangle z0 z (k x)
    rw [dist_comm z (k x)] at hktri
    have hxR : dist x0 x<R-3*η := by linarith only [hkr.1,hktri,hxz,hz]
    have hfr := abs_lt.mp (pointedApproximation_radius_error hT hf x hxT)
    have hfxR : dist y0 (f x)<R := by linarith only [hfr.2,hxR,hη]
    obtain ⟨hgfxT,hgfx⟩ := hnear (f x) hfxR
    have hfgx := abs_lt.mp (hf.2.1 (g (f x)) x hgfxT hxT)
    have hback : dist (g (f x)) x<2*η := by linarith only [hfgx.1,hgfx]
    have hkgx := abs_lt.mp (hk.2.1 (g (f x)) x hgfxT hxT)
    have hlast := dist_triangle (k (g (f x))) (k x) z
    refine ⟨f x,hfxR,?_⟩
    change dist (k (g (f x))) z<5*η
    linarith only [hkgx.2,hback,hlast,hxz,hη]

end
end RicciVerification.Geometry

#print axioms RicciVerification.Geometry.pointedApproximation_radius_error
#print axioms RicciVerification.Geometry.pointed_comparison_of_shared_source
