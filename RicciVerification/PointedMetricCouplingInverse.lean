module

public import RicciVerification.PointedMetricCoupling
import Mathlib.Tactic.Linarith

/-! Converse common-ambient comparison and the all-radius/all-error
convergence equivalence. Actual isometric metric restrictions and
triangle inequalities recover the explicit radius-loss approximation,
including exact marks. No compactness, properness, limit-space identity
or unproved uniqueness theorem is assumed. The common-ambient metric
construction reused upstream is credited to Sebastien Gouezel/Mathlib. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Geometry
noncomputable section

 theorem coupling_pair_error {X Y : Type*} (dX : MetricSpace X) (dY : MetricSpace Y)
    (D : MetricSpace (X ⊕ Y))
    (hDX : ∀x x' : X,@dist (X ⊕ Y) D.toDist (Sum.inl x) (Sum.inl x')=@dist X dX.toDist x x')
    (hDY : ∀y y' : Y,@dist (X ⊕ Y) D.toDist (Sum.inr y) (Sum.inr y')=@dist Y dY.toDist y y')
    (x x' : X) (y y' : Y) :
    |@dist Y dY.toDist y y'-@dist X dX.toDist x x'|≤
      @dist (X ⊕ Y) D.toDist (Sum.inl x) (Sum.inr y)+
      @dist (X ⊕ Y) D.toDist (Sum.inl x') (Sum.inr y') := by
  letI : MetricSpace X := dX
  letI : MetricSpace Y := dY
  letI : MetricSpace (X ⊕ Y) := D
  have h1 := dist_triangle4 (Sum.inr y) (Sum.inl x) (Sum.inl x') (Sum.inr y')
  have h2 := dist_triangle4 (Sum.inl x) (Sum.inr y) (Sum.inr y') (Sum.inl x')
  rw [hDX,hDY,dist_comm (Sum.inr y) (Sum.inl x)] at h1
  rw [hDX,hDY,dist_comm (Sum.inr y') (Sum.inl x')] at h2
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

 theorem pointedApproximation_of_commonAmbient {X Y : Type*}
    (dX : MetricSpace X) (dY : MetricSpace Y) (x0 : X) (y0 : Y)
    {T ε δ : ℝ} (hT : 0<T) (hε : 0<ε) (hδ : 0<δ) (hsmall : 2*δ≤ε)
    (h : IsPointedCommonAmbientApproximation dX dY x0 y0 T δ) :
    ∃f : X → Y,IsPointedMetricApproximation dX dY x0 y0 f T ε := by
  classical
  letI : MetricSpace X := dX
  letI : MetricSpace Y := dY
  obtain ⟨D,hDX,hDY,hmark,hcoverX,hcoverY⟩ := h
  letI : MetricSpace (X ⊕ Y) := D
  let f (x : X) : Y := if x=x0 then y0 else
    if hx : dist x0 x<T then Classical.choose (hcoverX x hx) else y0
  have hf0 : f x0=y0 := by simp only [f,if_pos rfl]
  have hm (x : X) (hx : dist x0 x<T) : dist (Sum.inl x) (Sum.inr (f x))<δ := by
    by_cases he : x=x0
    · subst x
      simpa only [hf0] using hmark
    · dsimp only [f]
      rw [if_neg he,dif_pos hx]
      exact (Classical.choose_spec (hcoverX x hx)).2
  refine ⟨f,hf0,?_,?_⟩
  · intro x x' hx hx'
    have he := coupling_pair_error dX dY D hDX hDY x x' (f x) (f x')
    have hmx := hm x hx
    have hmx' := hm x' hx'
    exact he.trans_lt (by linarith only [hmx,hmx',hsmall])
  · intro y hy
    have hyT : dist y0 y<T := by linarith only [hy,hε]
    obtain ⟨x,hxrough,hcross⟩ := hcoverY y hyT
    have hr := dist_triangle4 (Sum.inl x0) (Sum.inr y0) (Sum.inr y) (Sum.inl x)
    rw [hDX,hDY,dist_comm (Sum.inr y) (Sum.inl x)] at hr
    have hx : dist x0 x<T := by linarith only [hr,hmark,hcross,hy,hsmall]
    refine ⟨x,hx,?_⟩
    have ht := dist_triangle (Sum.inr (f x)) (Sum.inl x) (Sum.inr y)
    rw [hDY,dist_comm (Sum.inr (f x)) (Sum.inl x)] at ht
    have hmx := hm x hx
    exact ht.trans_lt (by linarith only [hmx,hcross,hsmall])

 theorem pointed_approximation_iff_common_ambient {ι X Y : Type*} (l : Filter ι)
    (dX : ι → MetricSpace X) (dY : MetricSpace Y) (x0 : ι → X) (y0 : Y) :
    (∀T : ℝ,0<T → ∀ε : ℝ,0<ε →
      ∀ᶠ i in l,∃f : X → Y,IsPointedMetricApproximation (dX i) dY (x0 i) y0 f T ε) ↔
    (∀T : ℝ,0<T → ∀ε : ℝ,0<ε →
      ∀ᶠ i in l,IsPointedCommonAmbientApproximation (dX i) dY (x0 i) y0 T ε) := by
  constructor
  · intro h T hT ε hε
    have hη : 0<ε/4 := by linarith only [hε]
    filter_upwards [h (T+ε) (by linarith only [hT,hε]) (ε/4) hη] with i hi
    obtain ⟨f,hf⟩ := hi
    exact commonAmbient_of_pointedApproximation (dX i) dY (x0 i) y0 f hT hε hη
      (by linarith only [hε]) hf
  · intro h T hT ε hε
    filter_upwards [h T hT (ε/4) (by linarith only [hε])] with i hi
    exact pointedApproximation_of_commonAmbient (dX i) dY (x0 i) y0 hT hε
      (by linarith only [hε]) (by linarith only [hε]) hi

#print axioms coupling_pair_error
#print axioms pointedApproximation_of_commonAmbient
#print axioms pointed_approximation_iff_common_ambient
end
end RicciVerification.Geometry