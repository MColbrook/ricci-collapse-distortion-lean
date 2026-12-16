module

public import RicciVerification.PointedMetricApproximation
public import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Tactic.Linarith

/-! Genuine common-ambient couplings from the explicit radius-loss
pointed metric approximations. The entire original spaces embed
isometrically in a proved ordinary metric on their disjoint union.
The canonical approximate gluing metric reuses Sebastien Gouezel's
Mathlib Metric.Gluing proofs (Apache-2.0), retaining both original
metrics exactly. No common-ambient or Hausdorff conclusion is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Geometry
noncomputable section

 /-- A genuine common-ambient local comparison: both entire original
spaces are isometric in the coupling, marks are epsilon-close, and each
radius-T ball is epsilon-close to the other radius-(T+epsilon) ball. -/
 def IsPointedCommonAmbientApproximation {X Y : Type*} (dX : MetricSpace X) (dY : MetricSpace Y)
    (x0 : X) (y0 : Y) (T ε : ℝ) : Prop :=
    ∃D : MetricSpace (X ⊕ Y),
      (∀x x' : X,@dist (X ⊕ Y) D.toDist (Sum.inl x) (Sum.inl x')=@dist X dX.toDist x x') ∧
      (∀y y' : Y,@dist (X ⊕ Y) D.toDist (Sum.inr y) (Sum.inr y')=@dist Y dY.toDist y y') ∧
      @dist (X ⊕ Y) D.toDist (Sum.inl x0) (Sum.inr y0)<ε ∧
      (∀x : X,@dist X dX.toDist x0 x<T →
        ∃y : Y,@dist Y dY.toDist y0 y<T+ε ∧ @dist (X ⊕ Y) D.toDist (Sum.inl x) (Sum.inr y)<ε) ∧
      (∀y : Y,@dist Y dY.toDist y0 y<T →
        ∃x : X,@dist X dX.toDist x0 x<T+ε ∧ @dist (X ⊕ Y) D.toDist (Sum.inl x) (Sum.inr y)<ε)

 theorem metric_coupling_of_pointed_approximation {X Y : Type*}
    (dX : MetricSpace X) (dY : MetricSpace Y) (x0 : X) (y0 : Y) (f : X → Y)
    {T ε : ℝ} (hT : 0<T) (hε : 0<ε)
    (hf : IsPointedMetricApproximation dX dY x0 y0 f T ε) :
    ∃D : MetricSpace (X ⊕ Y),
      (∀x x' : X,@dist (X ⊕ Y) D.toDist (Sum.inl x) (Sum.inl x')=@dist X dX.toDist x x') ∧
      (∀y y' : Y,@dist (X ⊕ Y) D.toDist (Sum.inr y) (Sum.inr y')=@dist Y dY.toDist y y') ∧
      (∀x : X,@dist X dX.toDist x0 x<T →
        @dist (X ⊕ Y) D.toDist (Sum.inl x) (Sum.inr (f x))=ε) := by
  letI : MetricSpace X := dX
  letI : MetricSpace Y := dY
  let Z := {x : X | dist x0 x<T}
  have hx0 : dist x0 x0<T := by simpa only [dist_self] using hT
  letI : Nonempty Z := ⟨⟨x0,hx0⟩⟩
  let Φ : Z → X := Subtype.val
  let Ψ : Z → Y := fun x => f x.val
  have H (p q : Z) : |dist (Φ p) (Φ q)-dist (Ψ p) (Ψ q)|≤2*ε := by
    have hh := hf.2.1 p.val q.val p.property q.property
    have he : |dist (Φ p) (Φ q)-dist (Ψ p) (Ψ q)|<ε := by
      simpa only [Φ,Ψ,abs_sub_comm] using hh
    exact he.le.trans (by linarith only [hε])
  let D : MetricSpace (X ⊕ Y) := Metric.glueMetricApprox Φ Ψ ε hε H
  refine ⟨D,(by intro x x';rfl),(by intro y y';rfl),?_⟩
  intro x hx
  change Metric.glueDist Φ Ψ ε (Sum.inl (Φ ⟨x,hx⟩)) (Sum.inr (Ψ ⟨x,hx⟩))=ε
  exact Metric.glueDist_glued_points Φ Ψ ε ⟨x,hx⟩

 theorem commonAmbient_of_pointedApproximation {X Y : Type*}
    (dX : MetricSpace X) (dY : MetricSpace Y) (x0 : X) (y0 : Y) (f : X → Y)
    {T ε η : ℝ} (hT : 0<T) (hε : 0<ε) (hη : 0<η) (hsmall : 2*η<ε)
    (hf : IsPointedMetricApproximation dX dY x0 y0 f (T+ε) η) :
    IsPointedCommonAmbientApproximation dX dY x0 y0 T ε := by
  letI : MetricSpace X := dX
  letI : MetricSpace Y := dY
  have hS : 0<T+ε := by linarith only [hT,hε]
  obtain ⟨D,hDX,hDY,hmatch⟩ := metric_coupling_of_pointed_approximation dX dY x0 y0 f hS hη hf
  letI : MetricSpace (X ⊕ Y) := D
  have hx0 : dist x0 x0<T+ε := by simpa only [dist_self] using hS
  refine ⟨D,hDX,hDY,?_,?_,?_⟩
  · have hm := hmatch x0 hx0
    rw [hf.1] at hm
    rw [hm]
    linarith only [hsmall,hη]
  · intro x hx
    have hxS : dist x0 x<T+ε := by linarith only [hx,hε]
    have hp := hf.2.1 x0 x hx0 hxS
    rw [hf.1] at hp
    refine ⟨f x,?_,?_⟩
    · have he := (abs_lt.mp hp).2
      linarith only [he,hx,hsmall,hη]
    · rw [hmatch x hxS]
      linarith only [hsmall,hη]
  · intro y hy
    have hyS : dist y0 y<T+ε-η := by linarith only [hy,hsmall,hη]
    obtain ⟨x,hxS,hnear⟩ := hf.2.2 y hyS
    have hp := hf.2.1 x0 x hx0 hxS
    rw [hf.1] at hp
    have ht := dist_triangle y0 y (f x)
    rw [dist_comm y (f x)] at ht
    refine ⟨x,?_,?_⟩
    · have he := (abs_lt.mp hp).1
      linarith only [he,ht,hnear,hy,hsmall]
    · have hc := dist_triangle (Sum.inl x) (Sum.inr (f x)) (Sum.inr y)
      rw [hmatch x hxS,hDY] at hc
      exact hc.trans_lt (by linarith only [hnear,hsmall])

#print axioms metric_coupling_of_pointed_approximation
#print axioms commonAmbient_of_pointedApproximation
end
end RicciVerification.Geometry