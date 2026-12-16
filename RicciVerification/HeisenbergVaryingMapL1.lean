module

public import RicciVerification.HeisenbergLocalL1Translations
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Local L1 composition continuity for varying actual measure-preserving maps.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream box localization, actual measure-preserving maps,
local L1 comparison and discrete-to-continuum planning and is excluded from
independent complete-body reviews of this implementation. The author ran
no Lean, SSH, native checks, logs or Comparator.

The real target function is integrable only on each coordinate box.
For each fixed source box the structural hypotheses supply ONE target
box containing all varying-map images and the limit-map image, before
the filter index. The maps are measurable and measure preserving, and
converge uniformly on the source box in the ordinary coordinate distance.
Continuity of the varying maps is not assumed.

The density input is the pinned Integrable.exists_boundedContinuous_integral_sub_le
of Heather Macbeth. It is applied to the ACTUAL finite restricted box
measure, whose weak regularity follows canonically from its metric
Borel topology and finite mass. The selected bounded continuous function
is a genuine global continuous approximant with small LOCAL L1 error.
No global integrability of the original function is required. The two
approximation errors are bounded by actual MP local comparisons.
Heine--Cantor on the compact target box and uniform map convergence
control the middle continuous-function error. This proves the local
composition conclusion, rather than assuming it.

The final theorem also permits varying locally integrable real functions
f_i converging to g locally in L1. Its remaining error is paid by the
owned actual MP target-box comparison. All ranks, H=0 and arbitrary index
filters are included. These are structural map theorems; an application
must prove the stated MP, common-image-box and uniform-map hypotheses.
No classification, corona or Naor--Young endpoint is assumed or concluded.

Continuous Lp/L1 density retains Heather Macbeth's original Apache2
attribution. Heine--Cantor retains Patrick Massot's and Yury Kudryashov's
attribution. Finite-measure regularity, real Bochner integrals, indicators,
norm inequalities and filter limits retain the pinned Mathlib/Lean
contributors' attribution, including Zhouhang Zhou, Johannes Holzl,
Mario Carneiro, Sebastien Gouezel and Remy Degenne through the explicit
imports. Owned coordinate boxes and MP comparison suppliers retain
their separately recorded original provenance. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction

namespace RicciVerification.HeisenbergVaryingMapL1
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergLocalL1Translations

/-- Genuine density for the actual finite box measure, without global integrability. -/
theorem exists_boundedContinuous_box_approximation {m : ℕ} (K : ℕ)
    (g : CoordinateSpace m→ℝ)
    (hg : IntegrableOn g (coordinateBox m K) (volume : Measure (CoordinateSpace m)))
    {ε : ℝ} (hε : 0<ε) :
    ∃h : CoordinateSpace m→ᵇℝ,
      IntegrableOn h (coordinateBox m K) (volume : Measure (CoordinateSpace m)) ∧
        (∫x in coordinateBox m K,‖g x-h x‖ ∂volume)≤ε := by
  letI : IsFiniteMeasure
      ((volume : Measure (CoordinateSpace m)).restrict (coordinateBox m K)) :=
    ⟨by
      simpa only [Measure.restrict_apply_univ] using coordinateBox_volume_lt_top m K⟩
  have hgi : Integrable g
      ((volume : Measure (CoordinateSpace m)).restrict (coordinateBox m K)) := hg
  obtain ⟨h,herror,hint⟩ := hgi.exists_boundedContinuous_integral_sub_le hε
  exact ⟨h,hint,herror⟩

theorem box_integral_norm_le_uniform {m : ℕ} (H : ℕ)
    (F : CoordinateSpace m→ℝ) (η : ℝ)
    (hbound : ∀x∈coordinateBox m H,‖F x‖≤η) :
    (∫x in coordinateBox m H,‖F x‖ ∂volume)≤
      η*(volume : Measure (CoordinateSpace m)).real (coordinateBox m H) := by
  have hb := norm_setIntegral_le_of_norm_le_const
    (μ:=(volume : Measure (CoordinateSpace m))) (s:=coordinateBox m H)
    (f:=fun x : CoordinateSpace m => ‖F x‖) (C:=η)
    (coordinateBox_volume_lt_top m H)
    (fun x hx => by simpa only [norm_norm] using hbound x hx)
  have hnn : 0≤(∫x in coordinateBox m H,‖F x‖ ∂volume) :=
    integral_nonneg (fun x => norm_nonneg (F x))
  simpa only [Real.norm_of_nonneg hnn] using hb

theorem setIntegral_norm_sub_triangle {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (f g h : X→ℝ)
    (hf : IntegrableOn f S μ) (hg : IntegrableOn g S μ) (hh : IntegrableOn h S μ) :
    (∫x in S,‖f x-h x‖ ∂μ)≤
      (∫x in S,‖f x-g x‖ ∂μ)+(∫x in S,‖g x-h x‖ ∂μ) := by
  have hfi : Integrable f (μ.restrict S) := hf
  have hgi : Integrable g (μ.restrict S) := hg
  have hhi : Integrable h (μ.restrict S) := hh
  calc
    _≤(∫x in S,‖f x-g x‖+‖g x-h x‖ ∂μ) :=
      integral_mono (hfi.sub hhi).norm ((hfi.sub hgi).norm.add (hgi.sub hhi).norm)
        (fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _=_ := integral_add (hfi.sub hgi).norm (hgi.sub hhi).norm

/-- Two true MP pullback errors and one middle error for a chosen approximant. -/
theorem composition_error_le_approximation {m : ℕ}
    (T1 T2 : CoordinateSpace m→CoordinateSpace m)
    (hT1 : MeasurePreserving T1 (volume : Measure (CoordinateSpace m)) volume)
    (hT2 : MeasurePreserving T2 (volume : Measure (CoordinateSpace m)) volume)
    (H K : ℕ)
    (hmap1 : MapsTo T1 (coordinateBox m H) (coordinateBox m K))
    (hmap2 : MapsTo T2 (coordinateBox m H) (coordinateBox m K))
    (g h : CoordinateSpace m→ℝ)
    (hg : IntegrableOn g (coordinateBox m K) (volume : Measure (CoordinateSpace m)))
    (hh : IntegrableOn h (coordinateBox m K) (volume : Measure (CoordinateSpace m))) :
    (∫x in coordinateBox m H,‖g (T1 x)-g (T2 x)‖ ∂volume)≤
      2*(∫y in coordinateBox m K,‖g y-h y‖ ∂volume)+
        (∫x in coordinateBox m H,‖h (T1 x)-h (T2 x)‖ ∂volume) := by
  have hg1 := integrableOn_comp_of_mapsTo hT1 (coordinateBox m H) (coordinateBox m K)
    (measurableSet_coordinateBox m H) (measurableSet_coordinateBox m K) hmap1 g hg
  have hh1 := integrableOn_comp_of_mapsTo hT1 (coordinateBox m H) (coordinateBox m K)
    (measurableSet_coordinateBox m H) (measurableSet_coordinateBox m K) hmap1 h hh
  have hg2 := integrableOn_comp_of_mapsTo hT2 (coordinateBox m H) (coordinateBox m K)
    (measurableSet_coordinateBox m H) (measurableSet_coordinateBox m K) hmap2 g hg
  have hh2 := integrableOn_comp_of_mapsTo hT2 (coordinateBox m H) (coordinateBox m K)
    (measurableSet_coordinateBox m H) (measurableSet_coordinateBox m K) hmap2 h hh
  have htri1 := setIntegral_norm_sub_triangle (volume : Measure (CoordinateSpace m))
    (coordinateBox m H) (fun x => g (T1 x)) (fun x => h (T1 x)) (fun x => g (T2 x))
    hg1 hh1 hg2
  have htri2 := setIntegral_norm_sub_triangle (volume : Measure (CoordinateSpace m))
    (coordinateBox m H) (fun x => h (T1 x)) (fun x => h (T2 x)) (fun x => g (T2 x))
    hh1 hh2 hg2
  have he1 := setIntegral_norm_comp_sub_le hT1 (coordinateBox m H) (coordinateBox m K)
    (measurableSet_coordinateBox m H) (measurableSet_coordinateBox m K) hmap1 g h hg hh
  have he2 := setIntegral_norm_comp_sub_le hT2 (coordinateBox m H) (coordinateBox m K)
    (measurableSet_coordinateBox m H) (measurableSet_coordinateBox m K) hmap2 g h hg hh
  have hrev :
      (∫x in coordinateBox m H,‖h (T2 x)-g (T2 x)‖ ∂volume)=
        (∫x in coordinateBox m H,‖g (T2 x)-h (T2 x)‖ ∂volume) :=
    integral_congr_ae (Filter.Eventually.of_forall (fun x => norm_sub_rev _ _))
  rw [hrev] at htri2
  linarith only [htri1,htri2,he1,he2]

/-- Uniform map convergence on the source and compact target control continuous error. -/
theorem continuous_comp_box_error_tendsto {m : ℕ} {ι : Type*} {l : Filter ι}
    (Ti : ι→CoordinateSpace m→CoordinateSpace m)
    (T : CoordinateSpace m→CoordinateSpace m) (H K : ℕ)
    (hmapi : ∀i,MapsTo (Ti i) (coordinateBox m H) (coordinateBox m K))
    (hmap : MapsTo T (coordinateBox m H) (coordinateBox m K))
    (huniform : ∀δ : ℝ,0<δ→∀ᶠ i in l,∀x∈coordinateBox m H,dist (Ti i x) (T x)<δ)
    (h : CoordinateSpace m→ℝ) (hcont : Continuous h) :
    Tendsto
      (fun i => ∫x in coordinateBox m H,‖h (Ti i x)-h (T x)‖ ∂volume)
      l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Filter.Eventually.of_forall (fun i =>
      hb.trans_le (integral_nonneg (fun x => norm_nonneg (h (Ti i x)-h (T x)))))
  · intro ε hε
    let C : ℝ := (volume : Measure (CoordinateSpace m)).real (coordinateBox m H)
    have hC : 0≤C := ENNReal.toReal_nonneg
    let η : ℝ := ε/(C+1)
    have hη : 0<η := div_pos hε (by linarith only [hC])
    have huc : UniformContinuousOn h (coordinateBox m K) :=
      (isCompact_coordinateBox m K).uniformContinuousOn_of_continuous hcont.continuousOn
    obtain ⟨δ,hδ,hδprop⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
    filter_upwards [huniform δ hδ] with i hi
    have hb :
        (∫x in coordinateBox m H,‖h (Ti i x)-h (T x)‖ ∂volume)≤η*C :=
      box_integral_norm_le_uniform H (fun x => h (Ti i x)-h (T x)) η
        (fun x hx => by
          have hd := hδprop (Ti i x) (hmapi i hx) (T x) (hmap hx) (hi x hx)
          simpa only [dist_eq_norm] using hd.le)
    have hηeq : η*(C+1)=ε := by
      dsimp only [η]
      exact div_mul_cancel₀ ε (by linarith only [hC] : C+1≠0)
    exact hb.trans_lt (by nlinarith only [hηeq,hη])

/-- Actual density plus the preceding error comparison prove composition continuity. -/
theorem tendsto_comp_locally_integrable_fixed_box {m : ℕ} {ι : Type*} {l : Filter ι}
    (Ti : ι→CoordinateSpace m→CoordinateSpace m)
    (T : CoordinateSpace m→CoordinateSpace m)
    (hTi : ∀i,MeasurePreserving (Ti i) (volume : Measure (CoordinateSpace m)) volume)
    (hT : MeasurePreserving T (volume : Measure (CoordinateSpace m)) volume)
    (H K : ℕ)
    (hmapi : ∀i,MapsTo (Ti i) (coordinateBox m H) (coordinateBox m K))
    (hmap : MapsTo T (coordinateBox m H) (coordinateBox m K))
    (huniform : ∀δ : ℝ,0<δ→∀ᶠ i in l,∀x∈coordinateBox m H,dist (Ti i x) (T x)<δ)
    (g : CoordinateSpace m→ℝ)
    (hg : IntegrableOn g (coordinateBox m K) (volume : Measure (CoordinateSpace m))) :
    Tendsto
      (fun i => ∫x in coordinateBox m H,‖g (Ti i x)-g (T x)‖ ∂volume)
      l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Filter.Eventually.of_forall (fun i =>
      hb.trans_le (integral_nonneg (fun x => norm_nonneg (g (Ti i x)-g (T x)))))
  · intro ε hε
    obtain ⟨h,hh,herror⟩ :=
      exists_boundedContinuous_box_approximation K g hg (ε:=ε/8) (by positivity)
    have hmiddle := continuous_comp_box_error_tendsto Ti T H K hmapi hmap huniform
      h h.continuous
    have hsmall := hmiddle.eventually (gt_mem_nhds (show 0<ε/2 by positivity))
    filter_upwards [hsmall] with i hi
    have hb := composition_error_le_approximation (Ti i) T (hTi i) hT H K
      (hmapi i) hmap g h hg hh
    exact hb.trans_lt (by linarith only [herror,hi,hε])

theorem tendsto_comp_locally_integrable_all_boxes {m : ℕ} {ι : Type*} {l : Filter ι}
    (Ti : ι→CoordinateSpace m→CoordinateSpace m)
    (T : CoordinateSpace m→CoordinateSpace m)
    (hTi : ∀i,MeasurePreserving (Ti i) (volume : Measure (CoordinateSpace m)) volume)
    (hT : MeasurePreserving T (volume : Measure (CoordinateSpace m)) volume)
    (hcontain : ∀H : ℕ,∃K : ℕ,
      (∀i,MapsTo (Ti i) (coordinateBox m H) (coordinateBox m K)) ∧
        MapsTo T (coordinateBox m H) (coordinateBox m K))
    (huniform : ∀H : ℕ,∀δ : ℝ,0<δ→∀ᶠ i in l,
      ∀x∈coordinateBox m H,dist (Ti i x) (T x)<δ)
    (g : CoordinateSpace m→ℝ)
    (hg : ∀K : ℕ,IntegrableOn g (coordinateBox m K) (volume : Measure (CoordinateSpace m))) :
    ∀H : ℕ,Tendsto
      (fun i => ∫x in coordinateBox m H,‖g (Ti i x)-g (T x)‖ ∂volume)
      l (𝓝 0) := by
  intro H
  obtain ⟨K,hmapi,hmap⟩ := hcontain H
  exact tendsto_comp_locally_integrable_fixed_box Ti T hTi hT H K hmapi hmap
    (huniform H) g (hg K)

theorem composition_error_varying_function_le {m : ℕ}
    (T1 T2 : CoordinateSpace m→CoordinateSpace m)
    (hT1 : MeasurePreserving T1 (volume : Measure (CoordinateSpace m)) volume)
    (hT2 : MeasurePreserving T2 (volume : Measure (CoordinateSpace m)) volume)
    (H K : ℕ)
    (hmap1 : MapsTo T1 (coordinateBox m H) (coordinateBox m K))
    (hmap2 : MapsTo T2 (coordinateBox m H) (coordinateBox m K))
    (f g : CoordinateSpace m→ℝ)
    (hf : IntegrableOn f (coordinateBox m K) (volume : Measure (CoordinateSpace m)))
    (hg : IntegrableOn g (coordinateBox m K) (volume : Measure (CoordinateSpace m))) :
    (∫x in coordinateBox m H,‖f (T1 x)-g (T2 x)‖ ∂volume)≤
      (∫y in coordinateBox m K,‖f y-g y‖ ∂volume)+
        (∫x in coordinateBox m H,‖g (T1 x)-g (T2 x)‖ ∂volume) := by
  have hf1 := integrableOn_comp_of_mapsTo hT1 (coordinateBox m H) (coordinateBox m K)
    (measurableSet_coordinateBox m H) (measurableSet_coordinateBox m K) hmap1 f hf
  have hg1 := integrableOn_comp_of_mapsTo hT1 (coordinateBox m H) (coordinateBox m K)
    (measurableSet_coordinateBox m H) (measurableSet_coordinateBox m K) hmap1 g hg
  have hg2 := integrableOn_comp_of_mapsTo hT2 (coordinateBox m H) (coordinateBox m K)
    (measurableSet_coordinateBox m H) (measurableSet_coordinateBox m K) hmap2 g hg
  have htri := setIntegral_norm_sub_triangle (volume : Measure (CoordinateSpace m))
    (coordinateBox m H) (fun x => f (T1 x)) (fun x => g (T1 x)) (fun x => g (T2 x))
    hf1 hg1 hg2
  have hfirst := setIntegral_norm_comp_sub_le hT1 (coordinateBox m H) (coordinateBox m K)
    (measurableSet_coordinateBox m H) (measurableSet_coordinateBox m K) hmap1 f g hf hg
  exact htri.trans (add_le_add hfirst le_rfl)

/-- Varying functions and varying measurable MP maps; no global L1 premise. -/
theorem tendsto_varying_function_comp_maps_all_boxes
    {m : ℕ} {ι : Type*} {l : Filter ι}
    (Ti : ι→CoordinateSpace m→CoordinateSpace m)
    (T : CoordinateSpace m→CoordinateSpace m)
    (hTi : ∀i,MeasurePreserving (Ti i) (volume : Measure (CoordinateSpace m)) volume)
    (hT : MeasurePreserving T (volume : Measure (CoordinateSpace m)) volume)
    (hcontain : ∀H : ℕ,∃K : ℕ,
      (∀i,MapsTo (Ti i) (coordinateBox m H) (coordinateBox m K)) ∧
        MapsTo T (coordinateBox m H) (coordinateBox m K))
    (huniform : ∀H : ℕ,∀δ : ℝ,0<δ→∀ᶠ i in l,
      ∀x∈coordinateBox m H,dist (Ti i x) (T x)<δ)
    (f : ι→CoordinateSpace m→ℝ) (g : CoordinateSpace m→ℝ)
    (hf : ∀i,∀K : ℕ,IntegrableOn (f i) (coordinateBox m K)
      (volume : Measure (CoordinateSpace m)))
    (hg : ∀K : ℕ,IntegrableOn g (coordinateBox m K)
      (volume : Measure (CoordinateSpace m)))
    (hfg : ∀K : ℕ,Tendsto
      (fun i => ∫x in coordinateBox m K,‖f i x-g x‖ ∂volume) l (𝓝 0)) :
    ∀H : ℕ,Tendsto
      (fun i => ∫x in coordinateBox m H,‖f i (Ti i x)-g (T x)‖ ∂volume)
      l (𝓝 0) := by
  have hsecond := tendsto_comp_locally_integrable_all_boxes Ti T hTi hT hcontain huniform g hg
  intro H
  obtain ⟨K,hmapi,hmap⟩ := hcontain H
  exact squeeze_zero'
    (Filter.Eventually.of_forall (fun i => integral_nonneg (fun x => norm_nonneg _)))
    (Filter.Eventually.of_forall (fun i =>
      composition_error_varying_function_le (Ti i) T (hTi i) hT H K
        (hmapi i) hmap (f i) g (hf i K) (hg K)))
    (by simpa only [zero_add] using (hfg K).add (hsecond H))

end
end RicciVerification.HeisenbergVaryingMapL1

#print axioms RicciVerification.HeisenbergVaryingMapL1.exists_boundedContinuous_box_approximation
#print axioms RicciVerification.HeisenbergVaryingMapL1.box_integral_norm_le_uniform
#print axioms RicciVerification.HeisenbergVaryingMapL1.setIntegral_norm_sub_triangle
#print axioms RicciVerification.HeisenbergVaryingMapL1.composition_error_le_approximation
#print axioms RicciVerification.HeisenbergVaryingMapL1.continuous_comp_box_error_tendsto
#print axioms RicciVerification.HeisenbergVaryingMapL1.tendsto_comp_locally_integrable_fixed_box
#print axioms RicciVerification.HeisenbergVaryingMapL1.tendsto_comp_locally_integrable_all_boxes
#print axioms RicciVerification.HeisenbergVaryingMapL1.composition_error_varying_function_le
#print axioms RicciVerification.HeisenbergVaryingMapL1.tendsto_varying_function_comp_maps_all_boxes