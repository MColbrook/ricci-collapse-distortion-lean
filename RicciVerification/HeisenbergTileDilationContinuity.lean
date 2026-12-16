module

public import RicciVerification.HeisenbergUnitTileMeasure
public import RicciVerification.HeisenbergCoordinateDilation
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Topology.Algebra.Indicator
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! L1 continuity of indicators of actual positively dilated unit tiles.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream source tiles, dilation and common-ambient planning
and is excluded from independent complete-body reviews of this implementation.
The author ran no Lean, SSH, native checks, logs or Comparator.

The actual half-open box is convex, so Convex.addHaar_frontier gives its
null frontier. The actual left-translation homeomorphism and exact volume
image identity transfer this to each actual unit tile. Indicator continuity
off the frontier is the pinned PFR contributors' theorem. Dominated
convergence is applied to intersection with the FIXED reference tile; its
indicator is an integrable dominator. The separately proved exact dilation
volume supplies continuity of masses. The scalar zero-one indicator
identity then yields integral-norm continuity. Thus no uniform support box
or assumed integral change-of-variables theorem is needed.

Reuse preserves the Apache2 attribution of Yury Kudryashov (convex frontier
measure and measure continuity), the PFR contributors (indicator topology),
Zhouhang Zhou, Yury Kudryashov, Sebastien Gouezel, Remy Degenne and the
original Mathlib contributors (Bochner/dominated convergence), and Floris
van Doorn and original contributors (Haar/product/image measures).

The canonical strong Lp composition theorem for measure-preserving maps
is not applied to anisotropic dilation: these maps do not preserve volume.
All ranks, including zero, all signed lattice labels and every s0>0 are
covered. The parameter filter is the full real neighbourhood of s0;
eventual positivity supplies the image/inverse correspondence.
Only ordinary product-coordinate volume is used. No raw-point measure,
true-filled-coarse-cell/ideal-cell equality, compactness, CC metric identity,
classification or Naor--Young endpoint is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal Topology

namespace RicciVerification.HeisenbergTileDilationContinuity
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation HeisenbergUnitTileMeasure

def coordinateLeftHomeomorph {m : ℕ} (a : CoordinateSpace m) :
    CoordinateSpace m ≃ₜ CoordinateSpace m where
  toEquiv := coordinateLeftEquiv a
  continuous_toFun := (contDiff_coordinateLeftTranslation a).continuous
  continuous_invFun := (contDiff_coordinateLeftTranslation (coordinateInv a)).continuous

theorem convex_coordinateUnitBox (m : ℕ) : Convex ℝ (coordinateUnitBox m) := by
  have hv : Convex ℝ (unitVectorBox m) := by
    exact convex_pi (fun _ _ => convex_Ico (0 : ℝ) 1)
  exact (hv.prod hv).prod (convex_Ico (0 : ℝ) 1)

theorem coordinateUnitBox_frontier_volume (m : ℕ) :
    (volume : Measure (CoordinateSpace m)) (frontier (coordinateUnitBox m))=0 := by
  letI : IsAddHaarMeasure (volume : Measure (CoordinateVector m)) :=
    isAddHaarMeasure_volume_pi (Fin m)
  letI : IsAddHaarMeasure (volume : Measure (HorizontalSpace m)) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (CoordinateVector m)) (volume : Measure (CoordinateVector m))
  letI : IsAddHaarMeasure (volume : Measure (CoordinateSpace m)) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (HorizontalSpace m)) (volume : Measure ℝ)
  exact (convex_coordinateUnitBox m).addHaar_frontier
    (volume : Measure (CoordinateSpace m))

theorem coordinateUnitTile_frontier_volume {m : ℕ} (q : Lattice.Point m) :
    (volume : Measure (CoordinateSpace m)) (frontier (coordinateUnitTile q))=0 := by
  let a := pointEquiv m (Lattice.realify q)
  let H := coordinateLeftHomeomorph a
  have he : coordinateUnitTile q=H '' coordinateUnitBox m :=
    coordinateUnitTile_eq_left_image q
  rw [he,←H.image_frontier]
  change (volume : Measure (CoordinateSpace m))
    (coordinateLeftMeasurableEquiv a '' frontier (coordinateUnitBox m))=0
  rw [coordinateLeftMeasurableEquiv_volume_image,coordinateUnitBox_frontier_volume]

def dilatedTile {m : ℕ} (s : ℝ) (q : Lattice.Point m) : Set (CoordinateSpace m) :=
  coordinateDilation s '' coordinateUnitTile q

theorem mem_dilatedTile_iff {m : ℕ} {s : ℝ} (hs : 0<s)
    (q : Lattice.Point m) (x : CoordinateSpace m) :
    x∈dilatedTile s q ↔ coordinateDilation s⁻¹ x∈coordinateUnitTile q := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [coordinateDilation_inv_left hs.ne'] using hy
  · intro hx
    refine ⟨coordinateDilation s⁻¹ x,hx,?_⟩
    simpa only [inv_inv] using coordinateDilation_inv_left (inv_ne_zero hs.ne') x

def inverseTileIndicator {m : ℕ} (s : ℝ) (q : Lattice.Point m)
    (x : CoordinateSpace m) : ℝ :=
  (coordinateUnitTile q).indicator (fun _ : CoordinateSpace m => (1 : ℝ))
    (coordinateDilation s⁻¹ x)

theorem inverseTileIndicator_eq_indicator {m : ℕ} {s : ℝ} (hs : 0<s)
    (q : Lattice.Point m) :
    inverseTileIndicator s q=
      (dilatedTile s q).indicator (fun _ : CoordinateSpace m => (1 : ℝ)) := by
  classical
  funext x
  by_cases hx : x∈dilatedTile s q
  · have hy := (mem_dilatedTile_iff hs q x).mp hx
    simp only [inverseTileIndicator,Set.indicator_of_mem hx,Set.indicator_of_mem hy]
  · have hy : coordinateDilation s⁻¹ x∉coordinateUnitTile q :=
      fun h => hx ((mem_dilatedTile_iff hs q x).mpr h)
    simp only [inverseTileIndicator,Set.indicator_of_notMem hx,Set.indicator_of_notMem hy]

theorem measurable_inverseTileIndicator {m : ℕ} (s : ℝ) (q : Lattice.Point m) :
    Measurable (inverseTileIndicator s q) :=
  (measurable_const.indicator (measurableSet_coordinateUnitTile q)).comp
    (continuous_coordinateDilation s⁻¹).measurable

theorem dilatedTile_volume {m : ℕ} {s : ℝ} (hs : 0<s) (q : Lattice.Point m) :
    (volume : Measure (CoordinateSpace m)) (dilatedTile s q)=
      ENNReal.ofReal (s^(2*m+2)) := by
  rw [dilatedTile,coordinateDilation_volume_image_pos hs,coordinateUnitTile_volume,mul_one,
    ENNReal.ofReal_pow hs.le]

theorem integrable_inverseTileIndicator {m : ℕ} {s : ℝ} (hs : 0<s)
    (q : Lattice.Point m) :
    Integrable (inverseTileIndicator s q) (volume : Measure (CoordinateSpace m)) := by
  rw [inverseTileIndicator_eq_indicator hs]
  have hm : MeasurableSet (dilatedTile s q) :=
    measurableSet_coordinateDilation_image hs.ne' (measurableSet_coordinateUnitTile q)
  have hc :
      IntegrableOn (fun _ : CoordinateSpace m => (1 : ℝ)) (dilatedTile s q)
        (volume : Measure (CoordinateSpace m)) :=
    integrableOn_const (by rw [dilatedTile_volume hs]; exact ENNReal.ofReal_ne_top)
  exact hc.integrable_indicator hm

theorem integral_inverseTileIndicator {m : ℕ} {s : ℝ} (hs : 0<s)
    (q : Lattice.Point m) :
    (∫x : CoordinateSpace m,inverseTileIndicator s q x ∂volume)=s^(2*m+2) := by
  rw [inverseTileIndicator_eq_indicator hs]
  have hm : MeasurableSet (dilatedTile s q) :=
    measurableSet_coordinateDilation_image hs.ne' (measurableSet_coordinateUnitTile q)
  rw [integral_indicator_const (1 : ℝ) hm]
  change ((volume : Measure (CoordinateSpace m)) (dilatedTile s q)).toReal*(1 : ℝ)=_
  rw [dilatedTile_volume hs,ENNReal.toReal_ofReal (pow_nonneg hs.le _),mul_one]

theorem tendsto_inverse_dilation {m : ℕ} {s0 : ℝ} (hs0 : 0<s0)
    (x : CoordinateSpace m) :
    Tendsto (fun s : ℝ => coordinateDilation s⁻¹ x) (𝓝 s0)
      (𝓝 (coordinateDilation s0⁻¹ x)) := by
  have hc : Continuous (fun s : ℝ => coordinateDilation s x) := by
    unfold coordinateDilation
    fun_prop
  exact (hc.tendsto s0⁻¹).comp (continuousAt_id.inv₀ hs0.ne').tendsto

theorem ae_tendsto_inverseTileIndicator {m : ℕ} {s0 : ℝ} (hs0 : 0<s0)
    (q : Lattice.Point m) :
    ∀ᵐ x : CoordinateSpace m ∂volume,
      Tendsto (fun s : ℝ => inverseTileIndicator s q x) (𝓝 s0)
        (𝓝 (inverseTileIndicator s0 q x)) := by
  letI : IsAddHaarMeasure (volume : Measure (CoordinateVector m)) :=
    isAddHaarMeasure_volume_pi (Fin m)
  letI : IsAddHaarMeasure (volume : Measure (HorizontalSpace m)) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (CoordinateVector m)) (volume : Measure (CoordinateVector m))
  letI : IsAddHaarMeasure (volume : Measure (CoordinateSpace m)) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (HorizontalSpace m)) (volume : Measure ℝ)
  have hdet : LinearMap.det (coordinateDilationLinear m s0⁻¹)≠0 := by
    rw [coordinateDilationLinear_det]
    exact pow_ne_zero _ (inv_ne_zero hs0.ne')
  have hbad :
      (volume : Measure (CoordinateSpace m))
        ((coordinateDilationLinear m s0⁻¹) ⁻¹' frontier (coordinateUnitTile q))=0 := by
    rw [addHaar_preimage_linearMap (volume : Measure (CoordinateSpace m)) hdet,
      coordinateUnitTile_frontier_volume,mul_zero]
  have hgood := (measure_eq_zero_iff_ae_notMem).mp hbad
  exact hgood.mono (fun x hx => by
    change coordinateDilation s0⁻¹ x∉frontier (coordinateUnitTile q) at hx
    have hconst :
        ContinuousOn (fun _ : CoordinateSpace m => (1 : ℝ))
          (interior (coordinateUnitTile q)) := continuousOn_const
    exact (hconst.continuousAt_indicator hx).tendsto.comp
      (tendsto_inverse_dilation hs0 x))

theorem inverseTileIndicator_mul_self {m : ℕ} (s : ℝ) (q : Lattice.Point m)
    (x : CoordinateSpace m) :
    inverseTileIndicator s q x*inverseTileIndicator s q x=inverseTileIndicator s q x := by
  classical
  by_cases hx : coordinateDilation s⁻¹ x∈coordinateUnitTile q <;>
    simp [inverseTileIndicator,hx]

theorem indicator_product_norm_le {m : ℕ} (s t : ℝ) (q : Lattice.Point m)
    (x : CoordinateSpace m) :
    ‖inverseTileIndicator s q x*inverseTileIndicator t q x‖ ≤ inverseTileIndicator t q x := by
  classical
  by_cases hs : coordinateDilation s⁻¹ x∈coordinateUnitTile q <;>
    by_cases ht : coordinateDilation t⁻¹ x∈coordinateUnitTile q <;>
      simp [inverseTileIndicator,hs,ht]

theorem integrable_indicator_product {m : ℕ} (s : ℝ) {t : ℝ} (ht : 0<t)
    (q : Lattice.Point m) :
    Integrable (fun x => inverseTileIndicator s q x*inverseTileIndicator t q x)
      (volume : Measure (CoordinateSpace m)) :=
  (integrable_inverseTileIndicator ht q).mono'
    ((measurable_inverseTileIndicator s q).mul
      (measurable_inverseTileIndicator t q)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => indicator_product_norm_le s t q x))

/-- The fixed reference-tile indicator is an integrable dominator. -/
theorem tendsto_integral_indicator_product {m : ℕ} {s0 : ℝ} (hs0 : 0<s0)
    (q : Lattice.Point m) :
    Tendsto
      (fun s : ℝ => ∫x : CoordinateSpace m,
        inverseTileIndicator s q x*inverseTileIndicator s0 q x ∂volume)
      (𝓝 s0)
      (𝓝 (∫x : CoordinateSpace m,inverseTileIndicator s0 q x ∂volume)) := by
  have hlim :
      ∀ᵐ x : CoordinateSpace m ∂volume,
        Tendsto (fun s : ℝ => inverseTileIndicator s q x*inverseTileIndicator s0 q x)
          (𝓝 s0) (𝓝 (inverseTileIndicator s0 q x)) :=
    (ae_tendsto_inverseTileIndicator hs0 q).mono (fun x hx => by
      have hc :
          Tendsto (fun _ : ℝ => inverseTileIndicator s0 q x) (𝓝 s0)
            (𝓝 (inverseTileIndicator s0 q x)) := tendsto_const_nhds
      simpa only [inverseTileIndicator_mul_self] using hx.mul hc)
  exact tendsto_integral_filter_of_dominated_convergence
    (fun x : CoordinateSpace m => inverseTileIndicator s0 q x)
    (Filter.Eventually.of_forall (fun s =>
      ((measurable_inverseTileIndicator s q).mul
        (measurable_inverseTileIndicator s0 q)).aestronglyMeasurable))
    (Filter.Eventually.of_forall (fun s =>
      Filter.Eventually.of_forall (fun x => indicator_product_norm_le s s0 q x)))
    (integrable_inverseTileIndicator hs0 q) hlim

theorem indicator_norm_sub_identity {m : ℕ} (s t : ℝ) (q : Lattice.Point m)
    (x : CoordinateSpace m) :
    ‖inverseTileIndicator s q x-inverseTileIndicator t q x‖=
      inverseTileIndicator s q x+inverseTileIndicator t q x-
        2*(inverseTileIndicator s q x*inverseTileIndicator t q x) := by
  classical
  by_cases hs : coordinateDilation s⁻¹ x∈coordinateUnitTile q <;>
    by_cases ht : coordinateDilation t⁻¹ x∈coordinateUnitTile q <;>
      norm_num [inverseTileIndicator,hs,ht]

theorem integral_indicator_norm_sub_identity {m : ℕ} {s t : ℝ}
    (hs : 0<s) (ht : 0<t) (q : Lattice.Point m) :
    (∫x : CoordinateSpace m,
        ‖inverseTileIndicator s q x-inverseTileIndicator t q x‖ ∂volume)=
      (∫x : CoordinateSpace m,inverseTileIndicator s q x ∂volume)+
        (∫x : CoordinateSpace m,inverseTileIndicator t q x ∂volume)-
          2*(∫x : CoordinateSpace m,
            inverseTileIndicator s q x*inverseTileIndicator t q x ∂volume) := by
  have hsi := integrable_inverseTileIndicator hs q
  have hti := integrable_inverseTileIndicator ht q
  have hpi := integrable_indicator_product s ht q
  calc
    _=(∫x : CoordinateSpace m,
        inverseTileIndicator s q x+inverseTileIndicator t q x-
          2*(inverseTileIndicator s q x*inverseTileIndicator t q x) ∂volume) :=
      integral_congr_ae (Filter.Eventually.of_forall
        (fun x => indicator_norm_sub_identity s t q x))
    _=_ := by
      rw [integral_sub
        (f:=fun x : CoordinateSpace m => inverseTileIndicator s q x+inverseTileIndicator t q x)
        (g:=fun x : CoordinateSpace m =>
          2*(inverseTileIndicator s q x*inverseTileIndicator t q x))
        (hsi.add hti) (hpi.const_mul (2 : ℝ)),
        integral_add hsi hti,integral_const_mul]

theorem tendsto_integral_inverseTileIndicator {m : ℕ} {s0 : ℝ} (hs0 : 0<s0)
    (q : Lattice.Point m) :
    Tendsto (fun s : ℝ => ∫x : CoordinateSpace m,inverseTileIndicator s q x ∂volume)
      (𝓝 s0) (𝓝 (∫x : CoordinateSpace m,inverseTileIndicator s0 q x ∂volume)) := by
  have hpos : ∀ᶠ s : ℝ in 𝓝 s0,0<s := isOpen_Ioi.mem_nhds hs0
  have heq :
      (fun s : ℝ => ∫x : CoordinateSpace m,inverseTileIndicator s q x ∂volume)
        =ᶠ[𝓝 s0] (fun s : ℝ => s^(2*m+2)) :=
    hpos.mono (fun s hs => integral_inverseTileIndicator hs q)
  rw [integral_inverseTileIndicator hs0]
  exact (tendsto_congr' heq).2 ((continuous_id.pow (2*m+2)).tendsto s0)

theorem tendsto_integral_norm_sub_inverseTileIndicator {m : ℕ} {s0 : ℝ}
    (hs0 : 0<s0) (q : Lattice.Point m) :
    Tendsto
      (fun s : ℝ => ∫x : CoordinateSpace m,
        ‖inverseTileIndicator s q x-inverseTileIndicator s0 q x‖ ∂volume)
      (𝓝 s0) (𝓝 0) := by
  let M := ∫x : CoordinateSpace m,inverseTileIndicator s0 q x ∂volume
  have hm := tendsto_integral_inverseTileIndicator hs0 q
  have hp := tendsto_integral_indicator_product hs0 q
  have hM : Tendsto (fun _ : ℝ => M) (𝓝 s0) (𝓝 M) := tendsto_const_nhds
  have h2 : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝 s0) (𝓝 (2 : ℝ)) := tendsto_const_nhds
  have hc :
      Tendsto
        (fun s : ℝ =>
          (∫x : CoordinateSpace m,inverseTileIndicator s q x ∂volume)+M-
            2*(∫x : CoordinateSpace m,
              inverseTileIndicator s q x*inverseTileIndicator s0 q x ∂volume))
        (𝓝 s0) (𝓝 (M+M-2*M)) :=
    (hm.add hM).sub (h2.mul hp)
  rw [show M+M-2*M=(0 : ℝ) by ring] at hc
  have hpos : ∀ᶠ s : ℝ in 𝓝 s0,0<s := isOpen_Ioi.mem_nhds hs0
  have heq :
      (fun s : ℝ => ∫x : CoordinateSpace m,
        ‖inverseTileIndicator s q x-inverseTileIndicator s0 q x‖ ∂volume)
      =ᶠ[𝓝 s0]
      (fun s : ℝ =>
        (∫x : CoordinateSpace m,inverseTileIndicator s q x ∂volume)+M-
          2*(∫x : CoordinateSpace m,
            inverseTileIndicator s q x*inverseTileIndicator s0 q x ∂volume)) :=
    hpos.mono (fun s hs => integral_indicator_norm_sub_identity hs hs0 q)
  exact (tendsto_congr' heq).2 hc

/-- Actual L1 indicator convergence for the actual positively dilated tiles. -/
theorem tendsto_integral_abs_sub_dilatedTile_indicator {m : ℕ} {s0 : ℝ}
    (hs0 : 0<s0) (q : Lattice.Point m) :
    Tendsto
      (fun s : ℝ => ∫x : CoordinateSpace m,
        |(dilatedTile s q).indicator (fun _ : CoordinateSpace m => (1 : ℝ)) x-
          (dilatedTile s0 q).indicator (fun _ : CoordinateSpace m => (1 : ℝ)) x| ∂volume)
      (𝓝 s0) (𝓝 0) := by
  have hpos : ∀ᶠ s : ℝ in 𝓝 s0,0<s := isOpen_Ioi.mem_nhds hs0
  have heq :
      (fun s : ℝ => ∫x : CoordinateSpace m,
        |(dilatedTile s q).indicator (fun _ : CoordinateSpace m => (1 : ℝ)) x-
          (dilatedTile s0 q).indicator (fun _ : CoordinateSpace m => (1 : ℝ)) x| ∂volume)
      =ᶠ[𝓝 s0]
      (fun s : ℝ => ∫x : CoordinateSpace m,
        ‖inverseTileIndicator s q x-inverseTileIndicator s0 q x‖ ∂volume) := by
    filter_upwards [hpos] with s hs
    rw [inverseTileIndicator_eq_indicator hs,inverseTileIndicator_eq_indicator hs0]
    simp only [Real.norm_eq_abs]
  exact (tendsto_congr' heq).2
    (tendsto_integral_norm_sub_inverseTileIndicator hs0 q)

end
end RicciVerification.HeisenbergTileDilationContinuity

#print axioms RicciVerification.HeisenbergTileDilationContinuity.coordinateLeftHomeomorph
#print axioms RicciVerification.HeisenbergTileDilationContinuity.convex_coordinateUnitBox
#print axioms RicciVerification.HeisenbergTileDilationContinuity.coordinateUnitBox_frontier_volume
#print axioms RicciVerification.HeisenbergTileDilationContinuity.coordinateUnitTile_frontier_volume
#print axioms RicciVerification.HeisenbergTileDilationContinuity.dilatedTile
#print axioms RicciVerification.HeisenbergTileDilationContinuity.mem_dilatedTile_iff
#print axioms RicciVerification.HeisenbergTileDilationContinuity.inverseTileIndicator
#print axioms RicciVerification.HeisenbergTileDilationContinuity.inverseTileIndicator_eq_indicator
#print axioms RicciVerification.HeisenbergTileDilationContinuity.measurable_inverseTileIndicator
#print axioms RicciVerification.HeisenbergTileDilationContinuity.dilatedTile_volume
#print axioms RicciVerification.HeisenbergTileDilationContinuity.integrable_inverseTileIndicator
#print axioms RicciVerification.HeisenbergTileDilationContinuity.integral_inverseTileIndicator
#print axioms RicciVerification.HeisenbergTileDilationContinuity.tendsto_inverse_dilation
#print axioms RicciVerification.HeisenbergTileDilationContinuity.ae_tendsto_inverseTileIndicator
#print axioms RicciVerification.HeisenbergTileDilationContinuity.inverseTileIndicator_mul_self
#print axioms RicciVerification.HeisenbergTileDilationContinuity.indicator_product_norm_le
#print axioms RicciVerification.HeisenbergTileDilationContinuity.integrable_indicator_product
#print axioms RicciVerification.HeisenbergTileDilationContinuity.tendsto_integral_indicator_product
#print axioms RicciVerification.HeisenbergTileDilationContinuity.indicator_norm_sub_identity
#print axioms RicciVerification.HeisenbergTileDilationContinuity.integral_indicator_norm_sub_identity
#print axioms RicciVerification.HeisenbergTileDilationContinuity.tendsto_integral_inverseTileIndicator
#print axioms RicciVerification.HeisenbergTileDilationContinuity.tendsto_integral_norm_sub_inverseTileIndicator
#print axioms RicciVerification.HeisenbergTileDilationContinuity.tendsto_integral_abs_sub_dilatedTile_indicator