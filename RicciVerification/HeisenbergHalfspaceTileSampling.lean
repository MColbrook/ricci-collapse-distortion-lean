module

public import RicciVerification.HeisenbergTileRightActionLimits
public import RicciVerification.HeisenbergTileIndexLocalization
public import RicciVerification.HeisenbergCoordinateBoxApproximation
public import RicciVerification.HeisenbergSymmetricMeasure
public import RicciVerification.EssentialBoundaryHyperplaneClassification
public import RicciVerification.L1PlanarVerticalBands
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual normalized tile-index sampling of one fixed symmetric halfspace.

This module implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI authored these
bodies and is excluded from independent review. Earlier exact unit-tile,
coordinate measure/dilation, signed floor/shear, global filled-cut and sampling
implementations retain their recorded author/primary-fix provenance. Root's
generic Haar hyperplane-null theorem and Reuse's actual planar-band suppliers
are consumed with their recorded attribution. No Lean/native check, SSH, log,
kernel replay or Comparator was run by this draft author.

The point sample is ACTUALLY normalizedLatticePoint r (scaledTileIndex r x).
Its horizontal error is at most 1/r; its central error on box H is at most
2H/r+3/r^2, derived from the actual nonsymmetric floor correction. Thus every
fixed raw coordinate point is sampled convergently for divergent positive
NATURAL radii. All signed coordinates and H=0 are retained.

For ONE FIXED nonzero real continuous functional f and level c, continuity of
f after the actual symmetric chart gives indicator convergence away from its
proved Haar-null level. Local dominated convergence uses bound 1. Local
measurability/integrability is paid by exact equality with actual FINITE clipped
cut lifts on each box, rather than an assumed global integrability of an
infinite halfcut or an invented Riemann sum/Jacobian formula.

On box 1 the actual index belongs to integerBox(2r) for r>=2. Consequently the
single requested finite cut
  integerBox(2r).filter (c < f(toSymmetric(normalizedLatticePoint r p)))
has the same local lift as the sample and converges on that inner box.
The canonical finite planar-cut representation is identified below when used.
No equality of true filled coarse cells and ideal cells is assumed.

This fixed-halfspace sampling supplier supplies neither a uniform strip
constant nor selection/preservation of bad profiles, source regularity,
halfspace classification, corona or NY. Later use must retain the original
14R source horizon at its actual smaller local scales.
Canonical floor, product/Pi topology, real limits, Haar affine-subspace nullity,
AE transport and dominated convergence retain their pinned Mathlib Apache2
notices and original contributors. No raw Heisenberg-point topology/measure
instance or CC identification is installed.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators Pointwise
namespace RicciVerification.HeisenbergHalfspaceTileSampling
noncomputable section
open Lattice L1Perimeter HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergTileLift HeisenbergTileRightAction HeisenbergTileRightActionLimits
open HeisenbergCoordinateBoxes HeisenbergCoordinateBoxContainment
open HeisenbergTileIndexLocalization HeisenbergCoordinateBoxApproximation
open HeisenbergSymmetricCoordinates HeisenbergSymmetricMeasure
attribute [local instance] Classical.propDecidable

def sampledPoint (r : ℝ) (x : CoordinateSpace 2) : CoordinateSpace 2 :=
  normalizedLatticePoint r (scaledTileIndex r x)

theorem sampledPoint_x (r : ℝ) (x : CoordinateSpace 2) (j : Fin 2) :
    (sampledPoint r x).1.1 j=r⁻¹*(Int.floor (r*x.1.1 j) : ℝ) := rfl

theorem sampledPoint_y (r : ℝ) (x : CoordinateSpace 2) (j : Fin 2) :
    (sampledPoint r x).1.2 j=r⁻¹*(Int.floor (r*x.1.2 j) : ℝ) := rfl

theorem sampledPoint_z (r : ℝ) (x : CoordinateSpace 2) :
    (sampledPoint r x).2=(r⁻¹)^2*(Int.floor (scaledTileDividend r x) : ℝ) := rfl

theorem abs_floor_sub_le_one (a : ℝ) : |(Int.floor a : ℝ)-a|≤1 := by
  have h := HeisenbergUnitTiles.sub_floor_unit_bounds a
  rw [abs_sub_comm,abs_of_nonneg h.1]
  exact h.2.le

theorem normalized_floor_error_le {r : ℝ} (hr : 0<r) (a : ℝ) :
    |r⁻¹*(Int.floor (r*a) : ℝ)-a|≤r⁻¹ := by
  have he : r⁻¹*(Int.floor (r*a) : ℝ)-a=
      r⁻¹*((Int.floor (r*a) : ℝ)-r*a) := by
    field_simp [hr.ne'] <;> ring
  rw [he,abs_mul,abs_of_pos (inv_pos.mpr hr)]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (abs_floor_sub_le_one (r*a)) (inv_nonneg.mpr hr.le)

theorem sampledPoint_central_error_le {r : ℕ} (hr : 1≤r)
    (H : ℕ) (x : CoordinateSpace 2) (hx : x∈coordinateBox 2 H) :
    |(sampledPoint (r : ℝ) x).2-x.2|≤
      2*(H : ℝ)*(r : ℝ)⁻¹+3*((r : ℝ)⁻¹)^2 := by
  have hrp : 0<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  have hbox := (mem_coordinateBox x).mp hx
  have htri :
      |(Int.floor (scaledTileDividend (r : ℝ) x) : ℝ)-(r : ℝ)^2*x.2|≤
        1+2*((r : ℝ)*(H : ℝ)+1) := by
    have he : (Int.floor (scaledTileDividend (r : ℝ) x) : ℝ)-(r : ℝ)^2*x.2=
        ((Int.floor (scaledTileDividend (r : ℝ) x) : ℝ)-scaledTileDividend (r : ℝ) x)-
          scaledTileShear (r : ℝ) x := by unfold scaledTileDividend;ring
    rw [he]
    have ha := abs_sub_le
      ((Int.floor (scaledTileDividend (r : ℝ) x) : ℝ)-scaledTileDividend (r : ℝ) x)
      (0 : ℝ) (scaledTileShear (r : ℝ) x)
    simp only [sub_zero,zero_sub,abs_neg] at ha
    exact ha.trans
      (add_le_add (abs_floor_sub_le_one _) (scaledTileShear_abs_le r H x hbox.1))
  have he : (sampledPoint (r : ℝ) x).2-x.2=
      ((r : ℝ)⁻¹)^2*
        ((Int.floor (scaledTileDividend (r : ℝ) x) : ℝ)-(r : ℝ)^2*x.2) := by
    rw [sampledPoint_z]
    field_simp [hrp.ne'] <;> ring
  calc
    _=((r : ℝ)⁻¹)^2*
        |(Int.floor (scaledTileDividend (r : ℝ) x) : ℝ)-(r : ℝ)^2*x.2| := by
      rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
    _≤((r : ℝ)⁻¹)^2*(1+2*((r : ℝ)*(H : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left htri (sq_nonneg _)
    _=2*(H : ℝ)*(r : ℝ)⁻¹+3*((r : ℝ)⁻¹)^2 := by
      field_simp [hrp.ne'] <;> ring

theorem normalized_floor_tendsto (r : ℕ→ℕ)
    (hr : ∀n,1≤r n) (hrTop : Tendsto r atTop atTop) (a : ℝ) :
    Tendsto (fun n => (r n : ℝ)⁻¹*(Int.floor ((r n : ℝ)*a) : ℝ))
      atTop (𝓝 a) := by
  have hi : Tendsto (fun n => (r n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def,one_div] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hrTop
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h :=
    squeeze_zero (fun n => abs_nonneg
      ((r n : ℝ)⁻¹*(Int.floor ((r n : ℝ)*a) : ℝ)-a))
      (fun n => normalized_floor_error_le
        (by exact_mod_cast (show 0<r n by have h:=hr n;omega)) a) hi
  simpa only [Real.dist_eq] using h

theorem sampledPoint_tendsto (r : ℕ→ℕ)
    (hr : ∀n,1≤r n) (hrTop : Tendsto r atTop atTop) (x : CoordinateSpace 2) :
    Tendsto (fun n => sampledPoint (r n : ℝ) x) atTop (𝓝 x) := by
  obtain ⟨H,_hH,hx⟩ := exists_coordinateBox_mem x
  have hxx : Tendsto (fun n => (sampledPoint (r n : ℝ) x).1.1)
      atTop (𝓝 x.1.1) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [sampledPoint_x] using normalized_floor_tendsto r hr hrTop (x.1.1 j)
  have hxy : Tendsto (fun n => (sampledPoint (r n : ℝ) x).1.2)
      atTop (𝓝 x.1.2) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [sampledPoint_y] using normalized_floor_tendsto r hr hrTop (x.1.2 j)
  have hi : Tendsto (fun n => (r n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def,one_div] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hrTop
  have hbound :
      Tendsto (fun n => 2*(H : ℝ)*(r n : ℝ)⁻¹+3*((r n : ℝ)⁻¹)^2)
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero,zero_pow (by decide : (2 : ℕ)≠0),zero_add] using
      (hi.const_mul (2*(H : ℝ))).add ((hi.pow 2).const_mul 3)
  have hz : Tendsto (fun n => (sampledPoint (r n : ℝ) x).2) atTop (𝓝 x.2) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := squeeze_zero
      (fun n => abs_nonneg ((sampledPoint (r n : ℝ) x).2-x.2))
      (fun n => sampledPoint_central_error_le (hr n) H x hx) hbound
    simpa only [Real.dist_eq] using h
  exact (hxx.prodMk_nhds hxy).prodMk_nhds hz


def symmetricHalfspace (f : CoordinateSpace 2→L[ℝ]ℝ) (c : ℝ) :
    Set (CoordinateSpace 2) := {x | c<f (toSymmetric x)}

def sampledHalfspace (r : ℝ) (f : CoordinateSpace 2→L[ℝ]ℝ) (c : ℝ)
    (x : CoordinateSpace 2) : ℝ :=
  if c<f (toSymmetric (sampledPoint r x)) then 1 else 0

def finiteHalfcut (r : ℝ) (R : ℕ) (f : CoordinateSpace 2→L[ℝ]ℝ) (c : ℝ) :
    Finset (Point 2) :=
  (integerBox 2 R).filter
    (fun p => c<f (toSymmetric (normalizedLatticePoint r p)))

theorem measurableSet_symmetricHalfspace (f : CoordinateSpace 2→L[ℝ]ℝ) (c : ℝ) :
    MeasurableSet (symmetricHalfspace f c) :=
  (isOpen_lt continuous_const
    (f.continuous.comp (contDiff_toSymmetric 2).continuous)).measurableSet

theorem finiteHalfcut_lift_eq_sampled (r : ℝ) (R : ℕ)
    (f : CoordinateSpace 2→L[ℝ]ℝ) (c : ℝ) (x : CoordinateSpace 2)
    (hx : scaledTileIndex r x∈integerBox 2 R) :
    scaledCutFunction r (finiteHalfcut r R f c) x=sampledHalfspace r f c x := by
  rw [scaledCutFunction_apply]
  change (if scaledTileIndex r x∈finiteHalfcut r R f c then (1 : ℝ) else 0)=
    (if c<f (toSymmetric (normalizedLatticePoint r (scaledTileIndex r x))) then 1 else 0)
  simp only [finiteHalfcut,Finset.mem_filter,hx,true_and]

/-- Local integrability comes from an ACTUAL finite cut, not from global
integrability of an infinite halfspace or a countable-sum interchange. -/
theorem sampledHalfspace_integrableOn_box {r : ℕ} (hr : 1≤r)
    (H : ℕ) (f : CoordinateSpace 2→L[ℝ]ℝ) (c : ℝ) :
    IntegrableOn (sampledHalfspace (r : ℝ) f c) (coordinateBox 2 H)
      (volume : Measure (CoordinateSpace 2)) := by
  have hrR : 0<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  have hi : IntegrableOn
      (scaledCutFunction (r : ℝ) (finiteHalfcut (r : ℝ) ((H+4)*r) f c))
      (coordinateBox 2 H) (volume : Measure (CoordinateSpace 2)) :=
    (integrable_scaledCutFunction hrR (finiteHalfcut (r : ℝ) ((H+4)*r) f c)).integrableOn
  apply hi.congr
  filter_upwards [ae_restrict_mem (measurableSet_coordinateBox 2 H)] with x hx
  have hb := (mem_coordinateBox x).mp hx
  have hidx : scaledTileIndex (r : ℝ) x∈integerBox 2 ((H+4)*r) := by
    change coordinateTileIndex (coordinateDilation (r : ℝ) x)∈integerBox 2 ((H+4)*r)
    exact coordinateTileIndex_mem_integerBox hr H x hb.1 hb.2.1 hb.2.2
  exact finiteHalfcut_lift_eq_sampled (r : ℝ) ((H+4)*r) f c x hidx

theorem threshold_indicator_tendsto (a : ℕ→ℝ) (b c : ℝ)
    (ha : Tendsto a atTop (𝓝 b)) (hne : b≠c) :
    Tendsto (fun n => if c<a n then (1 : ℝ) else 0)
      atTop (𝓝 (if c<b then (1 : ℝ) else 0)) := by
  by_cases hcb : c<b
  · have hev : ∀ᶠ n : ℕ in atTop,c<a n := ha.eventually (Ioi_mem_nhds hcb)
    have heq : (fun n => if c<a n then (1 : ℝ) else 0)=ᶠ[atTop]
        (fun _ : ℕ => (1 : ℝ)) := hev.mono (fun n hn => if_pos hn)
    rw [if_pos hcb]
    exact (tendsto_congr' heq).2 tendsto_const_nhds
  · have hbc : b<c := lt_of_le_of_ne (le_of_not_gt hcb) hne
    have hev : ∀ᶠ n : ℕ in atTop,a n<c := ha.eventually (Iio_mem_nhds hbc)
    have heq : (fun n => if c<a n then (1 : ℝ) else 0)=ᶠ[atTop]
        (fun _ : ℕ => (0 : ℝ)) :=
      hev.mono (fun n hn => if_neg (not_lt_of_ge hn.le))
    rw [if_neg hcb]
    exact (tendsto_congr' heq).2 tendsto_const_nhds

theorem sampledHalfspace_tendsto_off_level (r : ℕ→ℕ)
    (hr : ∀n,1≤r n) (hrTop : Tendsto r atTop atTop)
    (f : CoordinateSpace 2→L[ℝ]ℝ) (c : ℝ) (x : CoordinateSpace 2)
    (hx : f (toSymmetric x)≠c) :
    Tendsto (fun n => sampledHalfspace (r n : ℝ) f c x) atTop
      (𝓝 ((symmetricHalfspace f c).indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x)) := by
  have hv : Tendsto
      (fun n => f (toSymmetric (sampledPoint (r n : ℝ) x)))
      atTop (𝓝 (f (toSymmetric x))) :=
    ((f.continuous.comp (contDiff_toSymmetric 2).continuous).tendsto x).comp
      (sampledPoint_tendsto r hr hrTop x)
  simpa only [sampledHalfspace,Set.indicator_apply,symmetricHalfspace,Set.mem_setOf_eq] using
    threshold_indicator_tendsto _ _ c hv hx

theorem symmetricLevel_null (f : CoordinateSpace 2→L[ℝ]ℝ) (hf : f≠0) (c : ℝ) :
    (volume : Measure (CoordinateSpace 2)) {x | f (toSymmetric x)=c}=0 := by
  letI : IsAddHaarMeasure (volume : Measure (CoordinateVector 2)) :=
    isAddHaarMeasure_volume_pi (Fin 2)
  letI : IsAddHaarMeasure (volume : Measure (HorizontalSpace 2)) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (CoordinateVector 2)) (volume : Measure (CoordinateVector 2))
  letI : IsAddHaarMeasure (volume : Measure (CoordinateSpace 2)) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (HorizontalSpace 2)) (volume : Measure ℝ)
  have hn := EssentialBoundaryHyperplaneClassification.functionalLevel_null
    (volume : Measure (CoordinateSpace 2)) f hf c
  change (volume : Measure (CoordinateSpace 2))
    (toSymmetric ⁻¹' {y : CoordinateSpace 2 | f y=c})=0
  exact (toSymmetric_measurePreserving 2).preimage_null hn

theorem ae_sampledHalfspace_tendsto (r : ℕ→ℕ)
    (hr : ∀n,1≤r n) (hrTop : Tendsto r atTop atTop)
    (f : CoordinateSpace 2→L[ℝ]ℝ) (hf : f≠0) (c : ℝ) :
    ∀ᵐ x : CoordinateSpace 2 ∂volume,
      Tendsto (fun n => sampledHalfspace (r n : ℝ) f c x) atTop
        (𝓝 ((symmetricHalfspace f c).indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x)) := by
  have ha : ∀ᵐ x : CoordinateSpace 2 ∂volume,
      x∉{y : CoordinateSpace 2 | f (toSymmetric y)=c} :=
    measure_eq_zero_iff_ae_notMem.mp (symmetricLevel_null f hf c)
  filter_upwards [ha] with x hx
  exact sampledHalfspace_tendsto_off_level r hr hrTop f c x hx

theorem sampledHalfspace_difference_norm_le_one (r : ℝ)
    (f : CoordinateSpace 2→L[ℝ]ℝ) (c : ℝ) (x : CoordinateSpace 2) :
    ‖sampledHalfspace r f c x-
      (symmetricHalfspace f c).indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖≤1 := by
  unfold sampledHalfspace
  simp only [Set.indicator_apply,symmetricHalfspace,Set.mem_setOf_eq]
  split_ifs <;> norm_num

theorem sampledHalfspace_L1_tendsto (r : ℕ→ℕ)
    (hr : ∀n,1≤r n) (hrTop : Tendsto r atTop atTop)
    (f : CoordinateSpace 2→L[ℝ]ℝ) (hf : f≠0) (c : ℝ) (H : ℕ) :
    Tendsto
      (fun n => ∫x in coordinateBox 2 H,
        ‖sampledHalfspace (r n : ℝ) f c x-
          (symmetricHalfspace f c).indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
      atTop (𝓝 0) := by
  have htrue : IntegrableOn
      ((symmetricHalfspace f c).indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)))
      (coordinateBox 2 H) (volume : Measure (CoordinateSpace 2)) :=
    (integrableOn_const (C:=(1 : ℝ)) (coordinateBox_volume_ne_top 2 H)).indicator
      (measurableSet_symmetricHalfspace f c)
  have hp : ∀ᵐ x : CoordinateSpace 2 ∂volume.restrict (coordinateBox 2 H),
      Tendsto
        (fun n => ‖sampledHalfspace (r n : ℝ) f c x-
          (symmetricHalfspace f c).indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖)
        atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae (ae_sampledHalfspace_tendsto r hr hrTop f hf c)] with x hx
    have hconst : Tendsto
        (fun _ : ℕ => (symmetricHalfspace f c).indicator
          (fun _ : CoordinateSpace 2 => (1 : ℝ)) x) atTop
        (𝓝 ((symmetricHalfspace f c).indicator
          (fun _ : CoordinateSpace 2 => (1 : ℝ)) x)) := tendsto_const_nhds
    simpa only [sub_self,norm_zero] using (hx.sub hconst).norm
  have hlim : Tendsto
      (fun n => ∫x in coordinateBox 2 H,
        ‖sampledHalfspace (r n : ℝ) f c x-
          (symmetricHalfspace f c).indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
      atTop (𝓝 (∫_x in coordinateBox 2 H,(0 : ℝ) ∂volume)) := by
    apply tendsto_integral_of_dominated_convergence
      (μ:=(volume : Measure (CoordinateSpace 2)).restrict (coordinateBox 2 H))
      (fun _x : CoordinateSpace 2 => (1 : ℝ))
    · intro n
      exact ((sampledHalfspace_integrableOn_box (hr n) H f c).sub htrue).norm.aestronglyMeasurable
    · exact integrableOn_const (coordinateBox_volume_ne_top 2 H)
    · intro n
      exact Eventually.of_forall
        (fun x => by simpa only [norm_norm] using
          sampledHalfspace_difference_norm_le_one (r n : ℝ) f c x)
    · exact hp
  simpa only [integral_zero] using hlim


/-- A sharper ACTUAL inner-box localization. The coarse padding 5r is
unnecessary here; 2r works for every natural r>=2, including signed inputs. -/
theorem scaledTileIndex_mem_integerBox_two {r : ℕ} (hr : 2≤r)
    (x : CoordinateSpace 2) (hx : x∈coordinateBox 2 1) :
    scaledTileIndex (r : ℝ) x∈integerBox 2 (2*r) := by
  have hrR : (2 : ℝ)≤(r : ℝ) := by exact_mod_cast hr
  have hb := (mem_coordinateBox x).mp hx
  apply (mem_integerBox _).mpr
  refine ⟨?_,?_,?_⟩
  · intro j
    have hreal : |((scaledTileIndex (r : ℝ) x).x j : ℝ)|≤((2*r : ℕ) : ℝ) := by
      change |(Int.floor ((r : ℝ)*x.1.1 j) : ℝ)|≤_
      have hf := scaledFloor_abs_le r 1 _ (hb.1 j)
      simp only [Nat.cast_one,mul_one] at hf
      simp only [Nat.cast_mul,Nat.cast_ofNat]
      exact hf.trans (by linarith only [hrR])
    exact_mod_cast hreal
  · intro j
    have hreal : |((scaledTileIndex (r : ℝ) x).y j : ℝ)|≤((2*r : ℕ) : ℝ) := by
      change |(Int.floor ((r : ℝ)*x.1.2 j) : ℝ)|≤_
      have hf := scaledFloor_abs_le r 1 _ (hb.2.1 j)
      simp only [Nat.cast_one,mul_one] at hf
      simp only [Nat.cast_mul,Nat.cast_ofNat]
      exact hf.trans (by linarith only [hrR])
    exact_mod_cast hreal
  · have hf : |((scaledTileIndex (r : ℝ) x).z : ℝ)|≤
        (r : ℝ)^2+2*((r : ℝ)+1)+1 := by
      change |((coordinateTileIndex (coordinateDilation (r : ℝ) x)).z : ℝ)|≤_
      simpa only [Nat.cast_one,one_pow,mul_one] using
        coordinateTileIndex_central_abs_le r 1 x hb.1 hb.2.2
    have hprod : 0≤(r : ℝ)*((r : ℝ)-2) :=
      mul_nonneg (Nat.cast_nonneg r) (by linarith only [hrR])
    have hpad : (r : ℝ)^2+2*((r : ℝ)+1)+1≤(((2*r : ℕ) : ℝ))^2 := by
      simp only [Nat.cast_mul,Nat.cast_ofNat]
      nlinarith only [hrR,hprod]
    have hreal := hf.trans hpad
    exact_mod_cast hreal

theorem finiteHalfcut_two_lift_eq_sampled {r : ℕ} (hr : 2≤r)
    (f : CoordinateSpace 2→L[ℝ]ℝ) (c : ℝ) (x : CoordinateSpace 2)
    (hx : x∈coordinateBox 2 1) :
    scaledCutFunction (r : ℝ) (finiteHalfcut (r : ℝ) (2*r) f c) x=
      sampledHalfspace (r : ℝ) f c x :=
  finiteHalfcut_lift_eq_sampled (r : ℝ) (2*r) f c x
    (scaledTileIndex_mem_integerBox_two hr x hx)

/-- The requested SINGLE finite discrete halfcut B_n, clipped at 2r_n,
converges on the fixed inner box. No uniform-in-halfspace strip estimate. -/
theorem finiteHalfcut_two_L1_tendsto (r : ℕ→ℕ)
    (hr : ∀n,1≤r n) (hrTop : Tendsto r atTop atTop)
    (f : CoordinateSpace 2→L[ℝ]ℝ) (hf : f≠0) (c : ℝ) :
    Tendsto
      (fun n => ∫x in coordinateBox 2 1,
        ‖scaledCutFunction (r n : ℝ) (finiteHalfcut (r n : ℝ) (2*r n) f c) x-
          (symmetricHalfspace f c).indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
      atTop (𝓝 0) := by
  have heq :
      (fun n => ∫x in coordinateBox 2 1,
        ‖scaledCutFunction (r n : ℝ) (finiteHalfcut (r n : ℝ) (2*r n) f c) x-
          (symmetricHalfspace f c).indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
        =ᶠ[atTop]
      (fun n => ∫x in coordinateBox 2 1,
        ‖sampledHalfspace (r n : ℝ) f c x-
          (symmetricHalfspace f c).indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume) := by
    filter_upwards [hrTop.eventually (eventually_ge_atTop 2)] with n hn
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_coordinateBox 2 1)] with x hx
    rw [finiteHalfcut_two_lift_eq_sampled hn f c x hx]
  exact (tendsto_congr' heq).2 (sampledHalfspace_L1_tendsto r hr hrTop f hf c 1)

def basisX (j : Fin 2) : CoordinateSpace 2 := ((Pi.single j 1,0),0)

def basisY (j : Fin 2) : CoordinateSpace 2 := ((0,Pi.single j 1),0)

def basisZ : CoordinateSpace 2 := (0,1)

theorem functional_coordinates (f : CoordinateSpace 2→L[ℝ]ℝ) (x : CoordinateSpace 2) :
    f x=(∑j : Fin 2,f (basisX j)*x.1.1 j)+
      (∑j : Fin 2,f (basisY j)*x.1.2 j)+f basisZ*x.2 := by
  have he : x=(∑j : Fin 2,x.1.1 j • basisX j)+
      (∑j : Fin 2,x.1.2 j • basisY j)+x.2 • basisZ := by
    rw [Fin.sum_univ_two,Fin.sum_univ_two]
    ext j <;> (try fin_cases j) <;> simp [basisX,basisY,basisZ]
  calc
    f x=f ((∑j : Fin 2,x.1.1 j • basisX j)+
      (∑j : Fin 2,x.1.2 j • basisY j)+x.2 • basisZ) := congrArg f he
    _=_ := by
      simp only [map_add,_root_.map_sum,map_smul,smul_eq_mul,Fin.sum_univ_two]
      ring

/-- Exact coefficient conversion to the ACTUAL existing integer symmetric
affine value. It holds with total real division, including algebraic r=0. -/
theorem normalized_affine_value (r : ℝ) (f : CoordinateSpace 2→L[ℝ]ℝ)
    (c : ℝ) (p : Point 2) :
    f (toSymmetric (normalizedLatticePoint r p))-c=
      symmetricAffineValue (fun j => r⁻¹*f (basisX j))
        (fun j => r⁻¹*f (basisY j)) ((r⁻¹)^2*f basisZ) (-c) p := by
  change f ((fun j : Fin 2 => r⁻¹*(p.x j : ℝ),
    fun j : Fin 2 => r⁻¹*(p.y j : ℝ)),
    (r⁻¹)^2*(p.z : ℝ)-(∑j : Fin 2,(r⁻¹*(p.x j : ℝ))*(r⁻¹*(p.y j : ℝ)))/2)-c=_
  rw [functional_coordinates]
  simp only [symmetricAffineValue,doubledSymmetricZ,Fin.sum_univ_two]
  push_cast
  ring

/-- The finite cut is literally the owned planar-box cut at identity, with
scaled coefficients. This enables existing actual vertical-band suppliers. -/
theorem finiteHalfcut_eq_symmetricPlanarBoxCut (r : ℝ) (R : ℕ)
    (f : CoordinateSpace 2→L[ℝ]ℝ) (c : ℝ) :
    finiteHalfcut r R f c=
      symmetricPlanarBoxCut (fun j => r⁻¹*f (basisX j))
        (fun j => r⁻¹*f (basisY j)) ((r⁻¹)^2*f basisZ) (-c) (1 : Point 2) R := by
  apply Finset.ext
  intro p
  rw [mem_symmetricPlanarBoxCut]
  simp only [finiteHalfcut,Finset.mem_filter,one_smul]
  rw [←normalized_affine_value r f c p]
  simp only [sub_pos]

end
end RicciVerification.HeisenbergHalfspaceTileSampling
end


#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.sampledPoint
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.sampledPoint_x
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.sampledPoint_y
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.sampledPoint_z
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.abs_floor_sub_le_one
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.normalized_floor_error_le
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.sampledPoint_central_error_le
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.normalized_floor_tendsto
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.sampledPoint_tendsto
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.symmetricHalfspace
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.sampledHalfspace
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.finiteHalfcut
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.measurableSet_symmetricHalfspace
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.finiteHalfcut_lift_eq_sampled
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.sampledHalfspace_integrableOn_box
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.threshold_indicator_tendsto
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.sampledHalfspace_tendsto_off_level
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.symmetricLevel_null
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.ae_sampledHalfspace_tendsto
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.sampledHalfspace_difference_norm_le_one
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.sampledHalfspace_L1_tendsto
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.scaledTileIndex_mem_integerBox_two
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.finiteHalfcut_two_lift_eq_sampled
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.finiteHalfcut_two_L1_tendsto
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.basisX
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.basisY
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.basisZ
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.functional_coordinates
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.normalized_affine_value
#print axioms RicciVerification.HeisenbergHalfspaceTileSampling.finiteHalfcut_eq_symmetricPlanarBoxCut
