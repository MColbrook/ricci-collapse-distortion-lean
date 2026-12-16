module

public import RicciVerification.HeisenbergTileLift
public import RicciVerification.HeisenbergCoordinateDilation
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Positively rescaled real lattice lifts in actual product coordinates.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream coordinate tiles, dilation and finite integral
planning, and is excluded from independent complete-body reviews of this
implementation. The author ran no Lean, SSH, native checks, logs or Comparator.

The actual scaled tile is delta_(1/r) of the actual LEFT unit tile. Its
membership is tested by the actual unit-tile index AFTER delta_r. Exact
tile volume scaling is the owned linear determinant theorem. Integrability
and integrals then use finite indicator sums, not an assumed change-of-
variables integral formula. Real Bochner APIs retain Zhouhang Zhou's,
Yury Kudryashov's, Sebastien Gouezel's, Remy Degenne's and the original
Mathlib contributors' Apache2 attribution. ENNReal finite-volume/toReal
and Finsupp APIs retain their original pinned Mathlib attribution.

All ranks m, including zero, are included. Integral, measurability and
integrability assertions require r > 0. The real normalization is
(r^(2m+2)) inverse, hence r^(-6) for H5. No measure/topology instance is
installed on the algebraic raw HeisenbergPoint type. No Finsupp norm,
quotient L1 isometry, coarse-boundary premise, compactness, classification
or Naor--Young endpoint is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open Set MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace RicciVerification.HeisenbergScaledTileLift
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergUnitTiles HeisenbergUnitTileMeasure HeisenbergTileLift

theorem coordinateDilation_inv_right {m : ℕ} {r : ℝ} (hr : r≠0)
    (x : CoordinateSpace m) :
    coordinateDilation r (coordinateDilation r⁻¹ x)=x := by
  simpa only [inv_inv] using
    coordinateDilation_inv_left (inv_ne_zero hr) x

def scaledUnitTile {m : ℕ} (r : ℝ) (q : Lattice.Point m) :
    Set (CoordinateSpace m) :=
  coordinateDilation r⁻¹ '' coordinateUnitTile q

theorem mem_scaledUnitTile_iff {m : ℕ} {r : ℝ} (hr : 0<r)
    (q : Lattice.Point m) (x : CoordinateSpace m) :
    x∈scaledUnitTile r q ↔ coordinateTileIndex (coordinateDilation r x)=q := by
  change x∈coordinateDilation r⁻¹ '' coordinateUnitTile q ↔ _
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [coordinateDilation_inv_right hr.ne' y]
    exact (mem_coordinateUnitTile_iff_index q y).mp hy
  · intro hx
    exact ⟨coordinateDilation r x,
      (mem_coordinateUnitTile_iff_index q _).mpr hx,
      coordinateDilation_inv_left hr.ne' x⟩

def scaledTileLift {m : ℕ} (r : ℝ) (f : Lattice.Point m →₀ ℝ)
    (x : CoordinateSpace m) : ℝ :=
  f (coordinateTileIndex (coordinateDilation r x))

theorem scaledTileLift_apply {m : ℕ} (r : ℝ) (f : Lattice.Point m →₀ ℝ)
    (x : CoordinateSpace m) :
    scaledTileLift r f x=
      f (latticeTileIndex ((pointEquiv m).symm (coordinateDilation r x))) := rfl

theorem scaledTileLift_eq_tileLift {m : ℕ} (r : ℝ) (f : Lattice.Point m →₀ ℝ)
    (x : CoordinateSpace m) :
    scaledTileLift r f x=tileLift f (coordinateDilation r x) := rfl

theorem measurableSet_scaledUnitTile {m : ℕ} {r : ℝ} (hr : 0<r)
    (q : Lattice.Point m) :
    MeasurableSet (scaledUnitTile r q) :=
  measurableSet_coordinateDilation_image (inv_ne_zero hr.ne')
    (measurableSet_coordinateUnitTile q)

theorem scaledUnitTile_volume {m : ℕ} {r : ℝ} (hr : 0<r)
    (q : Lattice.Point m) :
    (volume : Measure (CoordinateSpace m)) (scaledUnitTile r q)=
      1/(ENNReal.ofReal r)^(2*m+2) := by
  rw [scaledUnitTile,coordinateDilation_volume_image_inv hr,coordinateUnitTile_volume]

theorem scaledUnitTile_volume_ne_top {m : ℕ} {r : ℝ} (hr : 0<r)
    (q : Lattice.Point m) :
    (volume : Measure (CoordinateSpace m)) (scaledUnitTile r q)≠∞ := by
  rw [scaledUnitTile_volume hr]
  exact ENNReal.div_ne_top ENNReal.one_ne_top
    (ENNReal.pow_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hr)) (2*m+2))

theorem scaledUnitTile_volume_toReal {m : ℕ} {r : ℝ} (hr : 0<r)
    (q : Lattice.Point m) :
    ((volume : Measure (CoordinateSpace m)) (scaledUnitTile r q)).toReal=
      (r^(2*m+2))⁻¹ := by
  simp only [scaledUnitTile_volume hr,ENNReal.toReal_div,ENNReal.toReal_one,
    one_div,ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le]

theorem scaledTileLift_eq_sum {m : ℕ} {r : ℝ} (hr : 0<r)
    (f : Lattice.Point m →₀ ℝ) :
    scaledTileLift r f=
      fun x => ∑q∈f.support,
        (scaledUnitTile r q).indicator (fun _ : CoordinateSpace m => f q) x := by
  exact finiteIndex_indicator_sum
    (fun x => coordinateTileIndex (coordinateDilation r x)) (scaledUnitTile r)
    (mem_scaledUnitTile_iff hr) f.support (fun q => f q)
    (fun q hq => Finsupp.notMem_support_iff.mp hq)

theorem norm_scaledTileLift_eq_sum {m : ℕ} {r : ℝ} (hr : 0<r)
    (f : Lattice.Point m →₀ ℝ) :
    (fun x => ‖scaledTileLift r f x‖)=
      fun x => ∑q∈f.support,
        (scaledUnitTile r q).indicator (fun _ : CoordinateSpace m => |f q|) x := by
  have h := finiteIndex_indicator_sum
    (fun x => coordinateTileIndex (coordinateDilation r x)) (scaledUnitTile r)
    (mem_scaledUnitTile_iff hr) f.support (fun q => |f q|)
    (by intro q hq; rw [Finsupp.notMem_support_iff.mp hq,abs_zero])
  simpa only [scaledTileLift,Real.norm_eq_abs] using h

theorem measurable_scaledTileLift {m : ℕ} {r : ℝ} (hr : 0<r)
    (f : Lattice.Point m →₀ ℝ) :
    Measurable (scaledTileLift r f) := by
  rw [scaledTileLift_eq_sum hr]
  exact f.support.measurable_sum
    (fun q _ => measurable_const.indicator (measurableSet_scaledUnitTile hr q))

theorem integrable_scaledUnitTile_indicator_const {m : ℕ} {r : ℝ} (hr : 0<r)
    (q : Lattice.Point m) (a : ℝ) :
    Integrable
      ((scaledUnitTile r q).indicator (fun _ : CoordinateSpace m => a))
      (volume : Measure (CoordinateSpace m)) := by
  have hc :
      IntegrableOn (fun _ : CoordinateSpace m => a) (scaledUnitTile r q)
        (volume : Measure (CoordinateSpace m)) :=
    integrableOn_const (scaledUnitTile_volume_ne_top hr q)
  exact hc.integrable_indicator (measurableSet_scaledUnitTile hr q)

theorem integral_scaledUnitTile_indicator_const {m : ℕ} {r : ℝ} (hr : 0<r)
    (q : Lattice.Point m) (a : ℝ) :
    (∫x : CoordinateSpace m,
      (scaledUnitTile r q).indicator (fun _ : CoordinateSpace m => a) x ∂volume)=
      (r^(2*m+2))⁻¹*a := by
  rw [integral_indicator_const a (measurableSet_scaledUnitTile hr q)]
  change ((volume : Measure (CoordinateSpace m)) (scaledUnitTile r q)).toReal • a=
    (r^(2*m+2))⁻¹*a
  rw [scaledUnitTile_volume_toReal hr,smul_eq_mul]

theorem integrable_scaledTileLift {m : ℕ} {r : ℝ} (hr : 0<r)
    (f : Lattice.Point m →₀ ℝ) :
    Integrable (scaledTileLift r f) (volume : Measure (CoordinateSpace m)) := by
  rw [scaledTileLift_eq_sum hr]
  exact integrable_finsetSum f.support
    (fun q _ => integrable_scaledUnitTile_indicator_const hr q (f q))

theorem integrable_norm_scaledTileLift {m : ℕ} {r : ℝ} (hr : 0<r)
    (f : Lattice.Point m →₀ ℝ) :
    Integrable (fun x => ‖scaledTileLift r f x‖)
      (volume : Measure (CoordinateSpace m)) :=
  (integrable_scaledTileLift hr f).norm

theorem integral_scaledTileLift {m : ℕ} {r : ℝ} (hr : 0<r)
    (f : Lattice.Point m →₀ ℝ) :
    (∫x : CoordinateSpace m,scaledTileLift r f x ∂volume)=
      (r^(2*m+2))⁻¹*(∑q∈f.support,f q) := by
  rw [scaledTileLift_eq_sum hr,
    integral_finsetSum f.support
      (fun q _ => integrable_scaledUnitTile_indicator_const hr q (f q))]
  simp only [integral_scaledUnitTile_indicator_const hr]
  rw [Finset.mul_sum]

theorem integral_norm_scaledTileLift {m : ℕ} {r : ℝ} (hr : 0<r)
    (f : Lattice.Point m →₀ ℝ) :
    (∫x : CoordinateSpace m,‖scaledTileLift r f x‖ ∂volume)=
      (r^(2*m+2))⁻¹*(∑q∈f.support,|f q|) := by
  rw [norm_scaledTileLift_eq_sum hr,
    integral_finsetSum f.support
      (fun q _ => integrable_scaledUnitTile_indicator_const hr q |f q|)]
  simp only [integral_scaledUnitTile_indicator_const hr]
  rw [Finset.mul_sum]

end
end RicciVerification.HeisenbergScaledTileLift

#print axioms RicciVerification.HeisenbergScaledTileLift.coordinateDilation_inv_right
#print axioms RicciVerification.HeisenbergScaledTileLift.scaledUnitTile
#print axioms RicciVerification.HeisenbergScaledTileLift.mem_scaledUnitTile_iff
#print axioms RicciVerification.HeisenbergScaledTileLift.scaledTileLift
#print axioms RicciVerification.HeisenbergScaledTileLift.scaledTileLift_apply
#print axioms RicciVerification.HeisenbergScaledTileLift.scaledTileLift_eq_tileLift
#print axioms RicciVerification.HeisenbergScaledTileLift.measurableSet_scaledUnitTile
#print axioms RicciVerification.HeisenbergScaledTileLift.scaledUnitTile_volume
#print axioms RicciVerification.HeisenbergScaledTileLift.scaledUnitTile_volume_ne_top
#print axioms RicciVerification.HeisenbergScaledTileLift.scaledUnitTile_volume_toReal
#print axioms RicciVerification.HeisenbergScaledTileLift.scaledTileLift_eq_sum
#print axioms RicciVerification.HeisenbergScaledTileLift.norm_scaledTileLift_eq_sum
#print axioms RicciVerification.HeisenbergScaledTileLift.measurable_scaledTileLift
#print axioms RicciVerification.HeisenbergScaledTileLift.integrable_scaledUnitTile_indicator_const
#print axioms RicciVerification.HeisenbergScaledTileLift.integral_scaledUnitTile_indicator_const
#print axioms RicciVerification.HeisenbergScaledTileLift.integrable_scaledTileLift
#print axioms RicciVerification.HeisenbergScaledTileLift.integrable_norm_scaledTileLift
#print axioms RicciVerification.HeisenbergScaledTileLift.integral_scaledTileLift
#print axioms RicciVerification.HeisenbergScaledTileLift.integral_norm_scaledTileLift