module

public import RicciVerification.HeisenbergTileLift
public import RicciVerification.HeisenbergCoordinateDilation
public import RicciVerification.L1IntegerBoxes
public import RicciVerification.L1WordBallPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual signed tile-index localization after positive natural dilation in H5.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream tile-index, dilation, finite-box and common-ambient
planning and is excluded from independent complete-body reviews of this
implementation. The author ran no Lean, SSH, native checks, logs or Comparator.

The index is the owned coordinateTileIndex transported from the actual
nonsymmetric LEFT unit factorization. The central dividend retains the
actual sum floor(rx_j)*(ry_j-floor(ry_j)); no symmetric-coordinate
substitution is made. Signed Int.floor bounds, absolute-value triangle
inequalities, finite sums and proof-producing arithmetic retain Mario
Carneiro's, Kevin Kappelmann's, Floris van Doorn's and the original
Lean/Mathlib contributors' Apache2 attribution. Exact integer-box
membership and horizontal-word reachability are the owned L1IntegerBoxes
and LatticePaths suppliers.

The localization theorem is for natural r >= 1, arbitrary natural H
including zero, and every signed real x in the explicit coordinate bounds.
The index lies in integerBox 2 ((H+4)*r), then in wordBall 2
(14*(H+4)*r), and in the same leftWordBall about the lattice identity.
No measurability, source-cut regularity or approximation premise on x is
used. No coordinateBox measure theorem, raw-point instances, CC metric
identification, true-filled/ideal-cell equality, compactness, classification
or Naor--Young endpoint is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open Set
open scoped BigOperators

namespace RicciVerification.HeisenbergTileIndexLocalization
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergUnitTiles HeisenbergTileLift

def scaledTileShear (s : ℝ) (x : CoordinateSpace 2) : ℝ :=
  ∑j : Fin 2,(Int.floor (s*x.1.1 j) : ℝ)*
    (s*x.1.2 j-(Int.floor (s*x.1.2 j) : ℝ))

def scaledTileDividend (s : ℝ) (x : CoordinateSpace 2) : ℝ :=
  s^2*x.2-scaledTileShear s x

theorem coordinateTileIndex_dilation_x {m : ℕ} (s : ℝ)
    (x : CoordinateSpace m) (j : Fin m) :
    (coordinateTileIndex (coordinateDilation s x)).x j=Int.floor (s*x.1.1 j) := rfl

theorem coordinateTileIndex_dilation_y {m : ℕ} (s : ℝ)
    (x : CoordinateSpace m) (j : Fin m) :
    (coordinateTileIndex (coordinateDilation s x)).y j=Int.floor (s*x.1.2 j) := rfl

theorem coordinateTileIndex_dilation_z (s : ℝ) (x : CoordinateSpace 2) :
    (coordinateTileIndex (coordinateDilation s x)).z=Int.floor (scaledTileDividend s x) := rfl

/-- Absolute floor control for arbitrary signed real input. -/
theorem abs_intFloor_real_le (a : ℝ) :
    |(Int.floor a : ℝ)|≤|a|+1 := by
  have hf := sub_floor_unit_bounds a
  have hfrac : |a-(Int.floor a : ℝ)|≤1 := by
    rw [abs_of_nonneg hf.1]
    exact hf.2.le
  calc
    |(Int.floor a : ℝ)|=|a-(a-(Int.floor a : ℝ))| := by congr 1; ring
    _≤|a|+|a-(Int.floor a : ℝ)| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le a (a-(Int.floor a : ℝ))
    _≤|a|+1 := add_le_add le_rfl hfrac

theorem scaledFloor_abs_le (r H : ℕ) (a : ℝ) (ha : |a|≤(H : ℝ)) :
    |(Int.floor ((r : ℝ)*a) : ℝ)|≤(r : ℝ)*(H : ℝ)+1 := by
  calc
    _≤|(r : ℝ)*a|+1 := abs_intFloor_real_le _
    _=(r : ℝ)*|a|+1 := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg r)]
    _≤(r : ℝ)*(H : ℝ)+1 :=
      add_le_add (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg r)) le_rfl

/-- Each signed shear term uses a nonnegative remainder strictly below one.
The y coordinates need no bound for this shear estimate. -/
theorem scaledTileShear_abs_le (r H : ℕ) (x : CoordinateSpace 2)
    (hx : ∀j : Fin 2,|x.1.1 j|≤(H : ℝ)) :
    |scaledTileShear (r : ℝ) x|≤2*((r : ℝ)*(H : ℝ)+1) := by
  have hterm (j : Fin 2) :
      |(Int.floor ((r : ℝ)*x.1.1 j) : ℝ)*
        ((r : ℝ)*x.1.2 j-(Int.floor ((r : ℝ)*x.1.2 j) : ℝ))|≤
      (r : ℝ)*(H : ℝ)+1 := by
    have hf := sub_floor_unit_bounds ((r : ℝ)*x.1.2 j)
    rw [abs_mul,abs_of_nonneg hf.1]
    calc
      _≤|(Int.floor ((r : ℝ)*x.1.1 j) : ℝ)| *1 :=
        mul_le_mul_of_nonneg_left hf.2.le (abs_nonneg _)
      _=|(Int.floor ((r : ℝ)*x.1.1 j) : ℝ)| := mul_one _
      _≤(r : ℝ)*(H : ℝ)+1 := scaledFloor_abs_le r H _ (hx j)
  calc
    |scaledTileShear (r : ℝ) x|≤
        ∑j : Fin 2,|(Int.floor ((r : ℝ)*x.1.1 j) : ℝ)*
          ((r : ℝ)*x.1.2 j-(Int.floor ((r : ℝ)*x.1.2 j) : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑_j : Fin 2,((r : ℝ)*(H : ℝ)+1) :=
      Finset.sum_le_sum (fun j _ => hterm j)
    _=2*((r : ℝ)*(H : ℝ)+1) := by rw [Fin.sum_univ_two]; ring

theorem scaledTileDividend_abs_le (r H : ℕ) (x : CoordinateSpace 2)
    (hx : ∀j : Fin 2,|x.1.1 j|≤(H : ℝ))
    (hz : |x.2|≤(H : ℝ)^2) :
    |scaledTileDividend (r : ℝ) x|≤
      (r : ℝ)^2*(H : ℝ)^2+2*((r : ℝ)*(H : ℝ)+1) := by
  calc
    _≤|(r : ℝ)^2*x.2|+|scaledTileShear (r : ℝ) x| := by
      simpa only [scaledTileDividend,Real.norm_eq_abs] using
        norm_sub_le ((r : ℝ)^2*x.2) (scaledTileShear (r : ℝ) x)
    _=(r : ℝ)^2*|x.2|+|scaledTileShear (r : ℝ) x| := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (r : ℝ))]
    _≤(r : ℝ)^2*(H : ℝ)^2+2*((r : ℝ)*(H : ℝ)+1) :=
      add_le_add (mul_le_mul_of_nonneg_left hz (sq_nonneg (r : ℝ)))
        (scaledTileShear_abs_le r H x hx)

theorem coordinateTileIndex_central_abs_le (r H : ℕ) (x : CoordinateSpace 2)
    (hx : ∀j : Fin 2,|x.1.1 j|≤(H : ℝ))
    (hz : |x.2|≤(H : ℝ)^2) :
    |((coordinateTileIndex (coordinateDilation (r : ℝ) x)).z : ℝ)|≤
      (r : ℝ)^2*(H : ℝ)^2+2*((r : ℝ)*(H : ℝ)+1)+1 := by
  rw [coordinateTileIndex_dilation_z]
  exact (abs_intFloor_real_le _).trans
    (add_le_add (scaledTileDividend_abs_le r H x hx hz) le_rfl)

theorem localization_horizontal_padding {r : ℕ} (hr : 1≤r) (H : ℕ) :
    (r : ℝ)*(H : ℝ)+1≤(((H+4)*r : ℕ) : ℝ) := by
  have hrR : (1 : ℝ)≤(r : ℝ) := by exact_mod_cast hr
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  nlinarith only [hrR]

theorem localization_central_padding {r : ℕ} (hr : 1≤r) (H : ℕ) :
    (r : ℝ)^2*(H : ℝ)^2+2*((r : ℝ)*(H : ℝ)+1)+1≤
      ((((H+4)*r : ℕ) : ℝ))^2 := by
  have hrR : (1 : ℝ)≤(r : ℝ) := by exact_mod_cast hr
  have hr2 : (1 : ℝ)≤(r : ℝ)^2 := by
    nlinarith only [hrR,sq_nonneg ((r : ℝ)-1)]
  have hcross : 0≤(H : ℝ)*(r : ℝ)*(4*(r : ℝ)-1) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg H) (Nat.cast_nonneg r))
      (by linarith only [hrR])
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  nlinarith only [hr2,hcross]

/-- Localization in the owned actual finite integer box, with no sign
assumption on any input coordinate. H=0 is permitted. -/
theorem coordinateTileIndex_mem_integerBox {r : ℕ} (hr : 1≤r) (H : ℕ)
    (x : CoordinateSpace 2)
    (hx : ∀j : Fin 2,|x.1.1 j|≤(H : ℝ))
    (hy : ∀j : Fin 2,|x.1.2 j|≤(H : ℝ))
    (hz : |x.2|≤(H : ℝ)^2) :
    coordinateTileIndex (coordinateDilation (r : ℝ) x)∈
      L1Perimeter.integerBox 2 ((H+4)*r) := by
  apply (L1Perimeter.mem_integerBox _).mpr
  refine ⟨?_,?_,?_⟩
  · intro j
    have hreal :
        |((coordinateTileIndex (coordinateDilation (r : ℝ) x)).x j : ℝ)|≤
          (((H+4)*r : ℕ) : ℝ) := by
      rw [coordinateTileIndex_dilation_x]
      exact (scaledFloor_abs_le r H _ (hx j)).trans
        (localization_horizontal_padding hr H)
    exact_mod_cast hreal
  · intro j
    have hreal :
        |((coordinateTileIndex (coordinateDilation (r : ℝ) x)).y j : ℝ)|≤
          (((H+4)*r : ℕ) : ℝ) := by
      rw [coordinateTileIndex_dilation_y]
      exact (scaledFloor_abs_le r H _ (hy j)).trans
        (localization_horizontal_padding hr H)
    exact_mod_cast hreal
  · have hreal :
        |((coordinateTileIndex (coordinateDilation (r : ℝ) x)).z : ℝ)|≤
          ((((H+4)*r : ℕ) : ℝ))^2 :=
      (coordinateTileIndex_central_abs_le r H x hx hz).trans
        (localization_central_padding hr H)
    exact_mod_cast hreal

theorem coordinateTileIndex_mem_wordBall {r : ℕ} (hr : 1≤r) (H : ℕ)
    (x : CoordinateSpace 2)
    (hx : ∀j : Fin 2,|x.1.1 j|≤(H : ℝ))
    (hy : ∀j : Fin 2,|x.1.2 j|≤(H : ℝ))
    (hz : |x.2|≤(H : ℝ)^2) :
    coordinateTileIndex (coordinateDilation (r : ℝ) x)∈
      Lattice.wordBall 2 (14*(H+4)*r) := by
  have hpos : 0<(H+4)*r := Nat.mul_pos (by omega) (by omega)
  have hR : 1≤(H+4)*r := by omega
  have h := L1Perimeter.integerBox_mem_wordBall hR
    (coordinateTileIndex_mem_integerBox hr H x hx hy hz)
  simpa only [Nat.mul_assoc] using h

theorem coordinateTileIndex_mem_identity_leftWordBall {r : ℕ} (hr : 1≤r) (H : ℕ)
    (x : CoordinateSpace 2)
    (hx : ∀j : Fin 2,|x.1.1 j|≤(H : ℝ))
    (hy : ∀j : Fin 2,|x.1.2 j|≤(H : ℝ))
    (hz : |x.2|≤(H : ℝ)^2) :
    coordinateTileIndex (coordinateDilation (r : ℝ) x)∈
      L1Perimeter.leftWordBall (1 : Lattice.Point 2) (14*(H+4)*r) := by
  apply (L1Perimeter.mem_leftWordBall (1 : Lattice.Point 2) _).mpr
  simpa only [inv_one,one_mul] using coordinateTileIndex_mem_wordBall hr H x hx hy hz

end
end RicciVerification.HeisenbergTileIndexLocalization

#print axioms RicciVerification.HeisenbergTileIndexLocalization.scaledTileShear
#print axioms RicciVerification.HeisenbergTileIndexLocalization.scaledTileDividend
#print axioms RicciVerification.HeisenbergTileIndexLocalization.coordinateTileIndex_dilation_x
#print axioms RicciVerification.HeisenbergTileIndexLocalization.coordinateTileIndex_dilation_y
#print axioms RicciVerification.HeisenbergTileIndexLocalization.coordinateTileIndex_dilation_z
#print axioms RicciVerification.HeisenbergTileIndexLocalization.abs_intFloor_real_le
#print axioms RicciVerification.HeisenbergTileIndexLocalization.scaledFloor_abs_le
#print axioms RicciVerification.HeisenbergTileIndexLocalization.scaledTileShear_abs_le
#print axioms RicciVerification.HeisenbergTileIndexLocalization.scaledTileDividend_abs_le
#print axioms RicciVerification.HeisenbergTileIndexLocalization.coordinateTileIndex_central_abs_le
#print axioms RicciVerification.HeisenbergTileIndexLocalization.localization_horizontal_padding
#print axioms RicciVerification.HeisenbergTileIndexLocalization.localization_central_padding
#print axioms RicciVerification.HeisenbergTileIndexLocalization.coordinateTileIndex_mem_integerBox
#print axioms RicciVerification.HeisenbergTileIndexLocalization.coordinateTileIndex_mem_wordBall
#print axioms RicciVerification.HeisenbergTileIndexLocalization.coordinateTileIndex_mem_identity_leftWordBall