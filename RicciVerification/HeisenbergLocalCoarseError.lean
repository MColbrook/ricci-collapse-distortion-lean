module

public import RicciVerification.HeisenbergCoarseTileIndex
public import RicciVerification.HeisenbergTileIndexLocalization
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-! Actual coarse approximation on regions at a fixed continuum scale.
Primary GPT-6 assembly reuses the owned exact finite-region integral,
regular-cut discrete approximation, actual coarse quotient and signed tile
localization. Finite sums, ordered powers and proof-producing ring/field
tactics retain their original pinned Lean/Mathlib contributors' Apache2
attribution. No approximation bound is supplied as a new premise.

For natural r>=1, k>=1, k<=r and C>=1, the actual finite region is the
source LEFT word ball of radius C*r, while the continuum normalization
is by r. SourceRegularThrough with (C+56)*r<=N gives the explicit integral
error constant (3^5*28^7)*K42*B^5*(C+56)^5*(k/r).
For fixed H, C=14*(H+4) contains every actual scaled fine index of the
closed coordinate region |x_j|,|y_j|<=H, |z|<=H^2. The finite-region lift
there agrees with the untruncated actual lattice function. The finite
mean profile agrees there with the actual coarse approximation under the
stated fixed-label localization bound. H=0 and signed coordinates are
included. These pointwise agreements and integrals do not yet establish
compactness, convergence, classification or the Naor--Young endpoint. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open MeasureTheory
open scoped BigOperators
namespace RicciVerification.HeisenbergLocalCoarseError
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation HeisenbergTileLift
open HeisenbergFiniteRegionLift HeisenbergCoarseTileIndex HeisenbergTileIndexLocalization
open RicciVerification.L1Perimeter

 theorem source_regular_scaled_region_error
    {A : Finset (Lattice.Point 2)} {B N C k r : ℕ}
    (hreg : SourceRegularThrough A B N) (hC : 1≤C) (hk : 1≤k) (hr : 1≤r)
    (hkr : k≤r) (hN : (C+56)*r≤N) (a : Lattice.Point 2) :
    (∫x : CoordinateSpace 2,
      ‖scaledRegionLift (r : ℝ) (leftWordBall a (C*r)) (cutIndicator A) x-
        scaledRegionLift (r : ℝ) (leftWordBall a (C*r))
          (coarseApproximation (cutIndicator A) k) x‖ ∂volume)≤
      (3^5*28^7 : ℝ)*(Lattice.coarsePackingConstant 42 : ℝ)*(B : ℝ)^5*
        ((C+56 : ℕ) : ℝ)^5*((k : ℝ)/(r : ℝ)) := by
  have hrR : (0 : ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hCr : 1≤C*r := by
    have hpos : 0<C*r := Nat.mul_pos (by omega) (by omega)
    omega
  have hrad : C*r+56*k≤(C+56)*r := by nlinarith only [hkr]
  have hu := source_regular_coarseApproximation_error hreg hk hCr (hrad.trans hN) a
  have hradR : ((C*r+56*k : ℕ) : ℝ)≤((C+56 : ℕ) : ℝ)*(r : ℝ) := by
    exact_mod_cast hrad
  have hp : (((C*r+56*k : ℕ) : ℝ))^5≤(((C+56 : ℕ) : ℝ)*(r : ℝ))^5 := by gcongr
  have hcoef : 0≤(3^5*28^7 : ℝ)*(Lattice.coarsePackingConstant 42 : ℝ)*(k : ℝ) := by
    positivity
  rw [integral_norm_sub_scaledRegionLift hrR]
  calc
    _=(∑q∈leftWordBall a (C*r),
        ‖cutIndicator A q-coarseApproximation (cutIndicator A) k q‖)/(r : ℝ)^6 := by
      simp only [Real.norm_eq_abs,div_eq_mul_inv]
      ring
    _≤_ := by
      apply (div_le_iff₀ (pow_pos hrR 6)).mpr
      calc
        _≤(3^5*28^7 : ℝ)*(Lattice.coarsePackingConstant 42 : ℝ)*(k : ℝ)*
          ((B : ℝ)^5*((C*r+56*k : ℕ) : ℝ)^5) := hu
        _≤(3^5*28^7 : ℝ)*(Lattice.coarsePackingConstant 42 : ℝ)*(k : ℝ)*
          ((B : ℝ)^5*(((C+56 : ℕ) : ℝ)*(r : ℝ))^5) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) hcoef
        _=_ := by field_simp [hrR.ne'] <;> ring

 theorem source_regular_coordinate_box_region_error
    {A : Finset (Lattice.Point 2)} {B N k r : ℕ} (H : ℕ)
    (hreg : SourceRegularThrough A B N) (hk : 1≤k) (hr : 1≤r)
    (hkr : k≤r) (hN : (14*(H+4)+56)*r≤N) :
    (∫x : CoordinateSpace 2,
      ‖scaledRegionLift (r : ℝ) (leftWordBall (1 : Lattice.Point 2) (14*(H+4)*r))
          (cutIndicator A) x-
        scaledRegionLift (r : ℝ) (leftWordBall (1 : Lattice.Point 2) (14*(H+4)*r))
          (coarseApproximation (cutIndicator A) k) x‖ ∂volume)≤
      (3^5*28^7 : ℝ)*(Lattice.coarsePackingConstant 42 : ℝ)*(B : ℝ)^5*
        ((14*(H+4)+56 : ℕ) : ℝ)^5*((k : ℝ)/(r : ℝ)) :=
  source_regular_scaled_region_error hreg (by omega) hk hr hkr hN 1

 theorem coordinate_box_scaledRegionLift_eq {r : ℕ} (hr : 1≤r) (H : ℕ)
    (F : Lattice.Point 2→ℝ) (x : CoordinateSpace 2)
    (hx : ∀j : Fin 2,|x.1.1 j|≤(H : ℝ))
    (hy : ∀j : Fin 2,|x.1.2 j|≤(H : ℝ)) (hz : |x.2|≤(H : ℝ)^2) :
    scaledRegionLift (r : ℝ) (leftWordBall (1 : Lattice.Point 2) (14*(H+4)*r)) F x=
      F (coordinateTileIndex (coordinateDilation (r : ℝ) x)) := by
  rw [scaledRegionLift_apply,if_pos (coordinateTileIndex_mem_identity_leftWordBall hr H x hx hy hz)]

 theorem coordinate_box_mean_profile_eq {r k D : ℕ} (hr : 1≤r) (hk : 1≤k)
    (H : ℕ) (hD : 14*(H+4)*r≤D*k) (F : Lattice.Point 2→ℝ)
    (x : CoordinateSpace 2) (hx : ∀j : Fin 2,|x.1.1 j|≤(H : ℝ))
    (hy : ∀j : Fin 2,|x.1.2 j|≤(H : ℝ)) (hz : |x.2|≤(H : ℝ)^2) :
    coarseProfile (r : ℝ) k (integerBox 2 (D+14))
      (fun q => coarseCellMean F (Lattice.integerDilate (k : ℤ) q) k) x=
      coarseApproximation F k (coordinateTileIndex (coordinateDilation (r : ℝ) x)) :=
  coarseProfile_mean_eq_of_wordBall hk hD (r : ℝ) F x
    (coordinateTileIndex_mem_wordBall hr H x hx hy hz)

 theorem coordinate_box_scaledRegionLift_coarse_eq_profile {r k D : ℕ}
    (hr : 1≤r) (hk : 1≤k) (H : ℕ) (hD : 14*(H+4)*r≤D*k)
    (F : Lattice.Point 2→ℝ) (x : CoordinateSpace 2)
    (hx : ∀j : Fin 2,|x.1.1 j|≤(H : ℝ))
    (hy : ∀j : Fin 2,|x.1.2 j|≤(H : ℝ)) (hz : |x.2|≤(H : ℝ)^2) :
    scaledRegionLift (r : ℝ) (leftWordBall (1 : Lattice.Point 2) (14*(H+4)*r))
        (coarseApproximation F k) x=
      coarseProfile (r : ℝ) k (integerBox 2 (D+14))
        (fun q => coarseCellMean F (Lattice.integerDilate (k : ℤ) q) k) x := by
  rw [coordinate_box_scaledRegionLift_eq hr H (coarseApproximation F k) x hx hy hz]
  exact (coordinate_box_mean_profile_eq hr hk H hD F x hx hy hz).symm

end
end RicciVerification.HeisenbergLocalCoarseError

#print axioms RicciVerification.HeisenbergLocalCoarseError.source_regular_scaled_region_error
#print axioms RicciVerification.HeisenbergLocalCoarseError.source_regular_coordinate_box_region_error
#print axioms RicciVerification.HeisenbergLocalCoarseError.coordinate_box_scaledRegionLift_eq
#print axioms RicciVerification.HeisenbergLocalCoarseError.coordinate_box_mean_profile_eq
#print axioms RicciVerification.HeisenbergLocalCoarseError.coordinate_box_scaledRegionLift_coarse_eq_profile
