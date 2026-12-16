module

public import RicciVerification.HeisenbergScaledTileLift
public import RicciVerification.L1CoarseApproximation
public import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Finite-region lattice functions and their actual normalized real lifts.
Primary GPT-6 assembly reuses the owned finite tile partition, real
Bochner integrals, exact anisotropic volume and coarse approximation.
Canonical Finsupp.onFinset and finite-sum restriction proofs preserve
Johannes Holzl's, Mario Carneiro's and the original pinned Mathlib
contributors' Apache2 attribution. Bochner integral suppliers preserve
Zhouhang Zhou's, Yury Kudryashov's, Sebastien Gouezel's, Remy Degenne's
and their original contributors' attribution.

The finite region is an actual finite set of lattice points. Its lift is
zero off the actual scaled union of those points' LEFT unit tiles. The
coefficient support may be smaller than the region, including empty.
For positive real r, the exact integral of the norm difference is
r^(-(2*m+2)) times the actual finite lattice sum of absolute differences.
All ranks, including zero, and arbitrary real coefficients are included.
The H5 application transfers the proved discrete normalized regular-cut
approximation with every displayed scale, regularity and constant intact.
This is not compactness: the finite region may still vary with scale.
No intrinsic raw-point instances, true/ideal cell equality, classification
or Naor--Young endpoint is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open MeasureTheory
open scoped BigOperators
namespace RicciVerification.HeisenbergFiniteRegionLift
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergTileLift HeisenbergScaledTileLift

/-- Actual finite truncation; support need not equal S. -/
def regionCoefficients {m : ℕ} (S : Finset (Lattice.Point m))
    (F : Lattice.Point m → ℝ) : Lattice.Point m →₀ ℝ :=
  Finsupp.onFinset S (fun q => if q∈S then F q else 0) (by
    intro q hq
    by_contra hn
    simp [hn] at hq)

theorem regionCoefficients_apply {m : ℕ} (S : Finset (Lattice.Point m))
    (F : Lattice.Point m → ℝ) (q : Lattice.Point m) :
    regionCoefficients S F q=if q∈S then F q else 0 := rfl

theorem regionCoefficients_support_subset {m : ℕ} (S : Finset (Lattice.Point m))
    (F : Lattice.Point m → ℝ) : (regionCoefficients S F).support⊆S := by
  intro q hq
  have hh := Finsupp.mem_support_iff.mp hq
  by_contra hn
  simp only [regionCoefficients_apply,if_neg hn] at hh
  exact hh rfl

theorem regionCoefficients_sum_abs {m : ℕ} (S : Finset (Lattice.Point m))
    (F : Lattice.Point m → ℝ) :
    (∑q∈(regionCoefficients S F).support,|regionCoefficients S F q|)=
      ∑q∈S,|F q| := by
  calc
    _=∑q∈S,|regionCoefficients S F q| := by
      apply Finset.sum_subset (regionCoefficients_support_subset S F)
      intro q _ hq
      rw [Finsupp.notMem_support_iff.mp hq,abs_zero]
    _=_ := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [regionCoefficients_apply,if_pos hq]

def scaledRegionLift {m : ℕ} (r : ℝ) (S : Finset (Lattice.Point m))
    (F : Lattice.Point m → ℝ) : CoordinateSpace m → ℝ :=
  scaledTileLift r (regionCoefficients S F)

theorem scaledRegionLift_apply {m : ℕ} (r : ℝ) (S : Finset (Lattice.Point m))
    (F : Lattice.Point m → ℝ) (x : CoordinateSpace m) :
    scaledRegionLift r S F x=
      if coordinateTileIndex (coordinateDilation r x)∈S then
        F (coordinateTileIndex (coordinateDilation r x)) else 0 := rfl

theorem scaledRegionLift_sub {m : ℕ} (r : ℝ) (S : Finset (Lattice.Point m))
    (F G : Lattice.Point m → ℝ) :
    scaledRegionLift r S (fun q => F q-G q)=
      (fun x => scaledRegionLift r S F x-scaledRegionLift r S G x) := by
  funext x
  by_cases hx : coordinateTileIndex (coordinateDilation r x)∈S <;>
    simp only [scaledRegionLift_apply,hx,if_true,if_false,sub_zero]

theorem measurable_scaledRegionLift {m : ℕ} {r : ℝ} (hr : 0<r)
    (S : Finset (Lattice.Point m)) (F : Lattice.Point m → ℝ) :
    Measurable (scaledRegionLift r S F) :=
  measurable_scaledTileLift hr (regionCoefficients S F)

theorem integrable_scaledRegionLift {m : ℕ} {r : ℝ} (hr : 0<r)
    (S : Finset (Lattice.Point m)) (F : Lattice.Point m → ℝ) :
    Integrable (scaledRegionLift r S F) (volume : Measure (CoordinateSpace m)) :=
  integrable_scaledTileLift hr (regionCoefficients S F)

theorem integrable_norm_scaledRegionLift {m : ℕ} {r : ℝ} (hr : 0<r)
    (S : Finset (Lattice.Point m)) (F : Lattice.Point m → ℝ) :
    Integrable (fun x => ‖scaledRegionLift r S F x‖)
      (volume : Measure (CoordinateSpace m)) :=
  integrable_norm_scaledTileLift hr (regionCoefficients S F)

theorem integral_norm_scaledRegionLift {m : ℕ} {r : ℝ} (hr : 0<r)
    (S : Finset (Lattice.Point m)) (F : Lattice.Point m → ℝ) :
    (∫x : CoordinateSpace m,‖scaledRegionLift r S F x‖ ∂volume)=
      (r^(2*m+2))⁻¹*(∑q∈S,|F q|) := by
  rw [scaledRegionLift,integral_norm_scaledTileLift hr,regionCoefficients_sum_abs]

theorem integral_norm_sub_scaledRegionLift {m : ℕ} {r : ℝ} (hr : 0<r)
    (S : Finset (Lattice.Point m)) (F G : Lattice.Point m → ℝ) :
    (∫x : CoordinateSpace m,‖scaledRegionLift r S F x-scaledRegionLift r S G x‖ ∂volume)=
      (r^(2*m+2))⁻¹*(∑q∈S,|F q-G q|) := by
  calc
    _=(∫x : CoordinateSpace m,‖scaledRegionLift r S (fun q => F q-G q) x‖ ∂volume) :=
      integral_congr_ae (Filter.Eventually.of_forall (fun x =>
        congrArg (fun t : ℝ => ‖t‖) (congrFun (scaledRegionLift_sub r S F G) x).symm))
    _=_ := integral_norm_scaledRegionLift hr S (fun q => F q-G q)

theorem source_regular_coarseRegionLift_normalized
    {A : Finset (Lattice.Point 2)} {B N k r : ℕ}
    (hreg : L1Perimeter.SourceRegularThrough A B N) (hk : 1≤k) (hr : 1≤r)
    (hkr : k≤r) (hN : 57*r≤N) (a : Lattice.Point 2) :
    (∫x : CoordinateSpace 2,
      ‖scaledRegionLift (r : ℝ) (L1Perimeter.leftWordBall a r) (L1Perimeter.cutIndicator A) x-
        scaledRegionLift (r : ℝ) (L1Perimeter.leftWordBall a r)
          (L1Perimeter.coarseApproximation (L1Perimeter.cutIndicator A) k) x‖ ∂volume)≤
      (3^5*28^7 : ℝ)*(Lattice.coarsePackingConstant 42 : ℝ)*(B : ℝ)^5*57^5*
        ((k : ℝ)/(r : ℝ)) := by
  have hrR : (0 : ℝ)<r := by exact_mod_cast (show 0<r by omega)
  rw [integral_norm_sub_scaledRegionLift hrR]
  calc
    _=(∑q∈L1Perimeter.leftWordBall a r,
        ‖L1Perimeter.cutIndicator A q-
          L1Perimeter.coarseApproximation (L1Perimeter.cutIndicator A) k q‖)/(r : ℝ)^6 := by
      simp only [Real.norm_eq_abs,div_eq_mul_inv]
      ring
    _≤_ := L1Perimeter.source_regular_coarseApproximation_normalized hreg hk hr hkr hN a

end
end RicciVerification.HeisenbergFiniteRegionLift

#print axioms RicciVerification.HeisenbergFiniteRegionLift.regionCoefficients
#print axioms RicciVerification.HeisenbergFiniteRegionLift.regionCoefficients_apply
#print axioms RicciVerification.HeisenbergFiniteRegionLift.regionCoefficients_support_subset
#print axioms RicciVerification.HeisenbergFiniteRegionLift.regionCoefficients_sum_abs
#print axioms RicciVerification.HeisenbergFiniteRegionLift.scaledRegionLift
#print axioms RicciVerification.HeisenbergFiniteRegionLift.scaledRegionLift_apply
#print axioms RicciVerification.HeisenbergFiniteRegionLift.scaledRegionLift_sub
#print axioms RicciVerification.HeisenbergFiniteRegionLift.measurable_scaledRegionLift
#print axioms RicciVerification.HeisenbergFiniteRegionLift.integrable_scaledRegionLift
#print axioms RicciVerification.HeisenbergFiniteRegionLift.integrable_norm_scaledRegionLift
#print axioms RicciVerification.HeisenbergFiniteRegionLift.integral_norm_scaledRegionLift
#print axioms RicciVerification.HeisenbergFiniteRegionLift.integral_norm_sub_scaledRegionLift
#print axioms RicciVerification.HeisenbergFiniteRegionLift.source_regular_coarseRegionLift_normalized
