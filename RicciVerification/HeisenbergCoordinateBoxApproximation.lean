module

public import RicciVerification.HeisenbergCoordinateBoxes
public import RicciVerification.HeisenbergLocalCoarseError
public import RicciVerification.HeisenbergCoarseModelComparison
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Lean.Elab.Tactic.Omega

/-! An actual cut and its actual coarse means on one fixed coordinate box.
Primary GPT-6 assembly reuses the owned exact fine-tile lift, true coarse
partition, signed index localization, discrete regular-cut error and fixed
coordinate boxes. Canonical finite subtype sums, restricted AE membership,
Bochner congruence and set-integral monotonicity retain the original pinned
Mathlib authors' Apache2 attribution, including Johannes Holzl, Mario
Carneiro, Zhouhang Zhou, Yury Kudryashov and Remy Degenne.

The global cut function is constructed from the actual finite lattice cut.
The finite mean profile uses actual normalized LEFT coarse fillings. Its
identification with the actual finite coarse model is an exact identity,
with no IDEAL substitution. On the fixed H5 box, the proved localization
and finite-region error give the actual set-integral bound with every
regularity, scale, label and constant retained. Natural r,k are positive,
k<=r, (14*(H+4)+56)*r<=N and 14*(H+4)*r<=D*k. H=0 is allowed.
This establishes a local approximation, not compactness, convergence,
halfspace classification, a corona decomposition or the NY endpoint. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open Set MeasureTheory
open scoped BigOperators ENNReal
namespace RicciVerification.HeisenbergCoordinateBoxApproximation
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation HeisenbergTileLift
open HeisenbergFiniteRegionLift HeisenbergCoarseTileIndex HeisenbergCoordinateBoxes
open HeisenbergLocalCoarseError HeisenbergCoarseModelComparison
open RicciVerification.L1Perimeter

 def scaledCutFunction {m : ℕ} (r : ℝ) (A : Finset (Lattice.Point m)) :
    CoordinateSpace m→ℝ :=
  scaledRegionLift r A (fun _ => (1 : ℝ))

 theorem scaledCutFunction_apply {m : ℕ} (r : ℝ) (A : Finset (Lattice.Point m))
    (x : CoordinateSpace m) :
    scaledCutFunction r A x=cutIndicator A (coordinateTileIndex (coordinateDilation r x)) := rfl

 theorem measurable_scaledCutFunction {m : ℕ} {r : ℝ} (hr : 0<r)
    (A : Finset (Lattice.Point m)) : Measurable (scaledCutFunction r A) :=
  measurable_scaledRegionLift hr A (fun _ => (1 : ℝ))

 theorem integrable_scaledCutFunction {m : ℕ} {r : ℝ} (hr : 0<r)
    (A : Finset (Lattice.Point m)) :
    Integrable (scaledCutFunction r A) (volume : Measure (CoordinateSpace m)) :=
  integrable_scaledRegionLift hr A (fun _ => (1 : ℝ))

 theorem coarseProfile_eq_actualFiniteCoarseModel {m k : ℕ} (hk : 1≤k)
    {r : ℝ} (hr : 0<r) (Q : Finset (Lattice.Point m)) (c : Lattice.Point m→ℝ) :
    coarseProfile r k Q c=actualFiniteCoarseModel Q (fun q => c q.val) r k := by
  classical
  rw [coarseProfile_eq_sum hk hr]
  funext x
  unfold actualFiniteCoarseModel
  rw [Finset.sum_coe_sort Q (fun p : Lattice.Point m => c p*actualCoarseIndicator r k p x)]
  apply Finset.sum_congr rfl
  intro q _
  change (actualCoarseTile r k q).indicator (fun _ : CoordinateSpace m => c q) x=
    c q*(actualCoarseTile r k q).indicator (fun _ : CoordinateSpace m => (1 : ℝ)) x
  by_cases hx : x∈actualCoarseTile r k q
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,mul_one]
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,mul_zero]

 theorem integrable_coarseProfile {m k : ℕ} (hk : 1≤k) {r : ℝ} (hr : 0<r)
    (Q : Finset (Lattice.Point m)) (c : Lattice.Point m→ℝ) :
    Integrable (coarseProfile r k Q c) (volume : Measure (CoordinateSpace m)) := by
  rw [coarseProfile_eq_actualFiniteCoarseModel hk hr]
  exact integrable_actualFiniteCoarseModel hr k Q (fun q => c q.val)

 theorem coordinate_box_cut_mean_error {A : Finset (Lattice.Point 2)}
    {B N k r D : ℕ} (H : ℕ) (hreg : SourceRegularThrough A B N)
    (hk : 1≤k) (hr : 1≤r) (hkr : k≤r)
    (hN : (14*(H+4)+56)*r≤N) (hD : 14*(H+4)*r≤D*k) :
    (∫x in coordinateBox 2 H,
      ‖scaledCutFunction (r : ℝ) A x-
        coarseProfile (r : ℝ) k (integerBox 2 (D+14))
          (fun q => coarseCellMean (cutIndicator A) (Lattice.integerDilate (k : ℤ) q) k) x‖ ∂volume)≤
      (3^5*28^7 : ℝ)*(Lattice.coarsePackingConstant 42 : ℝ)*(B : ℝ)^5*
        ((14*(H+4)+56 : ℕ) : ℝ)^5*((k : ℝ)/(r : ℝ)) := by
  have hrR : (0 : ℝ)<r := by exact_mod_cast (show 0<r by omega)
  let S := leftWordBall (1 : Lattice.Point 2) (14*(H+4)*r)
  let F := coarseApproximation (cutIndicator A) k
  have heq :
      (fun x : CoordinateSpace 2 => ‖scaledCutFunction (r : ℝ) A x-
        coarseProfile (r : ℝ) k (integerBox 2 (D+14))
          (fun q => coarseCellMean (cutIndicator A) (Lattice.integerDilate (k : ℤ) q) k) x‖)
      =ᵐ[(volume : Measure (CoordinateSpace 2)).restrict (coordinateBox 2 H)]
      (fun x : CoordinateSpace 2 =>
        ‖scaledRegionLift (r : ℝ) S (cutIndicator A) x-scaledRegionLift (r : ℝ) S F x‖) := by
    filter_upwards [ae_restrict_mem (measurableSet_coordinateBox 2 H)] with x hx
    obtain ⟨hxx,hxy,hxz⟩ := (mem_coordinateBox x).mp hx
    have hcut := coordinate_box_scaledRegionLift_eq hr H (cutIndicator A) x hxx hxy hxz
    have hmean := coordinate_box_scaledRegionLift_coarse_eq_profile hr hk H hD
      (cutIndicator A) x hxx hxy hxz
    rw [scaledCutFunction_apply,←hcut,←hmean]
  have hgi : Integrable
      (fun x : CoordinateSpace 2 =>
        ‖scaledRegionLift (r : ℝ) S (cutIndicator A) x-scaledRegionLift (r : ℝ) S F x‖)
      (volume : Measure (CoordinateSpace 2)) :=
    ((integrable_scaledRegionLift hrR S (cutIndicator A)).sub
      (integrable_scaledRegionLift hrR S F)).norm
  calc
    _=(∫x in coordinateBox 2 H,
      ‖scaledRegionLift (r : ℝ) S (cutIndicator A) x-scaledRegionLift (r : ℝ) S F x‖ ∂volume) :=
        integral_congr_ae heq
    _≤(∫x : CoordinateSpace 2,
      ‖scaledRegionLift (r : ℝ) S (cutIndicator A) x-scaledRegionLift (r : ℝ) S F x‖ ∂volume) :=
        setIntegral_le_integral hgi (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    _≤_ := source_regular_coordinate_box_region_error H hreg hk hr hkr hN

end
end RicciVerification.HeisenbergCoordinateBoxApproximation

#print axioms RicciVerification.HeisenbergCoordinateBoxApproximation.scaledCutFunction
#print axioms RicciVerification.HeisenbergCoordinateBoxApproximation.scaledCutFunction_apply
#print axioms RicciVerification.HeisenbergCoordinateBoxApproximation.measurable_scaledCutFunction
#print axioms RicciVerification.HeisenbergCoordinateBoxApproximation.integrable_scaledCutFunction
#print axioms RicciVerification.HeisenbergCoordinateBoxApproximation.coarseProfile_eq_actualFiniteCoarseModel
#print axioms RicciVerification.HeisenbergCoordinateBoxApproximation.integrable_coarseProfile
#print axioms RicciVerification.HeisenbergCoordinateBoxApproximation.coordinate_box_cut_mean_error
