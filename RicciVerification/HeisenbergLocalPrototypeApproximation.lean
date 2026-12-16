module

public import RicciVerification.HeisenbergQuantizedCoarseProfiles
public import RicciVerification.HeisenbergCoordinateBoxApproximation
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Quantitative local approximation by an actual finite alphabet profile.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream tile lifting, coarse means, quantization and
common-ambient prototype planning and is excluded from independent
complete-body reviews of this implementation. The author ran no Lean,
SSH, native checks, logs or Comparator.

The mean profile is identified with the ACTUAL coarseProfile using actual
LEFT cell means at integerDilate k q. The local cut-to-mean supplier and
the global mean-to-ideal error are combined by the real norm triangle.
The latter global error restricts to the coordinate box by nonnegativity
and actual integrability, with no additional finite-volume premise.
Every regularity, scale, label and resolution hypothesis is retained.

The finite family consists of entire scale-dependent alphabet profiles;
it is selected from D and n before any cut, scale or scale sequence.
Membership uses the actually constructed cut code, without an assertion
that arbitrary data attain every enumerated profile. Resolution n=0
is allowed for the family statements, while all approximation estimates
require n>=1. Natural H=0 is included. This is a local quantitative
approximation, not compactness, convergence, phase classification, a corona
construction or the Naor--Young endpoint.

Canonical real Bochner integration, restriction monotonicity, finite
subtype cardinality and norm triangles retain the pinned Mathlib/Lean
contributors' original Apache2 attribution, including Zhouhang Zhou,
Yury Kudryashov, Johannes Holzl, Mario Carneiro and Remy Degenne through
the owned suppliers. The actual cut/localization and quantization inputs
retain their separately recorded owned-source provenance. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace RicciVerification.HeisenbergLocalPrototypeApproximation
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergCoarseTileIndex HeisenbergCoordinateBoxApproximation
open HeisenbergQuantizedCoarseProfiles HeisenbergFiniteTileModels
open L1Perimeter Lattice

theorem cutMeanCoarseProfile_eq_coarseProfile {k : ℕ} (hk : 1≤k)
    {r : ℝ} (hr : 0<r) (A : Finset (Point 2)) (D : ℕ) :
    cutMeanCoarseProfile A D r k=
      coarseProfile r k (coarseProfileLabels D)
        (fun q => coarseCellMean (cutIndicator A) (integerDilate (k : ℤ) q) k) := by
  unfold cutMeanCoarseProfile cutMeanCoefficients
  exact (coarseProfile_eq_actualFiniteCoarseModel hk hr (coarseProfileLabels D)
      (fun q => coarseCellMean (cutIndicator A) (integerDilate (k : ℤ) q) k)).symm

/-- Restrict the proved global error by nonnegativity and integrability. -/
theorem coordinate_box_mean_ideal_error {r : ℝ} (hr : 0<r)
    (H : ℕ) (A : Finset (Point 2)) (D : ℕ) {k n : ℕ}
    (hk : 1≤k) (hn : 1≤n) :
    (∫x in coordinateBox 2 H,
      ‖cutMeanCoarseProfile A D r k x-cutIdealCoarseProfile A D r k n hk x‖ ∂volume)≤
        ((coarseProfileLabels D).card : ℝ)*(k : ℝ)^6/(r^6*(n : ℝ))+
          ((coarseProfileLabels D).card : ℝ)*(4*(k : ℝ)^5/r^6) := by
  have hgi :
      Integrable (fun x : CoordinateSpace 2 =>
        ‖cutMeanCoarseProfile A D r k x-cutIdealCoarseProfile A D r k n hk x‖)
        (volume : Measure (CoordinateSpace 2)) :=
    ((integrable_cutMeanCoarseProfile hr A D k).sub
      (integrable_cutIdealCoarseProfile hr A D k n hk)).norm
  calc
    _≤(∫x : CoordinateSpace 2,
      ‖cutMeanCoarseProfile A D r k x-cutIdealCoarseProfile A D r k n hk x‖ ∂volume) :=
      setIntegral_le_integral hgi
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    _≤_ := integral_norm_cutMean_sub_ideal_le hr A D hk hn

theorem coordinate_box_cut_ideal_error {A : Finset (Point 2)}
    {B N k r D n : ℕ} (H : ℕ) (hreg : SourceRegularThrough A B N)
    (hk : 1≤k) (hr : 1≤r) (hkr : k≤r) (hn : 1≤n)
    (hN : (14*(H+4)+56)*r≤N) (hD : 14*(H+4)*r≤D*k) :
    (∫x in coordinateBox 2 H,
      ‖scaledCutFunction (r : ℝ) A x-
        cutIdealCoarseProfile A D (r : ℝ) k n hk x‖ ∂volume)≤
      (3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(B : ℝ)^5*
        ((14*(H+4)+56 : ℕ) : ℝ)^5*((k : ℝ)/(r : ℝ))+
      ((coarseProfileLabels D).card : ℝ)*(k : ℝ)^6/
        ((r : ℝ)^6*(n : ℝ))+
      ((coarseProfileLabels D).card : ℝ)*(4*(k : ℝ)^5/(r : ℝ)^6) := by
  have hrR : (0 : ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hc := integrable_scaledCutFunction hrR A
  have hm := integrable_cutMeanCoarseProfile hrR A D k
  have hi := integrable_cutIdealCoarseProfile hrR A D k n hk
  have hCM :
      Integrable (fun x : CoordinateSpace 2 =>
        ‖scaledCutFunction (r : ℝ) A x-cutMeanCoarseProfile A D (r : ℝ) k x‖)
        (volume : Measure (CoordinateSpace 2)) := (hc.sub hm).norm
  have hMI :
      Integrable (fun x : CoordinateSpace 2 =>
        ‖cutMeanCoarseProfile A D (r : ℝ) k x-
          cutIdealCoarseProfile A D (r : ℝ) k n hk x‖)
        (volume : Measure (CoordinateSpace 2)) := (hm.sub hi).norm
  have hCI :
      Integrable (fun x : CoordinateSpace 2 =>
        ‖scaledCutFunction (r : ℝ) A x-
          cutIdealCoarseProfile A D (r : ℝ) k n hk x‖)
        (volume : Measure (CoordinateSpace 2)) := (hc.sub hi).norm
  have hlocal :
      (∫x in coordinateBox 2 H,
        ‖scaledCutFunction (r : ℝ) A x-cutMeanCoarseProfile A D (r : ℝ) k x‖ ∂volume)≤
        (3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(B : ℝ)^5*
          ((14*(H+4)+56 : ℕ) : ℝ)^5*((k : ℝ)/(r : ℝ)) := by
    rw [cutMeanCoarseProfile_eq_coarseProfile hk hrR A D]
    exact coordinate_box_cut_mean_error H hreg hk hr hkr hN hD
  calc
    _≤(∫x in coordinateBox 2 H,
      ‖scaledCutFunction (r : ℝ) A x-cutMeanCoarseProfile A D (r : ℝ) k x‖+
        ‖cutMeanCoarseProfile A D (r : ℝ) k x-
          cutIdealCoarseProfile A D (r : ℝ) k n hk x‖ ∂volume) :=
      integral_mono hCI.integrableOn (hCM.integrableOn.add hMI.integrableOn)
        (fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _=(∫x in coordinateBox 2 H,
        ‖scaledCutFunction (r : ℝ) A x-cutMeanCoarseProfile A D (r : ℝ) k x‖ ∂volume)+
      (∫x in coordinateBox 2 H,
        ‖cutMeanCoarseProfile A D (r : ℝ) k x-
          cutIdealCoarseProfile A D (r : ℝ) k n hk x‖ ∂volume) :=
      integral_add hCM.integrableOn hMI.integrableOn
    _≤((3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(B : ℝ)^5*
          ((14*(H+4)+56 : ℕ) : ℝ)^5*((k : ℝ)/(r : ℝ)))+
        (((coarseProfileLabels D).card : ℝ)*(k : ℝ)^6/
          ((r : ℝ)^6*(n : ℝ))+
          ((coarseProfileLabels D).card : ℝ)*(4*(k : ℝ)^5/(r : ℝ)^6)) :=
      add_le_add hlocal (coordinate_box_mean_ideal_error hrR H A D hk hn)
    _=_ := by ring

/-- Membership is for the actual code's whole profile, before choosing r. -/
theorem cutCodeProfile_mem_alphabetTileProfiles (A : Finset (Point 2))
    (D k n : ℕ) (hk : 1≤k) :
    alphabetTileProfile (coarseProfileLabels D) n
      (cutCoarseLabelCode A D k n hk)∈
        alphabetTileProfiles (coarseProfileLabels D) n :=
  ⟨cutCoarseLabelCode A D k n hk,rfl⟩

theorem coarsePrototypeProfiles_finite (D n : ℕ) :
    (alphabetTileProfiles (coarseProfileLabels D) n).Finite :=
  alphabetTileProfiles_finite (coarseProfileLabels D) n

theorem coarsePrototypeProfiles_card_le (D n : ℕ) :
    Nat.card (alphabetTileProfiles (coarseProfileLabels D) n)≤
      (n+1)^(coarseProfileLabels D).card :=
  alphabetTileProfiles_card_le (coarseProfileLabels D) n

/-- The finite family is fixed by D,n before all cuts and scale evaluations. -/
theorem exists_finite_prototype_family (D n : ℕ) :
    ∃P : Set (ℝ→CoordinateSpace 2→ℝ),
      P.Finite ∧ Nat.card P≤(n+1)^(coarseProfileLabels D).card ∧
        ∀(A : Finset (Point 2)) (k : ℕ) (hk : 1≤k),
          ∃f∈P,∀r : ℝ,cutIdealCoarseProfile A D r k n hk=f ((k : ℝ)/r) := by
  refine ⟨alphabetTileProfiles (coarseProfileLabels D) n,
    coarsePrototypeProfiles_finite D n,coarsePrototypeProfiles_card_le D n,?_⟩
  intro A k hk
  refine ⟨alphabetTileProfile (coarseProfileLabels D) n
      (cutCoarseLabelCode A D k n hk),
    cutCodeProfile_mem_alphabetTileProfiles A D k n hk,?_⟩
  intro r
  rfl

end
end RicciVerification.HeisenbergLocalPrototypeApproximation

#print axioms RicciVerification.HeisenbergLocalPrototypeApproximation.cutMeanCoarseProfile_eq_coarseProfile
#print axioms RicciVerification.HeisenbergLocalPrototypeApproximation.coordinate_box_mean_ideal_error
#print axioms RicciVerification.HeisenbergLocalPrototypeApproximation.coordinate_box_cut_ideal_error
#print axioms RicciVerification.HeisenbergLocalPrototypeApproximation.cutCodeProfile_mem_alphabetTileProfiles
#print axioms RicciVerification.HeisenbergLocalPrototypeApproximation.coarsePrototypeProfiles_finite
#print axioms RicciVerification.HeisenbergLocalPrototypeApproximation.coarsePrototypeProfiles_card_le
#print axioms RicciVerification.HeisenbergLocalPrototypeApproximation.exists_finite_prototype_family