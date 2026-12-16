module

public import RicciVerification.HeisenbergCoarseModelComparison
public import RicciVerification.L1CoarseLabels
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual quantized H5 coarse profiles and their ideal finite-tile comparison.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream finite-cell averages, quantization, actual tile
fillings and common-ambient model planning and is excluded from independent
complete-body reviews of this implementation. The author ran no Lean, SSH,
native checks, logs or Comparator.

The finite labels Q=integerBox 2 (D+14) are fixed before scales, cuts or
subsequent sequences. Coefficients are the ACTUAL cut-cell means at the
LEFT centers integerDilate k q and the ACTUAL cutCoarseLabelCode followed
by unitMeanDecode. The decoder is bounded by one even at n=0; the
quantization error requires n>=1. A finite-sum norm triangle proves a
coefficient perturbation estimate, using the actual cell volume k^6/r^6.
No disjointness is assumed in this estimate. The separately checked
actual-versus-ideal filling comparison pays the error Q.card*4*k^5/r^6.

Finite sums, norms, indicators, ENNReal conversion and real Bochner
integration retain the original pinned Lean/Mathlib contributors'
Apache2 attribution, including Zhouhang Zhou, Yury Kudryashov,
Sebastien Gouezel and Remy Degenne through the owned suppliers. The actual
mean, floor code and label interfaces retain their separately credited
owned-source provenance. There is no arbitrary-code attainment claim,
true/ideal cell equality, compactness, classification or Naor--Young
endpoint, and no dependency on CoordinateBoxApproximation. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open Set MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace RicciVerification.HeisenbergQuantizedCoarseProfiles
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoarseModelComparison
open HeisenbergFiniteTileModels L1Perimeter Lattice

/-- A fixed signed label set, independent of the cut, scale and resolution. -/
def coarseProfileLabels (D : ℕ) : Finset (Point 2) :=
  integerBox 2 (D+14)

def cutMeanCoefficients (A : Finset (Point 2)) (D k : ℕ) :
    coarseProfileLabels D→ℝ := fun q =>
  coarseCellMean (cutIndicator A) (integerDilate (k : ℤ) q.val) k

def cutDecodedCoefficients (A : Finset (Point 2)) (D k n : ℕ)
    (hk : 1≤k) : coarseProfileLabels D→ℝ := fun q =>
  unitMeanDecode n (cutCoarseLabelCode A D k n hk q)

def cutMeanCoarseProfile (A : Finset (Point 2)) (D : ℕ) (r : ℝ) (k : ℕ) :
    CoordinateSpace 2→ℝ :=
  actualFiniteCoarseModel (coarseProfileLabels D) (cutMeanCoefficients A D k) r k

def cutDecodedCoarseProfile (A : Finset (Point 2)) (D : ℕ) (r : ℝ)
    (k n : ℕ) (hk : 1≤k) : CoordinateSpace 2→ℝ :=
  actualFiniteCoarseModel (coarseProfileLabels D)
    (cutDecodedCoefficients A D k n hk) r k

/-- This is exactly the owned alphabet profile evaluated at k/r. -/
def cutIdealCoarseProfile (A : Finset (Point 2)) (D : ℕ) (r : ℝ)
    (k n : ℕ) (hk : 1≤k) : CoordinateSpace 2→ℝ :=
  alphabetTileProfile (coarseProfileLabels D) n
    (cutCoarseLabelCode A D k n hk) ((k : ℝ)/r)

theorem unitMeanDecode_mem_unitInterval (n : ℕ) (i : Fin (n+1)) :
    0≤unitMeanDecode n i ∧ unitMeanDecode n i≤1 := by
  by_cases hn : n=0
  · subst n
    norm_num [unitMeanDecode]
  · have hnR : (0 : ℝ)<n := by
      exact_mod_cast (show 0<n by omega)
    have hiN : i.val≤n := by omega
    have hiR : (i.val : ℝ)≤(n : ℝ) := by exact_mod_cast hiN
    unfold unitMeanDecode
    refine ⟨div_nonneg (Nat.cast_nonneg _) hnR.le,?_⟩
    apply (div_le_iff₀ hnR).mpr
    simpa only [one_mul] using hiR

theorem unitMeanDecode_abs_le_one (n : ℕ) (i : Fin (n+1)) :
    |unitMeanDecode n i|≤1 := by
  have h := unitMeanDecode_mem_unitInterval n i
  rw [abs_of_nonneg h.1]
  exact h.2

theorem cutMeanCoefficients_mem_unitInterval (A : Finset (Point 2))
    (D : ℕ) {k : ℕ} (hk : 1≤k) (q : coarseProfileLabels D) :
    0≤cutMeanCoefficients A D k q ∧ cutMeanCoefficients A D k q≤1 :=
  cutCoarseMean_unit A (integerDilate (k : ℤ) q.val) hk

theorem cutDecodedCoefficients_abs_le_one (A : Finset (Point 2))
    (D k n : ℕ) (hk : 1≤k) (q : coarseProfileLabels D) :
    |cutDecodedCoefficients A D k n hk q|≤1 :=
  unitMeanDecode_abs_le_one n (cutCoarseLabelCode A D k n hk q)

theorem cutMeanCoefficients_quantization_error (A : Finset (Point 2))
    (D : ℕ) {k n : ℕ} (hk : 1≤k) (hn : 1≤n)
    (q : coarseProfileLabels D) :
    ‖cutMeanCoefficients A D k q-cutDecodedCoefficients A D k n hk q‖≤
      1/(n : ℝ) := by
  exact unitMeanCode_error n hn
    (coarseCellMean (cutIndicator A) (integerDilate (k : ℤ) q.val) k)
    (cutCoarseMean_unit A (integerDilate (k : ℤ) q.val) hk)

/-- Exact integral of the actual normalized cell indicator, in every rank. -/
theorem integral_norm_actualCoarseIndicator_eq {m : ℕ} {r : ℝ}
    (hr : 0<r) (k : ℕ) (q : Point m) :
    (∫x : CoordinateSpace m,‖actualCoarseIndicator r k q x‖ ∂volume)=
      (k : ℝ)^(2*m+2)/r^(2*m+2) := by
  have he (x : CoordinateSpace m) :
      ‖actualCoarseIndicator r k q x‖=
        (actualCoarseTile r k q).indicator
          (fun _ : CoordinateSpace m => (1 : ℝ)) x := by
    classical
    by_cases hx : x∈actualCoarseTile r k q <;>
      simp [actualCoarseIndicator,hx]
  calc
    _=(∫x : CoordinateSpace m,(actualCoarseTile r k q).indicator
        (fun _ : CoordinateSpace m => (1 : ℝ)) x ∂volume) :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _=((volume : Measure (CoordinateSpace m)) (actualCoarseTile r k q)).toReal := by
      rw [integral_indicator_const (1 : ℝ) (measurableSet_actualCoarseTile hr k q)]
      change ((volume : Measure (CoordinateSpace m))
        (actualCoarseTile r k q)).toReal • (1 : ℝ)=_
      rw [smul_eq_mul,mul_one]
    _=_ := by
      rw [actualCoarseTile_volume hr]
      simp only [ENNReal.toReal_div,ENNReal.toReal_pow,
        ENNReal.toReal_natCast,ENNReal.toReal_ofReal hr.le]

/-- Coefficient changes use only the finite-sum norm triangle. -/
theorem actualFiniteCoarseModel_coeff_norm_sub_le {m : ℕ}
    (Q : Finset (Point m)) (c d : Q→ℝ) (r : ℝ) (k : ℕ)
    (x : CoordinateSpace m) :
    ‖actualFiniteCoarseModel Q c r k x-actualFiniteCoarseModel Q d r k x‖≤
      ∑q : Q,|c q-d q| * ‖actualCoarseIndicator r k q.val x‖ := by
  unfold actualFiniteCoarseModel
  rw [←Finset.sum_sub_distrib]
  calc
    _≤∑q : Q,‖c q*actualCoarseIndicator r k q.val x-
        d q*actualCoarseIndicator r k q.val x‖ := norm_sum_le _ _
    _=_ := by
      apply Finset.sum_congr rfl
      intro q _
      rw [←sub_mul,norm_mul,Real.norm_eq_abs]

theorem integral_norm_actualFiniteCoarseModel_coeff_sub_le_sum {m : ℕ}
    {r : ℝ} (hr : 0<r) (k : ℕ) (Q : Finset (Point m)) (c d : Q→ℝ) :
    (∫x : CoordinateSpace m,
      ‖actualFiniteCoarseModel Q c r k x-actualFiniteCoarseModel Q d r k x‖ ∂volume)≤
      ∑q : Q,|c q-d q| * (∫x : CoordinateSpace m,
        ‖actualCoarseIndicator r k q.val x‖ ∂volume) := by
  have hleft :
      Integrable (fun x : CoordinateSpace m =>
        ‖actualFiniteCoarseModel Q c r k x-actualFiniteCoarseModel Q d r k x‖)
        (volume : Measure (CoordinateSpace m)) :=
    ((integrable_actualFiniteCoarseModel hr k Q c).sub
      (integrable_actualFiniteCoarseModel hr k Q d)).norm
  have hi (q : Q) :
      Integrable (fun x : CoordinateSpace m =>
        |c q-d q| * ‖actualCoarseIndicator r k q.val x‖)
        (volume : Measure (CoordinateSpace m)) :=
    (integrable_actualCoarseIndicator hr k q.val).norm.const_mul |c q-d q|
  have hright :
      Integrable (fun x : CoordinateSpace m =>
        ∑q : Q,|c q-d q| * ‖actualCoarseIndicator r k q.val x‖)
        (volume : Measure (CoordinateSpace m)) :=
    integrable_finsetSum (Finset.univ : Finset Q) (fun q _ => hi q)
  calc
    _≤(∫x : CoordinateSpace m,
      ∑q : Q,|c q-d q| * ‖actualCoarseIndicator r k q.val x‖ ∂volume) :=
      integral_mono hleft hright
        (fun x => actualFiniteCoarseModel_coeff_norm_sub_le Q c d r k x)
    _=_ := by
      rw [integral_finsetSum (Finset.univ : Finset Q) (fun q _ => hi q)]
      simp only [integral_const_mul]

theorem integral_norm_actualFiniteCoarseModel_coeff_sub_le {m : ℕ}
    {r : ℝ} (hr : 0<r) (k : ℕ) (Q : Finset (Point m)) (c d : Q→ℝ)
    (ε : ℝ) (hε : ∀q : Q,|c q-d q|≤ε) :
    (∫x : CoordinateSpace m,
      ‖actualFiniteCoarseModel Q c r k x-actualFiniteCoarseModel Q d r k x‖ ∂volume)≤
        (Q.card : ℝ)*ε*((k : ℝ)^(2*m+2)/r^(2*m+2)) := by
  calc
    _≤∑q : Q,|c q-d q| * (∫x : CoordinateSpace m,
        ‖actualCoarseIndicator r k q.val x‖ ∂volume) :=
      integral_norm_actualFiniteCoarseModel_coeff_sub_le_sum hr k Q c d
    _≤∑_q : Q,ε*((k : ℝ)^(2*m+2)/r^(2*m+2)) := by
      apply Finset.sum_le_sum
      intro q _
      rw [integral_norm_actualCoarseIndicator_eq hr]
      exact mul_le_mul_of_nonneg_right (hε q)
        (div_nonneg (pow_nonneg (Nat.cast_nonneg k) _) (pow_nonneg hr.le _))
    _=_ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      ring

theorem integrable_cutMeanCoarseProfile {r : ℝ} (hr : 0<r)
    (A : Finset (Point 2)) (D k : ℕ) :
    Integrable (cutMeanCoarseProfile A D r k)
      (volume : Measure (CoordinateSpace 2)) :=
  integrable_actualFiniteCoarseModel hr k (coarseProfileLabels D)
    (cutMeanCoefficients A D k)

theorem integrable_cutDecodedCoarseProfile {r : ℝ} (hr : 0<r)
    (A : Finset (Point 2)) (D k n : ℕ) (hk : 1≤k) :
    Integrable (cutDecodedCoarseProfile A D r k n hk)
      (volume : Measure (CoordinateSpace 2)) :=
  integrable_actualFiniteCoarseModel hr k (coarseProfileLabels D)
    (cutDecodedCoefficients A D k n hk)

theorem integrable_cutIdealCoarseProfile {r : ℝ} (hr : 0<r)
    (A : Finset (Point 2)) (D k n : ℕ) (hk : 1≤k) :
    Integrable (cutIdealCoarseProfile A D r k n hk)
      (volume : Measure (CoordinateSpace 2)) := by
  have hkR : (0 : ℝ)<k := by exact_mod_cast (show 0<k by omega)
  exact integrable_alphabetTileProfile (div_pos hkR hr) (coarseProfileLabels D) n
    (cutCoarseLabelCode A D k n hk)

/-- Global conservative quantization error; no disjointness is used. -/
theorem integral_norm_cutMean_sub_decoded_le {r : ℝ} (hr : 0<r)
    (A : Finset (Point 2)) (D : ℕ) {k n : ℕ}
    (hk : 1≤k) (hn : 1≤n) :
    (∫x : CoordinateSpace 2,
      ‖cutMeanCoarseProfile A D r k x-cutDecodedCoarseProfile A D r k n hk x‖ ∂volume)≤
        ((coarseProfileLabels D).card : ℝ)*(k : ℝ)^6/(r^6*(n : ℝ)) := by
  have hε (q : coarseProfileLabels D) :
      |cutMeanCoefficients A D k q-cutDecodedCoefficients A D k n hk q|≤1/(n : ℝ) := by
    simpa only [Real.norm_eq_abs] using
      cutMeanCoefficients_quantization_error A D hk hn q
  calc
    _≤((coarseProfileLabels D).card : ℝ)*(1/(n : ℝ))*
        ((k : ℝ)^(2*2+2)/r^(2*2+2)) :=
      integral_norm_actualFiniteCoarseModel_coeff_sub_le hr k
        (coarseProfileLabels D) (cutMeanCoefficients A D k)
        (cutDecodedCoefficients A D k n hk) (1/(n : ℝ)) hε
    _=_ := by norm_num <;> ring

/-- The second error is precisely the owned actual/ideal boundary estimate. -/
theorem integral_norm_cutDecoded_sub_ideal_le {r : ℝ} (hr : 0<r)
    (A : Finset (Point 2)) (D k n : ℕ) (hk : 1≤k) :
    (∫x : CoordinateSpace 2,
      ‖cutDecodedCoarseProfile A D r k n hk x-
        cutIdealCoarseProfile A D r k n hk x‖ ∂volume)≤
        ((coarseProfileLabels D).card : ℝ)*(4*(k : ℝ)^5/r^6) := by
  change (∫x : CoordinateSpace 2,
    ‖actualFiniteCoarseModel (coarseProfileLabels D) (cutDecodedCoefficients A D k n hk) r k x-
      finiteTileModel (coarseProfileLabels D) (cutDecodedCoefficients A D k n hk)
        ((k : ℝ)/r) x‖ ∂volume)≤_
  exact integral_norm_actualFiniteCoarseModel_H5_sub_le hk hr
    (coarseProfileLabels D) (cutDecodedCoefficients A D k n hk)
    (cutDecodedCoefficients_abs_le_one A D k n hk)

/-- Quantization and geometric boundary errors remain separate summands. -/
theorem integral_norm_cutMean_sub_ideal_le {r : ℝ} (hr : 0<r)
    (A : Finset (Point 2)) (D : ℕ) {k n : ℕ}
    (hk : 1≤k) (hn : 1≤n) :
    (∫x : CoordinateSpace 2,
      ‖cutMeanCoarseProfile A D r k x-cutIdealCoarseProfile A D r k n hk x‖ ∂volume)≤
        ((coarseProfileLabels D).card : ℝ)*(k : ℝ)^6/(r^6*(n : ℝ))+
          ((coarseProfileLabels D).card : ℝ)*(4*(k : ℝ)^5/r^6) := by
  have hm := integrable_cutMeanCoarseProfile hr A D k
  have hd := integrable_cutDecodedCoarseProfile hr A D k n hk
  have hi := integrable_cutIdealCoarseProfile hr A D k n hk
  calc
    _≤(∫x : CoordinateSpace 2,
      ‖cutMeanCoarseProfile A D r k x-cutDecodedCoarseProfile A D r k n hk x‖+
        ‖cutDecodedCoarseProfile A D r k n hk x-
          cutIdealCoarseProfile A D r k n hk x‖ ∂volume) :=
      integral_mono (hm.sub hi).norm ((hm.sub hd).norm.add (hd.sub hi).norm)
        (fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _=(∫x : CoordinateSpace 2,
        ‖cutMeanCoarseProfile A D r k x-cutDecodedCoarseProfile A D r k n hk x‖ ∂volume)+
      (∫x : CoordinateSpace 2,
        ‖cutDecodedCoarseProfile A D r k n hk x-
          cutIdealCoarseProfile A D r k n hk x‖ ∂volume) :=
      integral_add (hm.sub hd).norm (hd.sub hi).norm
    _≤_ := add_le_add (integral_norm_cutMean_sub_decoded_le hr A D hk hn)
      (integral_norm_cutDecoded_sub_ideal_le hr A D k n hk)

end
end RicciVerification.HeisenbergQuantizedCoarseProfiles

#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.coarseProfileLabels
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.cutMeanCoefficients
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.cutDecodedCoefficients
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.cutMeanCoarseProfile
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.cutDecodedCoarseProfile
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.cutIdealCoarseProfile
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.unitMeanDecode_mem_unitInterval
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.unitMeanDecode_abs_le_one
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.cutMeanCoefficients_mem_unitInterval
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.cutDecodedCoefficients_abs_le_one
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.cutMeanCoefficients_quantization_error
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.integral_norm_actualCoarseIndicator_eq
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.actualFiniteCoarseModel_coeff_norm_sub_le
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.integral_norm_actualFiniteCoarseModel_coeff_sub_le_sum
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.integral_norm_actualFiniteCoarseModel_coeff_sub_le
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.integrable_cutMeanCoarseProfile
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.integrable_cutDecodedCoarseProfile
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.integrable_cutIdealCoarseProfile
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.integral_norm_cutMean_sub_decoded_le
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.integral_norm_cutDecoded_sub_ideal_le
#print axioms RicciVerification.HeisenbergQuantizedCoarseProfiles.integral_norm_cutMean_sub_ideal_le