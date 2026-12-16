module

public import RicciVerification.HeisenbergLocalPrototypeApproximation
public import RicciVerification.HeisenbergCutL1Representation
public import RicciVerification.L1CoarseScaleChoice
public import RicciVerification.HeisenbergFiniteModelUniformity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual finite local-L1 approximation of regular cut sequences.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream scale selection, quantization, actual finite
profiles, local L1 representation and common-ambient approximation
planning and is excluded from independent complete-body reviews of this
implementation. The author ran no Lean, SSH, native checks, logs or Comparator.

The persistent errors are C(B,H)/M and Q.card/n. Here M>=1 is fixed first,
D=2*(14*(H+4))*M and Q=integerBox 2 (D+14) are then fixed, and n>=1 is fixed
after Q. The actual code is totalized by zero outside the eventual range
where k_j=r_j/M>=1. On that eventual range it is exactly the owned cut
code of A_j at the actual integer scale k_j. No arbitrary-code attainment,
selector continuity or cut convergence premise is used.

The owned boundary estimate tends to zero for fixed Q,M. The owned finite
alphabet uniformity controls the actual varying code as k_j/r_j -> 1/M.
The approximation proof uses the genuine local L1 quotient metric and
the actual coordinate-box cut approximation. All source regularity,
positive natural-radius, divergence and eventual scale-coverage hypotheses
are retained. The full finite family is selected using only B,H,epsilon
before the cut sequence, radii and regularity horizons are supplied.

Natural H=0 is included. This proves eventual approximation by a finite
set of actual LocalL1 objects; it does not assert compactness, a convergent
subsequence, phase classification, a corona construction or the NY endpoint.
Canonical filters, elementary inverse-natural limits, ordered arithmetic,
normed-space triangles and Bochner integration retain the pinned original
Mathlib/Lean attribution through the owned suppliers, including Sebastien
Gouezel, Johannes Holzl, Yury Kudryashov, Patrick Massot, Zhouhang Zhou and
Remy Degenne. Actual source geometry, cell means and finite-code suppliers
retain their separately recorded owned-source provenance. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace RicciVerification.HeisenbergFinitePrototypeApproximation
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergCoordinateBoxApproximation HeisenbergQuantizedCoarseProfiles
open HeisenbergLocalPrototypeApproximation HeisenbergCutL1Representation
open HeisenbergFiniteTileModels HeisenbergFiniteModelUniformity
open L1Perimeter Lattice L1CoarseScaleChoice

def regularBoxCoefficient (B H : ℕ) : ℝ :=
  (3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(B : ℝ)^5*
    ((14*(H+4)+56 : ℕ) : ℝ)^5

theorem regularBoxCoefficient_nonneg (B H : ℕ) :
    0≤regularBoxCoefficient B H := by
  unfold regularBoxCoefficient
  positivity

theorem natRadius_pos {r : ℕ} (hr : 1≤r) : (0 : ℝ)<(r : ℝ) := by
  exact_mod_cast (show 0<r by omega)

theorem reciprocal_scale_pos {M : ℕ} (hM : 1≤M) :
    (0 : ℝ)<1/(M : ℝ) :=
  one_div_pos.mpr (natRadius_pos hM)

/-- Fixed before any radius or cut is supplied. -/
def prototypeLabelRadius (H M : ℕ) : ℕ :=
  fixedLabelCoefficient (14*(H+4)) M

/-- Total code; only its eventually positive-scale branch is used geometrically. -/
def sequenceCutCode (A : ℕ→Finset (Point 2)) (r : ℕ→ℕ)
    (H M n j : ℕ) :
    coarseProfileLabels (prototypeLabelRadius H M)→Fin (n+1) := by
  classical
  exact if hk : 1≤coarseScale M (r j) then
    cutCoarseLabelCode (A j) (prototypeLabelRadius H M) (coarseScale M (r j)) n hk
  else fun _ => 0

theorem sequenceCutCode_eq (A : ℕ→Finset (Point 2)) (r : ℕ→ℕ)
    (H M n j : ℕ) (hk : 1≤coarseScale M (r j)) :
    sequenceCutCode A r H M n j=
      cutCoarseLabelCode (A j) (prototypeLabelRadius H M)
        (coarseScale M (r j)) n hk := by
  classical
  simp only [sequenceCutCode,dif_pos hk]

theorem quantization_mass_le_card_div {k r n : ℕ} (hr : 1≤r)
    (hkr : k≤r) (hn : 1≤n) (qcard : ℕ) :
    (qcard : ℝ)*(k : ℝ)^6/((r : ℝ)^6*(n : ℝ))≤
      (qcard : ℝ)/(n : ℝ) := by
  have hrR := natRadius_pos hr
  have hnR := natRadius_pos hn
  have hkrR : (k : ℝ)≤(r : ℝ) := by exact_mod_cast hkr
  have hp : (k : ℝ)^6≤(r : ℝ)^6 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) hkrR 6
  have hratio : (k : ℝ)^6/(r : ℝ)^6≤1 := by
    apply (div_le_iff₀ (pow_pos hrR 6)).mpr
    simpa only [one_mul] using hp
  calc
    _=((qcard : ℝ)/(n : ℝ))*((k : ℝ)^6/(r : ℝ)^6) := by ring
    _≤((qcard : ℝ)/(n : ℝ))*1 :=
      mul_le_mul_of_nonneg_left hratio (div_nonneg (Nat.cast_nonneg qcard) hnR.le)
    _=_ := mul_one _

/-- Single-cut estimate to the same actual code at the fixed reference scale. -/
theorem cut_distance_fixed_profile_le {A : Finset (Point 2)}
    {B N k r D n M : ℕ} (H : ℕ) (hreg : SourceRegularThrough A B N)
    (hk : 1≤k) (hr : 1≤r) (hkr : k≤r) (hn : 1≤n) (hM : 1≤M)
    (hratio : (k : ℝ)/(r : ℝ)≤1/(M : ℝ))
    (hN : (14*(H+4)+56)*r≤N) (hD : 14*(H+4)*r≤D*k) :
    dist (localCut H (r : ℝ) (natRadius_pos hr) A)
      (localPrototype H (coarseProfileLabels D) n (1/(M : ℝ))
        (reciprocal_scale_pos hM) (cutCoarseLabelCode A D k n hk))≤
      regularBoxCoefficient B H/(M : ℝ)+
        ((coarseProfileLabels D).card : ℝ)/(n : ℝ)+
        ((coarseProfileLabels D).card : ℝ)*4*(k : ℝ)^5/(r : ℝ)^6+
        (∫x : CoordinateSpace 2,
          ‖alphabetTileProfile (coarseProfileLabels D) n
              (cutCoarseLabelCode A D k n hk) ((k : ℝ)/(r : ℝ)) x-
            alphabetTileProfile (coarseProfileLabels D) n
              (cutCoarseLabelCode A D k n hk) (1/(M : ℝ)) x‖ ∂volume) := by
  have hrR := natRadius_pos hr
  have hkR := natRadius_pos hk
  have hs : 0<(k : ℝ)/(r : ℝ) := div_pos hkR hrR
  let code : coarseProfileLabels D→Fin (n+1) := cutCoarseLabelCode A D k n hk
  have hlocal :
      dist (localCut H (r : ℝ) (natRadius_pos hr) A)
        (localPrototype H (coarseProfileLabels D) n ((k : ℝ)/(r : ℝ)) hs code)≤
        regularBoxCoefficient B H*((k : ℝ)/(r : ℝ))+
          ((coarseProfileLabels D).card : ℝ)*(k : ℝ)^6/
            ((r : ℝ)^6*(n : ℝ))+
          ((coarseProfileLabels D).card : ℝ)*(4*(k : ℝ)^5/(r : ℝ)^6) := by
    rw [dist_localCut_localPrototype]
    simpa only [regularBoxCoefficient,cutIdealCoarseProfile,code] using
      coordinate_box_cut_ideal_error H hreg hk hr hkr hn hN hD
  have hprofile :
      dist (localPrototype H (coarseProfileLabels D) n ((k : ℝ)/(r : ℝ)) hs code)
        (localPrototype H (coarseProfileLabels D) n (1/(M : ℝ))
          (reciprocal_scale_pos hM) code)≤
        (∫x : CoordinateSpace 2,
          ‖alphabetTileProfile (coarseProfileLabels D) n code ((k : ℝ)/(r : ℝ)) x-
            alphabetTileProfile (coarseProfileLabels D) n code (1/(M : ℝ)) x‖ ∂volume) := by
    rw [dist_localPrototype_localPrototype]
    exact setIntegral_le_integral
      (((integrable_alphabetTileProfile hs (coarseProfileLabels D) n code).sub
        (integrable_alphabetTileProfile (reciprocal_scale_pos hM)
          (coarseProfileLabels D) n code)).norm)
      (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
  have hfirst :
      regularBoxCoefficient B H*((k : ℝ)/(r : ℝ))≤
        regularBoxCoefficient B H/(M : ℝ) := by
    calc
      _≤regularBoxCoefficient B H*(1/(M : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (regularBoxCoefficient_nonneg B H)
      _=_ := by ring
  have hquant := quantization_mass_le_card_div hr hkr hn (coarseProfileLabels D).card
  calc
    _≤dist (localCut H (r : ℝ) (natRadius_pos hr) A)
        (localPrototype H (coarseProfileLabels D) n ((k : ℝ)/(r : ℝ)) hs code)+
      dist (localPrototype H (coarseProfileLabels D) n ((k : ℝ)/(r : ℝ)) hs code)
        (localPrototype H (coarseProfileLabels D) n (1/(M : ℝ))
          (reciprocal_scale_pos hM) code) := dist_triangle _ _ _
    _≤(regularBoxCoefficient B H*((k : ℝ)/(r : ℝ))+
        ((coarseProfileLabels D).card : ℝ)*(k : ℝ)^6/((r : ℝ)^6*(n : ℝ))+
        ((coarseProfileLabels D).card : ℝ)*(4*(k : ℝ)^5/(r : ℝ)^6))+
      (∫x : CoordinateSpace 2,
        ‖alphabetTileProfile (coarseProfileLabels D) n code ((k : ℝ)/(r : ℝ)) x-
          alphabetTileProfile (coarseProfileLabels D) n code (1/(M : ℝ)) x‖ ∂volume) :=
      add_le_add hlocal hprofile
    _≤(regularBoxCoefficient B H/(M : ℝ)+
        ((coarseProfileLabels D).card : ℝ)/(n : ℝ)+
        ((coarseProfileLabels D).card : ℝ)*(4*(k : ℝ)^5/(r : ℝ)^6))+
      (∫x : CoordinateSpace 2,
        ‖alphabetTileProfile (coarseProfileLabels D) n code ((k : ℝ)/(r : ℝ)) x-
          alphabetTileProfile (coarseProfileLabels D) n code (1/(M : ℝ)) x‖ ∂volume) :=
      add_le_add (add_le_add (add_le_add hfirst hquant) (le_refl _)) (le_refl _)
    _=_ := by dsimp only [code];ring

/-- For fixed M,n, only the two explicit persistent errors survive. -/
theorem eventually_fixed_prototype_error
    (A : ℕ→Finset (Point 2)) (r N : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrtop : Tendsto r atTop atTop)
    (B : ℕ) (hreg : ∀j,SourceRegularThrough (A j) B (N j))
    (hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j)
    (H M n : ℕ) (hM : 1≤M) (hn : 1≤n) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ j : ℕ in atTop,
      ∃v∈localPrototypeFamily H
          (coarseProfileLabels (prototypeLabelRadius H M)) n (1/(M : ℝ))
          (reciprocal_scale_pos hM),
        dist (localCut H (r j : ℝ) (natRadius_pos (hr j)) (A j)) v<
          regularBoxCoefficient B H/(M : ℝ)+
            ((coarseProfileLabels (prototypeLabelRadius H M)).card : ℝ)/(n : ℝ)+δ := by
  let D := prototypeLabelRadius H M
  let Q := coarseProfileLabels D
  let codes : ℕ→Q→Fin (n+1) := sequenceCutCode A r H M n
  have hscales :
      Tendsto (fun j : ℕ => (coarseScale M (r j) : ℝ)/(r j : ℝ))
        atTop (𝓝 (1/(M : ℝ))) :=
    (coarseScale_ratio_tendsto hM).comp hrtop
  have hprofile :
      Tendsto
        (fun j : ℕ => ∫x : CoordinateSpace 2,
          ‖alphabetTileProfile Q n (codes j) ((coarseScale M (r j) : ℝ)/(r j : ℝ)) x-
            alphabetTileProfile Q n (codes j) (1/(M : ℝ)) x‖ ∂volume)
        atTop (𝓝 0) :=
    tendsto_integral_norm_sub_varying_code (reciprocal_scale_pos hM)
      hscales Q n codes
  have hboundary :
      Tendsto
        (fun j : ℕ => (Q.card : ℝ)*4*(coarseScale M (r j) : ℝ)^5/(r j : ℝ)^6)
        atTop (𝓝 0) :=
    (h5_finite_family_boundary_tendsto_zero M Q).comp hrtop
  have herr :
      Tendsto
        (fun j : ℕ => (Q.card : ℝ)*4*(coarseScale M (r j) : ℝ)^5/(r j : ℝ)^6+
          (∫x : CoordinateSpace 2,
            ‖alphabetTileProfile Q n (codes j) ((coarseScale M (r j) : ℝ)/(r j : ℝ)) x-
              alphabetTileProfile Q n (codes j) (1/(M : ℝ)) x‖ ∂volume))
        atTop (𝓝 0) := by
    simpa only [zero_add] using hboundary.add hprofile
  have hsmall := herr.eventually (gt_mem_nhds hδ)
  have hMr : ∀ᶠ j : ℕ in atTop,M≤r j :=
    hrtop.eventually (eventually_ge_atTop M)
  filter_upwards [hMr,hcapacity (14*(H+4)+56),hsmall] with j hjM hjN hjerr
  have hk := coarseScale_bounds hM hjM
  have hD : 14*(H+4)*r j≤D*coarseScale M (r j) :=
    scaled_radius_le_fixed_label hM hjM (14*(H+4))
  have hpoint := cut_distance_fixed_profile_le H (hreg j) hk.1 (hr j) hk.2 hn hM
    (coarseScale_ratio_upper hM hjM) hjN hD
  have hcode : codes j=
      cutCoarseLabelCode (A j) D (coarseScale M (r j)) n hk.1 :=
    sequenceCutCode_eq A r H M n j hk.1
  rw [←hcode] at hpoint
  refine ⟨localPrototype H Q n (1/(M : ℝ)) (reciprocal_scale_pos hM) (codes j),
    localPrototype_mem_family H Q n (1/(M : ℝ)) (reciprocal_scale_pos hM) (codes j),?_⟩
  exact hpoint.trans_lt (by linarith only [hjerr])

/-- A positive natural denominator is selected using the canonical inverse-natural limit. -/
theorem exists_positive_nat_div_lt (C : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃M : ℕ,1≤M ∧ C/(M : ℝ)<ε := by
  have hsmall :=
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)
  rcases ((eventually_ge_atTop (1 : ℕ)).and hsmall).exists with ⟨M,hM,hC⟩
  exact ⟨M,hM,hC⟩

/-- The actual finite family is fixed before every admissible regular cut sequence. -/
theorem exists_finite_prototypes_for_regular_sequences (B H : ℕ)
    {ε : ℝ} (hε : 0<ε) :
    ∃F : Set (LocalL1 2 H),F.Finite ∧
      ∀(A : ℕ→Finset (Point 2)) (r N : ℕ→ℕ)
        (hr : ∀j,1≤r j),
        Tendsto r atTop atTop →
        (∀j,SourceRegularThrough (A j) B (N j)) →
        (∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j) →
        ∀ᶠ j : ℕ in atTop,
          ∃v∈F,dist (localCut H (r j : ℝ) (natRadius_pos (hr j)) (A j)) v<ε := by
  obtain ⟨M,hM,hCM⟩ :=
    exists_positive_nat_div_lt (regularBoxCoefficient B H)
      (show 0<ε/4 by positivity)
  let D := prototypeLabelRadius H M
  let Q := coarseProfileLabels D
  obtain ⟨n,hn,hQn⟩ :=
    exists_positive_nat_div_lt (Q.card : ℝ) (show 0<ε/4 by positivity)
  refine ⟨localPrototypeFamily H Q n (1/(M : ℝ)) (reciprocal_scale_pos hM),
    localPrototypeFamily_finite H Q n (1/(M : ℝ)) (reciprocal_scale_pos hM),?_⟩
  intro A r N hr hrtop hreg hcapacity
  have happrox := eventually_fixed_prototype_error A r N hr hrtop B hreg hcapacity
    H M n hM hn (δ:=ε/4) (show 0<ε/4 by positivity)
  filter_upwards [happrox] with j hj
  rcases hj with ⟨v,hv,hd⟩
  refine ⟨v,hv,?_⟩
  exact hd.trans (by linarith only [hCM,hQn,hε])

theorem eventually_finite_localCut_approximation
    (A : ℕ→Finset (Point 2)) (r N : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrtop : Tendsto r atTop atTop)
    (B : ℕ) (hreg : ∀j,SourceRegularThrough (A j) B (N j))
    (hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j)
    (H : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃F : Set (LocalL1 2 H),F.Finite ∧
      ∀ᶠ j : ℕ in atTop,
        ∃v∈F,dist (localCut H (r j : ℝ) (natRadius_pos (hr j)) (A j)) v<ε := by
  obtain ⟨F,hF,hall⟩ := exists_finite_prototypes_for_regular_sequences B H hε
  exact ⟨F,hF,hall A r N hr hrtop hreg hcapacity⟩

end
end RicciVerification.HeisenbergFinitePrototypeApproximation

#print axioms RicciVerification.HeisenbergFinitePrototypeApproximation.regularBoxCoefficient
#print axioms RicciVerification.HeisenbergFinitePrototypeApproximation.regularBoxCoefficient_nonneg
#print axioms RicciVerification.HeisenbergFinitePrototypeApproximation.natRadius_pos
#print axioms RicciVerification.HeisenbergFinitePrototypeApproximation.reciprocal_scale_pos
#print axioms RicciVerification.HeisenbergFinitePrototypeApproximation.prototypeLabelRadius
#print axioms RicciVerification.HeisenbergFinitePrototypeApproximation.sequenceCutCode
#print axioms RicciVerification.HeisenbergFinitePrototypeApproximation.sequenceCutCode_eq
#print axioms RicciVerification.HeisenbergFinitePrototypeApproximation.quantization_mass_le_card_div
#print axioms RicciVerification.HeisenbergFinitePrototypeApproximation.cut_distance_fixed_profile_le
#print axioms RicciVerification.HeisenbergFinitePrototypeApproximation.eventually_fixed_prototype_error
#print axioms RicciVerification.HeisenbergFinitePrototypeApproximation.exists_positive_nat_div_lt
#print axioms RicciVerification.HeisenbergFinitePrototypeApproximation.exists_finite_prototypes_for_regular_sequences
#print axioms RicciVerification.HeisenbergFinitePrototypeApproximation.eventually_finite_localCut_approximation