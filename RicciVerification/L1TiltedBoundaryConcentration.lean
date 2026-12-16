module

public import RicciVerification.L1TwoModelPlaneComparison
public import RicciVerification.L1CharacteristicCenterCovariance
public import RicciVerification.L1CharacteristicBoundaryConcentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual tilted-descendant boundary concentration at a fixed radius jump.

This implements a separately credited mathematical_review AI draft, with
primary elaboration fixes as recorded. The author participated in the
upstream source/NY/CK, finite sampling, plane/center stability and TwoModel
drafts, and is excluded from independent review of these bodies and those
authored imported implementations. Only this new leaf may subsequently
receive the separately authorized focused native check.

The observation K is constructed from H BEFORE rho, the lag M, the source
regularity coefficient B, any approximation tolerance, cut, radius or model.
For arbitrary rho>=0, one natural C>=max(8,2*rho+1) is then chosen before
M/B/cuts. A fixed-box version of actual CLE/Haar sampling fidelity pays
this quantifier order without changing the accepted UniformSampling leaf.

Each child plane is FIRST in the actual center comparison and belongs to
dominantNormals rho. The common parent plane is SECOND and is the genuine
normalized pullback of the ORIGINAL affine model at that child's anchor
and scale. Its gamma is not assumed nonzero. Actual finite errors against
the SAME original global cut, the capped parent radius R<=M*r and literal
recentered-model identities derive the needed plane disagreement. The
covariance supplier then DERIVES parent nonverticality and physical center
distance <=(2*rho+1)*r.

The actual common parent error also derives the strict B^6*error<r^6
hypothesis at the SAME radius r. Crossing-ball containment follows from
the explicit larger observation containment. Root's characteristic-tube
concentration therefore supplies
  S.card*r^5 <= B^10*((56*C+1)*r)^5,
then genuine positive-radius cancellation gives
  S.card <= B^10*(56*C+1)^5.
The empty set is handled separately without inferring a nonvertical parent
from an absent descendant.

All counted points are actual inside crossing starts of the same cut and
are WordSeparated r. Original SourceRegularThrough A B N is retained,
together with the explicit (56*C+1)*r<=N horizon. Geometry at r+1 does not
assume r+1<=N. The source observation must actually fit BOTH approximation
regions; it is not silently contained in an unrelated box of radius 2r.

Exact phase/model identities, nonconstancy of the root affine functional,
and the two inner-cube boundary witnesses remain explicit algebraic/local
guards. A separate actual-crossing witness supplier may discharge the last
guards; none is replaced here by center proximity or concentration as a
premise. There is no assertion that most descendants are tilted, no
Carleson/prevalence/graph/corona or bad-profile-preservation conclusion,
and no critical H5 NY endpoint.

Owned exact covariance, common-error localization, tube packing, finite
word/box, CLE/Haar and plane-center suppliers retain their separate
provenance. Canonical finite/cardinality, product/Pi distance, Archimedean,
ordered powers and proof-producing arithmetic retain the pinned
Lean/Mathlib original authorship and Apache 2.0 notices. No canonical
implementation is copied or edited. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option Elab.async false

open Set Filter MeasureTheory
open scoped Topology Pointwise symmDiff BigOperators RealInnerProductSpace InnerProductSpace
namespace RicciVerification.L1TiltedBoundaryConcentration
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.L1OrientedPlaneStability
open RicciVerification.L1CharacteristicCenterStability
open RicciVerification.L1UniformPlaneTileSampling
open RicciVerification.L1TwoModelPlaneComparison
open RicciVerification.L1CharacteristicCenterCovariance
open RicciVerification.L1CharacteristicBoundaryConcentration
open RicciVerification.HeisenbergCoordinateMeasure
open RicciVerification.HeisenbergCoordinateBoxes
attribute [local instance] Classical.propDecidable

/-- The fixed source observation is an INPUT, so K precedes the error
tolerance and any later choice of lag. This is the same actual Haar/sampling
comparison as UniformSampling, with the stronger useful quantifier order. -/
theorem fixed_observation_discrete_fidelity (H : ℝ) (hH : 0≤H) (K : ℕ)
    (hcover : ∀x : CoordinateSpace 2,symmetricEuclideanChart x∈openEuclideanCube (5*H+1) →
      x∈coordinateBox 2 K) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃r0 : ℕ,∃tau : ℝ,1≤r0 ∧ 0<tau ∧
      ∀r : ℕ,r0≤r → ∀p q : PlaneParam,‖p.1‖=1 → ‖q.1‖=1 →
        (∃x∈euclideanCube H,⟪p.1,x⟫_ℝ=p.2) →
        (∃x∈euclideanCube H,⟪q.1,x⟫_ℝ=q.2) →
        ((finitePlaneModel r K p∆finitePlaneModel r K q).card : ℝ)/(r : ℝ)^6<tau →
        (∫y in openEuclideanCube (5*H+1),
          ‖planeIndicator p y-planeIndicator q y‖ ∂volume)<epsilon := by
  obtain ⟨c,hcPos,hc⟩ := exists_symmetricEuclidean_haar_scale
  have hcR : 0<(c : ℝ) := by exact_mod_cast hcPos
  obtain ⟨r0,hr0,huniform⟩ := exists_uniform_sampling_radius K (5*H)
    ((c : ℝ)*epsilon/8) (by positivity) (by positivity)
  refine ⟨r0,(c : ℝ)*epsilon/4,hr0,by positivity,?_⟩
  intro r hr p q hp hq hbp hbq herr
  obtain ⟨xp,hxp,hboundaryp⟩ := hbp
  obtain ⟨xq,hxq,hboundaryq⟩ := hbq
  have hpFamily := unit_family_of_cube_boundary H hH p hp xp hxp hboundaryp
  have hqFamily := unit_family_of_cube_boundary H hH q hq xq hxq hboundaryq
  have hsp := huniform r hr p hpFamily
  have hsq := huniform r hr q hqFamily
  have hsource := sourcePairError_le_sampling_and_card (hr0.trans hr) K p q
  have hhaar := euclidean_pairError_le_source c hc (openEuclideanCube (5*H+1))
    (isOpen_openEuclideanCube (5*H+1)).measurableSet K hcover p q
  have hprod : 0<(c : ℝ)*epsilon := mul_pos hcR hepsilon
  have hstrict : sourcePairError K p q<(c : ℝ)*epsilon := by
    linarith only [hsource,hsp,hsq,herr,hprod]
  exact (mul_lt_mul_iff_right₀ hcR).mp (hhaar.trans_lt hstrict)

/-- The descendant is first for the center modulus. Parent/child errors
retain their actual R/r radii; finite-disagreement symmetry changes only
the order in which the center comparison sees the two models. -/
theorem fixed_observation_center_comparison (rho H : ℝ)
    (hrho : 0≤rho) (hH : 0≤H) (K : ℕ)
    (hcover : ∀x : CoordinateSpace 2,symmetricEuclideanChart x∈openEuclideanCube (5*H+1) →
      x∈coordinateBox 2 K) :
    ∃r0 : ℕ,∃tau : ℝ,1≤r0 ∧ 0<tau ∧
      ∀(M r R : ℕ)(b : Point 2)(A P Q TP TQ : Finset (Point 2))
        (alpha beta : Fin 2→ℝ)(gamma d : ℝ)(child : PlaneParam),
        r0≤r → R≤M*r → coefficientFunctional alpha beta gamma≠0 →
        child.1∈dominantNormals rho →
        (∃x∈euclideanCube H,⟪child.1,x⟫_ℝ=child.2) →
        (∃x∈euclideanCube H,
          ⟪(recenteredPlane alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ)).1,x⟫_ℝ=
            (recenteredPlane alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ)).2) →
        b • integerBox 2 ((K+4)*r)⊆TP →
        b • integerBox 2 ((K+4)*r)⊆TQ →
        recenteredClip b (integerBox 2 ((K+4)*r)) P=
          finitePlaneModel r K
            (recenteredPlane alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ)) →
        recenteredClip b (integerBox 2 ((K+4)*r)) Q=finitePlaneModel r K child →
        (((A∆P)∩TP).card : ℝ)≤cappedErrorTolerance M tau*(R : ℝ)^6 →
        (((A∆Q)∩TQ).card : ℝ)≤cappedErrorTolerance M tau*(r : ℝ)^6 →
        gamma≠0 ∧ dist (characteristicCenter alpha beta gamma)
          (pointEquiv 2 (realify b)).1≤(2*rho+1)*(r : ℝ) := by
  obtain ⟨delta,hdelta,hphysical⟩ :=
    exists_physical_center_modulus (2*rho) H 1 (by positivity) hH (by norm_num)
  obtain ⟨r0,tau,hr0,htau,hfidelity⟩ :=
    fixed_observation_discrete_fidelity H hH K hcover delta hdelta
  refine ⟨r0,tau,hr0,htau,?_⟩
  intro M r R b A P Q TP TQ alpha beta gamma d child
    hr hcap hf hchild hbc hbq hPC hQC hpid hqid hPE hQE
  have hrp : 0<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  let q := recenteredPlane alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ)
  have hqUnit : ‖q.1‖=1 := recenteredPlane_unit alpha beta gamma d
    (pointEquiv 2 (realify b)) (r : ℝ) hrp.ne' hf
  have hdisagreement := finitePlaneModel_capped_normalized_disagreement
    b A P Q TP TQ K (hr0.trans hr) hcap hPC hQC q child hpid hqid htau hPE hQE
  rw [symmDiff_comm] at hdisagreement
  have hL1 := hfidelity r hr child q hchild.1 hqUnit hbc hbq hdisagreement
  have hdom : child.1∈dominantNormals ((2*rho)/2) := by
    simpa only [show (2*rho)/2=rho by ring] using hchild
  exact hphysical child alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ)
    hrp hf hdom hbc hbq hL1

/-- A positive tolerance for the strict original r-scale phase error. -/
def crossingErrorTolerance (B M : ℕ) : ℝ :=
  1/(2*((B : ℝ)^6+1)*((M : ℝ)^6+1))

theorem crossingErrorTolerance_pos (B M : ℕ) : 0<crossingErrorTolerance B M := by
  unfold crossingErrorTolerance
  positivity

theorem common_parent_error_small {B M R r D : ℕ}
    (hr : 1≤r) (hcap : R≤M*r)
    (herr : (D : ℝ)≤crossingErrorTolerance B M*(R : ℝ)^6) :
    B^6*D<r^6 := by
  have hrp : 0<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  have hr6 : 0<(r : ℝ)^6 := pow_pos hrp 6
  have hcoef : (B : ℝ)^6*crossingErrorTolerance B M*(M : ℝ)^6≤1/2 := by
    unfold crossingErrorTolerance
    have hden : 0<2*((B : ℝ)^6+1)*((M : ℝ)^6+1) := by positivity
    have he : (B : ℝ)^6*(1/(2*((B : ℝ)^6+1)*((M : ℝ)^6+1)))*(M : ℝ)^6=
        ((B : ℝ)^6*(M : ℝ)^6)/(2*((B : ℝ)^6+1)*((M : ℝ)^6+1)) := by ring
    rw [he]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [pow_nonneg (Nat.cast_nonneg B : (0 : ℝ)≤B) 6,
      pow_nonneg (Nat.cast_nonneg M : (0 : ℝ)≤M) 6]
  have hp := mul_le_mul_of_nonneg_left (capped_sixth_power hcap)
    (mul_nonneg (by positivity : (0 : ℝ)≤(B : ℝ)^6)
      (crossingErrorTolerance_pos B M).le)
  have htotal : (B : ℝ)^6*(D : ℝ)≤(1/2 : ℝ)*(r : ℝ)^6 := by
    calc
      _≤(B : ℝ)^6*(crossingErrorTolerance B M*(R : ℝ)^6) :=
        mul_le_mul_of_nonneg_left herr (by positivity)
      _=((B : ℝ)^6*crossingErrorTolerance B M)*(R : ℝ)^6 := by ring
      _≤((B : ℝ)^6*crossingErrorTolerance B M)*((M : ℝ)^6*(r : ℝ)^6) := hp
      _=((B : ℝ)^6*crossingErrorTolerance B M*(M : ℝ)^6)*(r : ℝ)^6 := by ring
      _≤(1/2 : ℝ)*(r : ℝ)^6 :=
        mul_le_mul_of_nonneg_right hcoef hr6.le
  have hstrict : (B : ℝ)^6*(D : ℝ)<(r : ℝ)^6 := by
    linarith only [htotal,hr6]
  exact_mod_cast hstrict

theorem collar_scale {C r : ℕ} (hC : 8≤C) (hr : 1≤r) :
    4*(r+1)≤C*r := by
  have hmul := Nat.mul_le_mul hC (le_refl r)
  omega

theorem observation_contains_crossing_ball (b : Point 2) (r K : ℕ) (hr : 1≤r) :
    leftWordBall b (r+1)⊆b • integerBox 2 ((K+4)*r) := by
  have hfour : 4*r≤(K+4)*r :=
    Nat.mul_le_mul (by omega : 4≤K+4) (le_refl r)
  have hrad : r+1≤(K+4)*r := by omega
  intro x hx
  have hbox := (source_integer_box_geometry b (by omega : 1≤r+1)).1 hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_smul_finset.mp hbox
  exact Finset.mem_smul_finset.mpr ⟨y,integerBox_monotone hrad hy,rfl⟩

theorem horizontal_bounds_of_physical_distance (b : Point 2)
    (c : HorizontalSpace 2) (s : ℝ) (hs : 0≤s)
    (hdist : dist c (pointEquiv 2 (realify b)).1≤s) :
    ∀j : Fin 2,|(b.x j : ℝ)-c.1 j|≤s ∧ |(b.y j : ℝ)-c.2 j|≤s := by
  change dist c ((fun j => (b.x j : ℝ)),(fun j => (b.y j : ℝ)))≤s at hdist
  rw [Prod.dist_eq] at hdist
  have hx := (max_le_iff.mp hdist).1
  have hy := (max_le_iff.mp hdist).2
  intro j
  have hxj := (dist_pi_le_iff hs).mp hx j
  have hyj := (dist_pi_le_iff hs).mp hy j
  constructor
  · simpa only [Real.dist_eq,abs_sub_comm] using hxj
  · simpa only [Real.dist_eq,abs_sub_comm] using hyj

/-- K is chosen from H first. C is then chosen from rho before the lag,
regularity coefficient, cuts, radii and all approximating models. -/
theorem exists_tilted_boundary_concentration (H : ℝ) (hH : 0≤H) :
    ∃K : ℕ,1≤K ∧
      (∀x : CoordinateSpace 2,symmetricEuclideanChart x∈openEuclideanCube (5*H+1) →
        x∈coordinateBox 2 K) ∧
      ∀rho : ℝ,0≤rho →
        ∃C : ℕ,8≤C ∧ 2*rho+1≤(C : ℝ) ∧
          ∀B M : ℕ,∃r0 : ℕ,∃delta : ℝ,1≤r0 ∧ 0<delta ∧
            ∀(r R N : ℕ)(A S : Finset (Point 2))(a : Point 2)(parentBoxRadius : ℕ)
              (alpha beta : Fin 2→ℝ)(gamma d : ℝ)
              (Q TQ : Point 2→Finset (Point 2))(child : Point 2→PlaneParam),
              r0≤r → R≤M*r → SourceRegularThrough A B N →
              (56*C+1)*r≤N → coefficientFunctional alpha beta gamma≠0 →
              WordSeparated r S →
              (∀b∈S,b∈A ∧ ∃step : Letter 2,b*step.value∉A) →
              (∀b∈S,(child b).1∈dominantNormals rho) →
              (∀b∈S,∃x∈euclideanCube H,⟪(child b).1,x⟫_ℝ=(child b).2) →
              (∀b∈S,∃x∈euclideanCube H,
                ⟪(recenteredPlane alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ)).1,x⟫_ℝ=
                  (recenteredPlane alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ)).2) →
              (∀b∈S,b • integerBox 2 ((K+4)*r)⊆a • integerBox 2 parentBoxRadius) →
              (∀b∈S,b • integerBox 2 ((K+4)*r)⊆TQ b) →
              (∀b∈S,recenteredClip b (integerBox 2 ((K+4)*r))
                (symmetricPlanarBoxCut alpha beta gamma d a parentBoxRadius)=
                  finitePlaneModel r K
                    (recenteredPlane alpha beta gamma d (pointEquiv 2 (realify b)) (r : ℝ))) →
              (∀b∈S,recenteredClip b (integerBox 2 ((K+4)*r)) (Q b)=
                finitePlaneModel r K (child b)) →
              (((A∆symmetricPlanarBoxCut alpha beta gamma d a parentBoxRadius)∩
                (a • integerBox 2 parentBoxRadius)).card : ℝ)≤delta*(R : ℝ)^6 →
              (∀b∈S,(((A∆Q b)∩TQ b).card : ℝ)≤delta*(r : ℝ)^6) →
              S.card*r^5≤B^10*((56*C+1)*r)^5 ∧
                S.card≤B^10*(56*C+1)^5 := by
  obtain ⟨K,hK,hcover⟩ := exists_source_observation_box H hH
  refine ⟨K,hK,hcover,?_⟩
  intro rho hrho
  obtain ⟨C,hC⟩ := exists_nat_ge (max (8 : ℝ) (2*rho+1))
  have hC8R : (8 : ℝ)≤(C : ℝ) := (le_max_left _ _).trans hC
  have hC8 : 8≤C := by exact_mod_cast hC8R
  have hCrho : 2*rho+1≤(C : ℝ) := (le_max_right _ _).trans hC
  obtain ⟨r0,tau,hr0,htau,hcompare⟩ :=
    fixed_observation_center_comparison rho H hrho hH K hcover
  refine ⟨C,hC8,hCrho,?_⟩
  intro B M
  let delta : ℝ := min (cappedErrorTolerance M tau) (crossingErrorTolerance B M)
  have hdelta : 0<delta := lt_min (cappedErrorTolerance_pos M htau)
    (crossingErrorTolerance_pos B M)
  have hdeltaCenter : delta≤cappedErrorTolerance M tau := min_le_left _ _
  have hdeltaCrossing : delta≤crossingErrorTolerance B M := min_le_right _ _
  refine ⟨r0,delta,hr0,hdelta,?_⟩
  intro r R N A S a parentBoxRadius alpha beta gamma d Q TQ child
    hr hcap hreg hN hf hsep hcross hdom hbc hbq hPC hQC hpid hqid hPE hQE
  have hr1 : 1≤r := hr0.trans hr
  have hparentError :
      (((A∆symmetricPlanarBoxCut alpha beta gamma d a parentBoxRadius)∩
        (a • integerBox 2 parentBoxRadius)).card : ℝ)≤
        cappedErrorTolerance M tau*(R : ℝ)^6 :=
    hPE.trans (mul_le_mul_of_nonneg_right hdeltaCenter (by positivity))
  have hcenters (b : Point 2) (hb : b∈S) :
      gamma≠0 ∧ dist (characteristicCenter alpha beta gamma)
        (pointEquiv 2 (realify b)).1≤(2*rho+1)*(r : ℝ) := by
    have hchildError : (((A∆Q b)∩TQ b).card : ℝ)≤
        cappedErrorTolerance M tau*(r : ℝ)^6 :=
      (hQE b hb).trans (mul_le_mul_of_nonneg_right hdeltaCenter (by positivity))
    exact hcompare M r R b A
      (symmetricPlanarBoxCut alpha beta gamma d a parentBoxRadius) (Q b)
      (a • integerBox 2 parentBoxRadius) (TQ b) alpha beta gamma d (child b)
      hr hcap hf (hdom b hb) (hbc b hb) (hbq b hb) (hPC b hb) (hQC b hb)
      (hpid b hb) (hqid b hb) hparentError hchildError
  by_cases hS : S.Nonempty
  · obtain ⟨b,hb⟩ := hS
    have hg : gamma≠0 := (hcenters b hb).1
    have hnear : ∀p∈S,∀j : Fin 2,
        |(p.x j : ℝ)-(characteristicCenter alpha beta gamma).1 j|≤((C*r : ℕ) : ℝ) ∧
          |(p.y j : ℝ)-(characteristicCenter alpha beta gamma).2 j|≤((C*r : ℕ) : ℝ) := by
      intro p hp
      have hd : dist (characteristicCenter alpha beta gamma)
          (pointEquiv 2 (realify p)).1≤((C*r : ℕ) : ℝ) := by
        have hdist := (hcenters p hp).2.trans
          (mul_le_mul_of_nonneg_right hCrho (Nat.cast_nonneg r))
        simpa only [Nat.cast_mul] using hdist
      exact horizontal_bounds_of_physical_distance p (characteristicCenter alpha beta gamma)
        ((C*r : ℕ) : ℝ) (Nat.cast_nonneg _) hd
    have hcontain : ∀p∈S,leftWordBall p (r+1)⊆a • integerBox 2 parentBoxRadius :=
      fun p hp => (observation_contains_crossing_ball p r K hr1).trans (hPC p hp)
    have hcommonError :
        ((affineDisagreement A (a • integerBox 2 parentBoxRadius) alpha beta gamma d).card : ℝ)≤
          crossingErrorTolerance B M*(R : ℝ)^6 := by
      rw [affineDisagreement_eq_box_symmDiff]
      exact hPE.trans (mul_le_mul_of_nonneg_right hdeltaCrossing (by positivity))
    have hsmall := common_parent_error_small hr1 hcap hcommonError
    have hscale : 4*(r+1)≤C*r := collar_scale hC8 hr1
    have hCr : 1≤C*r := by
      have hC1 : 1≤C := by omega
      simpa only [one_mul] using Nat.mul_le_mul hC1 hr1
    have hrN : r≤N := by
      have hfirst : r≤(56*C+1)*r := by
        simpa only [one_mul] using Nat.mul_le_mul (by omega : 1≤56*C+1) (le_refl r)
      exact hfirst.trans hN
    have hrew : 56*(C*r)+r=(56*C+1)*r := by ring
    have hN' : 56*(C*r)+r≤N := by rw [hrew];exact hN
    have hpacking := sourceRegularThrough_boundary_concentration hreg hr1 hrN hCr hr1 hN'
      alpha beta gamma d hg hscale hnear hcontain hsmall hsep hcross
    have hweighted : S.card*r^5≤B^10*((56*C+1)*r)^5 := by
      simpa only [hrew] using hpacking
    refine ⟨hweighted,?_⟩
    have hcancel : S.card*r^5≤(B^10*(56*C+1)^5)*r^5 := by
      simpa only [mul_pow,mul_assoc] using hweighted
    exact Nat.le_of_mul_le_mul_right hcancel (pow_pos (by omega : 0<r) 5)
  · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simp

/-- A genuine LOWER radius gap, not the upper cap alone, converts the
derived same-scale count into fifth-power contraction. -/
theorem fixed_jump_fifth_power_decay {S : Finset (Point 2)} {B C r R : ℕ}
    (hbound : S.card*r^5≤B^10*((56*C+1)*r)^5)
    (hgap : 2*(56*C+1)*B^2*r≤R) :
    32*(S.card*r^5)≤R^5 := by
  calc
    _≤32*(B^10*((56*C+1)*r)^5) := Nat.mul_le_mul_left 32 hbound
    _=(2*(56*C+1)*B^2*r)^5 := by ring
    _≤R^5 := Nat.pow_le_pow_left hgap 5

end
end RicciVerification.L1TiltedBoundaryConcentration
end

#print axioms RicciVerification.L1TiltedBoundaryConcentration.fixed_observation_discrete_fidelity
#print axioms RicciVerification.L1TiltedBoundaryConcentration.fixed_observation_center_comparison
#print axioms RicciVerification.L1TiltedBoundaryConcentration.crossingErrorTolerance
#print axioms RicciVerification.L1TiltedBoundaryConcentration.crossingErrorTolerance_pos
#print axioms RicciVerification.L1TiltedBoundaryConcentration.common_parent_error_small
#print axioms RicciVerification.L1TiltedBoundaryConcentration.collar_scale
#print axioms RicciVerification.L1TiltedBoundaryConcentration.observation_contains_crossing_ball
#print axioms RicciVerification.L1TiltedBoundaryConcentration.horizontal_bounds_of_physical_distance
#print axioms RicciVerification.L1TiltedBoundaryConcentration.exists_tilted_boundary_concentration
#print axioms RicciVerification.L1TiltedBoundaryConcentration.fixed_jump_fifth_power_decay
