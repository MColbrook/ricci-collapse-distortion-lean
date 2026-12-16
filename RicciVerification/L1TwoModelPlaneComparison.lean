module

public import RicciVerification.L1UniformPlaneTileSampling
public import RicciVerification.L1RegularCutTranslations
public import RicciVerification.L1IntegerBoxGeometry
public import RicciVerification.L1BoxRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega

/-! Actual same-cut comparison of two finite planar models at capped radii.

This implements a separately credited unexecuted mathematical_review AI
draft, with primary elaboration fixes as recorded. The author participated
in the upstream NY/CK, compactness, exact tiling, uniform sampling and
plane/center drafts, and is excluded from independent review of these
bodies and those authored imported implementations. No Lean, native check,
SSH, log, helper, kernel replay or Comparator was run by the draft author.

The original global cut A is retained. Actual finite LEFT recentering and
clipping is constructed as (recenteredCut P b) intersect S. Its translated
image is EXACTLY P intersect (b*S). The disagreement of two such clips has
exactly the cardinality of their original disagreement on b*S. A finite
symmetric-difference triangle and EXPLICIT observation containments then
bound it by the two actual errors against A.

For parent radius R <= M*r, one tolerance tau/[2*(M^6+1)], chosen BEFORE
cuts/models/anchors/radii, turns error <= epsilon*R^6 and error <= epsilon*r^6
into normalized child disagreement < tau. The actual uniform-sampling
coefficient and characteristic-center moduli are then instantiated. No
plane-closeness premise replaces this counting step. Literal model
identifications are explicit algebraic inputs, to be supplied by the
separately authored affine characteristic covariance/normalization module.
A helper derives these identifications from exact infinite phase agreement
on the actual observation, without treating a clipped boundary as a plane.

The source observation is S=integerBox(2,((K+4)*r)), with K constructed by the
actual CLE/Haar supplier. Its containment in BOTH model-error regions is
retained. The final word/box lemma constructs such parent containment from
an actual center displacement and the explicit radius guard
D+14*((K+4)*r)<=parentBoxRadius. No assertion that an arbitrary good model
on integerBox(2r) automatically contains this observation is made.
Applications must fit these fixed collars into their actual original
14R regularity window, possibly by taking smaller observation scales.

The comparison is deterministic and uses no regularity premise itself.
It supplies neither prevalence of good planes, a stopping/corona
construction, control of bad vertical profiles, nor the H5 NY endpoint.
All signed anchors, real affine coefficients, zero/negative gamma, and
natural zero-rank domains of the generic finite-set lemmas are retained.

Owned actual group/word, finite cuts, source boxes, covariance, uniform
sampling, CLE/Haar and plane-center suppliers retain their separately
recorded provenance. Canonical pointwise finite-set actions/cardinalities
retain Floris van Doorn, Yael Dillies and original Mathlib contributors'
Apache 2.0 notices; ordered powers, scalar algebra and proof-producing
tactics retain their pinned Lean/Mathlib original authorship. No canonical
source is copied or edited. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false

open Set Filter MeasureTheory
open scoped Pointwise symmDiff BigOperators Topology RealInnerProductSpace InnerProductSpace
namespace RicciVerification.L1TwoModelPlaneComparison
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.L1RegularCutTranslations
open RicciVerification.L1OrientedPlaneStability
open RicciVerification.L1CharacteristicCenterStability
open RicciVerification.L1UniformPlaneTileSampling
open RicciVerification.HeisenbergCoordinateMeasure
open RicciVerification.HeisenbergCoordinateBoxes
open RicciVerification.HeisenbergHalfspaceTileSampling
open RicciVerification.HeisenbergSymmetricCoordinates
open RicciVerification.HeisenbergTileRightAction
open RicciVerification.HeisenbergTileRightActionLimits
attribute [local instance] Classical.propDecidable

theorem mem_recenteredCut {m : ℕ} (P : Finset (Point m)) (b x : Point m) :
    x∈recenteredCut P b ↔ b*x∈P := by
  rw [recenteredCut,Finset.mem_map]
  constructor
  · rintro ⟨y,hy,he⟩
    change b⁻¹*y=x at he
    have hb : b*x=y := by rw [←he,mul_inv_cancel_left]
    simpa only [hb] using hy
  · intro hx
    refine ⟨b*x,hx,?_⟩
    change b⁻¹*(b*x)=x
    exact inv_mul_cancel_left b x

/-- Only the MODEL is clipped; the original cut used by global runs is not. -/
def recenteredClip {m : ℕ} (b : Point m) (S P : Finset (Point m)) : Finset (Point m) :=
  (recenteredCut P b)∩S

theorem mem_recenteredClip {m : ℕ} (b : Point m) (S P : Finset (Point m)) (x : Point m) :
    x∈recenteredClip b S P ↔ x∈S ∧ b*x∈P := by
  rw [recenteredClip,Finset.mem_inter,mem_recenteredCut]
  exact and_comm

theorem smul_recenteredClip {m : ℕ} (b : Point m) (S P : Finset (Point m)) :
    b • recenteredClip b S P=P∩(b • S) := by
  rw [recenteredClip,recenteredCut_eq_left_smul,Finset.smul_finset_inter,
    smul_smul,mul_inv_cancel,one_smul]

theorem recenteredClip_eq_recentered_restriction {m : ℕ}
    (b : Point m) (S P : Finset (Point m)) :
    recenteredClip b S P=recenteredCut (P∩(b • S)) b := by
  apply Finset.ext
  intro x
  rw [mem_recenteredClip,mem_recenteredCut,Finset.mem_inter,
    Finset.mul_mem_smul_finset_iff]
  exact and_comm

/-- Exact finite restriction of the INFINITE original affine phase. -/
theorem recenteredClip_planar_eq_filter {m : ℕ}
    (alpha beta : Fin m→ℝ) (gamma d : ℝ) (a b : Point m)
    (S : Finset (Point m)) (parentBoxRadius : ℕ)
    (hcontain : b • S⊆a • integerBox m parentBoxRadius) :
    recenteredClip b S (symmetricPlanarBoxCut alpha beta gamma d a parentBoxRadius)=
      S.filter (fun x => 0<symmetricAffineValue alpha beta gamma d (b*x)) := by
  apply Finset.ext
  intro x
  rw [mem_recenteredClip,Finset.mem_filter]
  constructor
  · rintro ⟨hx,hmodel⟩
    exact ⟨hx,((mem_symmetricPlanarBoxCut alpha beta gamma d a (b*x) parentBoxRadius).mp hmodel).2⟩
  · rintro ⟨hx,hphase⟩
    refine ⟨hx,(mem_symmetricPlanarBoxCut alpha beta gamma d a (b*x) parentBoxRadius).mpr
      ⟨hcontain ?_,hphase⟩⟩
    exact Finset.mem_smul_finset.mpr ⟨x,hx,rfl⟩

/-- The only algebraic input is exact pointwise phase agreement. It is not a
plane-closeness, L1-disagreement or characteristic-center assumption. -/
theorem recenteredClip_planar_eq_finitePlaneModel
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (a b : Point 2)
    (r K parentBoxRadius : ℕ) (p : PlaneParam)
    (hcontain : b • integerBox 2 ((K+4)*r)⊆a • integerBox 2 parentBoxRadius)
    (hphase : ∀x∈integerBox 2 ((K+4)*r),
      (0<symmetricAffineValue alpha beta gamma d (b*x)) ↔
        p.2<pullbackFunctional p.1
          (toSymmetric (normalizedLatticePoint (r : ℝ) x))) :
    recenteredClip b (integerBox 2 ((K+4)*r))
        (symmetricPlanarBoxCut alpha beta gamma d a parentBoxRadius)=finitePlaneModel r K p := by
  rw [recenteredClip_planar_eq_filter alpha beta gamma d a b
    (integerBox 2 ((K+4)*r)) parentBoxRadius hcontain]
  apply Finset.ext
  intro x
  simp only [finitePlaneModel,finiteHalfcut,Finset.mem_filter]
  constructor
  · rintro ⟨hx,hf⟩
    exact ⟨hx,(hphase x hx).mp hf⟩
  · rintro ⟨hx,hf⟩
    exact ⟨hx,(hphase x hx).mpr hf⟩

/-- This is an exact identity of actual finite disagreement cardinalities. -/
theorem recenteredClip_disagreement_card {m : ℕ}
    (b : Point m) (S P Q : Finset (Point m)) :
    (recenteredClip b S P∆recenteredClip b S Q).card=((P∆Q)∩(b • S)).card := by
  calc
    _=(b • (recenteredClip b S P∆recenteredClip b S Q)).card :=
      (Finset.card_smul_finset b _).symm
    _=((P∩(b • S))∆(Q∩(b • S))).card := by
      rw [Finset.smul_finset_symmDiff,smul_recenteredClip,smul_recenteredClip]
    _=_ := by
      congr 1
      apply Finset.ext
      intro x
      simp only [Finset.mem_symmDiff,Finset.mem_inter]
      tauto

theorem restricted_disagreement_triangle {m : ℕ}
    (A P Q W : Finset (Point m)) :
    ((P∆Q)∩W).card≤((A∆P)∩W).card+((A∆Q)∩W).card := by
  have hsubset : (P∆Q)∩W⊆((A∆P)∩W)∪((A∆Q)∩W) := by
    intro x hx
    simp only [Finset.mem_symmDiff,Finset.mem_inter,Finset.mem_union] at hx ⊢
    tauto
  exact (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)

theorem recenteredClip_disagreement_le_two_errors {m : ℕ}
    (b : Point m) (S A P Q TP TQ : Finset (Point m))
    (hP : b • S⊆TP) (hQ : b • S⊆TQ) :
    (recenteredClip b S P∆recenteredClip b S Q).card≤
      ((A∆P)∩TP).card+((A∆Q)∩TQ).card := by
  rw [recenteredClip_disagreement_card]
  have hfirst : ((A∆P)∩(b • S)).card≤((A∆P)∩TP).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left hP)
  have hsecond : ((A∆Q)∩(b • S)).card≤((A∆Q)∩TQ).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left hQ)
  exact (restricted_disagreement_triangle A P Q (b • S)).trans (Nat.add_le_add hfirst hsecond)

/-- The tolerance is chosen before any cuts, models, anchors or radii. -/
def cappedErrorTolerance (M : ℕ) (tau : ℝ) : ℝ :=
  tau/(2*((M : ℝ)^6+1))

theorem cappedErrorTolerance_pos (M : ℕ) {tau : ℝ} (htau : 0<tau) :
    0<cappedErrorTolerance M tau := by
  unfold cappedErrorTolerance
  positivity

theorem capped_sixth_power {R r M : ℕ} (hcap : R≤M*r) :
    (R : ℝ)^6≤(M : ℝ)^6*(r : ℝ)^6 := by
  have hcast : (R : ℝ)≤(M : ℝ)*(r : ℝ) := by exact_mod_cast hcap
  simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg R) hcast 6

theorem capped_two_errors_normalized_lt {R r M : ℕ}
    (hr : 1≤r) (hcap : R≤M*r) {tau : ℝ} (htau : 0<tau)
    {EP EQ : ℝ}
    (hP : EP≤cappedErrorTolerance M tau*(R : ℝ)^6)
    (hQ : EQ≤cappedErrorTolerance M tau*(r : ℝ)^6) :
    (EP+EQ)/(r : ℝ)^6<tau := by
  have hrp : 0<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  have hr6 : 0<(r : ℝ)^6 := pow_pos hrp 6
  have hM : 0<(M : ℝ)^6+1 := by positivity
  have heps := (cappedErrorTolerance_pos M htau).le
  have hc : cappedErrorTolerance M tau*((M : ℝ)^6+1)=tau/2 := by
    unfold cappedErrorTolerance
    field_simp [hM.ne'] <;> ring
  have hp := mul_le_mul_of_nonneg_left (capped_sixth_power hcap) heps
  have htotal : EP+EQ≤(tau/2)*(r : ℝ)^6 := by
    calc
      _≤cappedErrorTolerance M tau*(R : ℝ)^6+
          cappedErrorTolerance M tau*(r : ℝ)^6 := add_le_add hP hQ
      _≤cappedErrorTolerance M tau*((M : ℝ)^6*(r : ℝ)^6)+
          cappedErrorTolerance M tau*(r : ℝ)^6 := add_le_add hp le_rfl
      _=(cappedErrorTolerance M tau*((M : ℝ)^6+1))*(r : ℝ)^6 := by ring
      _=(tau/2)*(r : ℝ)^6 := by rw [hc]
  apply (div_lt_iff₀ hr6).mpr
  have hpositive : 0<tau*(r : ℝ)^6 := mul_pos htau hr6
  nlinarith only [htotal,hpositive]

theorem recenteredClip_capped_normalized_disagreement
    {m : ℕ} (b : Point m) (S A P Q TP TQ : Finset (Point m))
    {R r M : ℕ} (hr : 1≤r) (hcap : R≤M*r)
    (hPcontain : b • S⊆TP) (hQcontain : b • S⊆TQ)
    {tau : ℝ} (htau : 0<tau)
    (hP : (((A∆P)∩TP).card : ℝ)≤cappedErrorTolerance M tau*(R : ℝ)^6)
    (hQ : (((A∆Q)∩TQ).card : ℝ)≤cappedErrorTolerance M tau*(r : ℝ)^6) :
    ((recenteredClip b S P∆recenteredClip b S Q).card : ℝ)/(r : ℝ)^6<tau := by
  have hcard :
      ((recenteredClip b S P∆recenteredClip b S Q).card : ℝ)≤
        (((A∆P)∩TP).card : ℝ)+(((A∆Q)∩TQ).card : ℝ) := by
    exact_mod_cast recenteredClip_disagreement_le_two_errors b S A P Q TP TQ hPcontain hQcontain
  exact (div_le_div_of_nonneg_right hcard (by positivity)).trans_lt
    (capped_two_errors_normalized_lt hr hcap htau hP hQ)

/-- The algebraic model identities are literal finite-set equalities on the
child observation. The two radii and two original errors remain explicit. -/
theorem finitePlaneModel_capped_normalized_disagreement
    (b : Point 2) (A P Q TP TQ : Finset (Point 2))
    {R r M : ℕ} (K : ℕ) (hr : 1≤r) (hcap : R≤M*r)
    (hPcontain : b • integerBox 2 ((K+4)*r)⊆TP)
    (hQcontain : b • integerBox 2 ((K+4)*r)⊆TQ)
    (p q : PlaneParam)
    (hp : recenteredClip b (integerBox 2 ((K+4)*r)) P=finitePlaneModel r K p)
    (hq : recenteredClip b (integerBox 2 ((K+4)*r)) Q=finitePlaneModel r K q)
    {tau : ℝ} (htau : 0<tau)
    (hP : (((A∆P)∩TP).card : ℝ)≤cappedErrorTolerance M tau*(R : ℝ)^6)
    (hQ : (((A∆Q)∩TQ).card : ℝ)≤cappedErrorTolerance M tau*(r : ℝ)^6) :
    ((finitePlaneModel r K p∆finitePlaneModel r K q).card : ℝ)/(r : ℝ)^6<tau := by
  have h := recenteredClip_capped_normalized_disagreement b (integerBox 2 ((K+4)*r))
    A P Q TP TQ hr hcap hPcontain hQcontain htau hP hQ
  rwa [hp,hq] at h

/-- The common approximation tolerance is selected before all original cuts,
both model cuts, both radii and all anchors. -/
theorem exists_capped_two_model_coefficient_modulus (H epsilon : ℝ) (M : ℕ)
    (hH : 0≤H) (hepsilon : 0<epsilon) :
    ∃K r0 : ℕ,∃approximationTolerance : ℝ,
      1≤K ∧ 1≤r0 ∧ 0<approximationTolerance ∧
      (∀x : CoordinateSpace 2,symmetricEuclideanChart x∈openEuclideanCube (5*H+1) →
        x∈coordinateBox 2 K) ∧
      ∀(r R : ℕ)(b : Point 2)(A P Q TP TQ : Finset (Point 2))(p q : PlaneParam),
        r0≤r → R≤M*r → ‖p.1‖=1 → ‖q.1‖=1 →
        (∃x∈euclideanCube H,⟪p.1,x⟫_ℝ=p.2) →
        (∃x∈euclideanCube H,⟪q.1,x⟫_ℝ=q.2) →
        b • integerBox 2 ((K+4)*r)⊆TP →
        b • integerBox 2 ((K+4)*r)⊆TQ →
        recenteredClip b (integerBox 2 ((K+4)*r)) P=finitePlaneModel r K p →
        recenteredClip b (integerBox 2 ((K+4)*r)) Q=finitePlaneModel r K q →
        (((A∆P)∩TP).card : ℝ)≤approximationTolerance*(R : ℝ)^6 →
        (((A∆Q)∩TQ).card : ℝ)≤approximationTolerance*(r : ℝ)^6 →
        (∀i : Fin 5,|sourceCoefficient p.1 i-sourceCoefficient q.1 i|<epsilon) ∧
          |p.2-q.2|<epsilon := by
  obtain ⟨K,r0,tau,hK,hr0,htau,hcover,hmod⟩ :=
    exists_discrete_source_coefficient_modulus H epsilon hH hepsilon
  refine ⟨K,r0,cappedErrorTolerance M tau,hK,hr0,cappedErrorTolerance_pos M htau,hcover,?_⟩
  intro r R b A P Q TP TQ p q hr hcap hp hq hbp hbq hPC hQC hpid hqid hPE hQE
  have hdisagreement := finitePlaneModel_capped_normalized_disagreement
    b A P Q TP TQ K (hr0.trans hr) hcap hPC hQC p q hpid hqid htau hPE hQE
  exact hmod r hr p q hp hq hbp hbq hdisagreement

/-- Eta is fixed before the observation H, requested center error and radius
cap. The second input normal is allowed vertical; actual two-model errors
and the first bounded-center condition force it nonvertical. -/
theorem exists_capped_two_model_center_modulus (rho : ℝ) (hrho : 0≤rho) :
    ∃eta : ℝ,0<eta ∧
      (∀n∈dominantNormals rho,eta≤|normalGamma n|) ∧
      ∀(H epsilon : ℝ)(M : ℕ),0≤H → 0<epsilon →
        ∃K r0 : ℕ,∃approximationTolerance : ℝ,
          1≤K ∧ 1≤r0 ∧ 0<approximationTolerance ∧
          (∀x : CoordinateSpace 2,symmetricEuclideanChart x∈openEuclideanCube (5*H+1) →
            x∈coordinateBox 2 K) ∧
          ∀(r R : ℕ)(b : Point 2)(A P Q TP TQ : Finset (Point 2))(p q : PlaneParam),
            r0≤r → R≤M*r → p.1∈dominantNormals rho → ‖q.1‖=1 →
            (∃x∈euclideanCube H,⟪p.1,x⟫_ℝ=p.2) →
            (∃x∈euclideanCube H,⟪q.1,x⟫_ℝ=q.2) →
            b • integerBox 2 ((K+4)*r)⊆TP →
            b • integerBox 2 ((K+4)*r)⊆TQ →
            recenteredClip b (integerBox 2 ((K+4)*r)) P=finitePlaneModel r K p →
            recenteredClip b (integerBox 2 ((K+4)*r)) Q=finitePlaneModel r K q →
            (((A∆P)∩TP).card : ℝ)≤approximationTolerance*(R : ℝ)^6 →
            (((A∆Q)∩TQ).card : ℝ)≤approximationTolerance*(r : ℝ)^6 →
              eta/2< |normalGamma q.1| ∧ normalGamma p.1≠0 ∧ normalGamma q.1≠0 ∧
              dist (normalCenter p.1) (normalCenter q.1)<epsilon ∧
              (∀j : Fin 2,|(normalCenter p.1).1 j|≤2*rho ∧ |(normalCenter p.1).2 j|≤2*rho) ∧
              (∀j : Fin 2,|(normalCenter q.1).1 j|≤2*rho+epsilon ∧
                |(normalCenter q.1).2 j|≤2*rho+epsilon) := by
  obtain ⟨eta,heta,hfloor,hmod⟩ := exists_discrete_characteristic_center_modulus rho hrho
  refine ⟨eta,heta,hfloor,?_⟩
  intro H epsilon M hH hepsilon
  obtain ⟨K,r0,tau,hK,hr0,htau,hcover,hcenter⟩ := hmod H epsilon hH hepsilon
  refine ⟨K,r0,cappedErrorTolerance M tau,hK,hr0,cappedErrorTolerance_pos M htau,hcover,?_⟩
  intro r R b A P Q TP TQ p q hr hcap hp hq hbp hbq hPC hQC hpid hqid hPE hQE
  have hdisagreement := finitePlaneModel_capped_normalized_disagreement
    b A P Q TP TQ K (hr0.trans hr) hcap hPC hQC p q hpid hqid htau hPE hQE
  exact hcenter r hr p q hp hq hbp hbq hdisagreement

/-- Actual noncommutative two-center word concatenation. -/
theorem leftWordBall_two_center_subset {m : ℕ} (a b : Point m) (D L : ℕ)
    (hb : b∈leftWordBall a D) :
    leftWordBall b L⊆leftWordBall a (D+L) := by
  intro x hx
  have hab := (mem_leftWordBall a b).mp hb
  have hbx := (mem_leftWordBall b x).mp hx
  have h := mul_mem_wordBall hab hbx
  have he : (a⁻¹*b)*(b⁻¹*x)=a⁻¹*x := by
    simp only [mul_assoc,mul_inv_cancel_left]
  rw [he] at h
  exact (mem_leftWordBall a x).mpr h

/-- A concrete parent-box guard supplies the observation containment used
above. No collar is silently identified with a smaller model region. -/
theorem observation_subset_parent_box
    (a b : Point 2) (r K D parentBoxRadius : ℕ) (hr : 1≤r)
    (hb : b∈leftWordBall a D)
    (hguard : D+14*((K+4)*r)≤parentBoxRadius) :
    b • integerBox 2 ((K+4)*r)⊆a • integerBox 2 parentBoxRadius := by
  have hL : 1≤(K+4)*r := by
    simpa only [one_mul] using Nat.mul_le_mul (by omega : 1≤K+4) hr
  have hParent : 1≤parentBoxRadius := by omega
  have houter : b • integerBox 2 ((K+4)*r)⊆leftWordBall b (14*((K+4)*r)) :=
    (source_integer_box_geometry b hL).2.1
  have hshift := leftWordBall_two_center_subset a b D (14*((K+4)*r)) hb
  intro x hx
  have hsmall := hshift (houter hx)
  have hbig : x∈leftWordBall a parentBoxRadius :=
    (mem_leftWordBall a x).mpr (wordBall_mono hguard ((mem_leftWordBall a x).mp hsmall))
  exact (source_integer_box_geometry a hParent).1 hbig

theorem observation_subset_child_box {m : ℕ}
    (b : Point m) (r K childBoxRadius : ℕ)
    (hguard : (K+4)*r≤childBoxRadius) :
    b • integerBox m ((K+4)*r)⊆b • integerBox m childBoxRadius := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_smul_finset.mp hx
  exact Finset.mem_smul_finset.mpr ⟨y,integerBox_monotone hguard hy,rfl⟩

end
end RicciVerification.L1TwoModelPlaneComparison
end

#print axioms RicciVerification.L1TwoModelPlaneComparison.mem_recenteredCut
#print axioms RicciVerification.L1TwoModelPlaneComparison.recenteredClip
#print axioms RicciVerification.L1TwoModelPlaneComparison.mem_recenteredClip
#print axioms RicciVerification.L1TwoModelPlaneComparison.smul_recenteredClip
#print axioms RicciVerification.L1TwoModelPlaneComparison.recenteredClip_eq_recentered_restriction
#print axioms RicciVerification.L1TwoModelPlaneComparison.recenteredClip_planar_eq_filter
#print axioms RicciVerification.L1TwoModelPlaneComparison.recenteredClip_planar_eq_finitePlaneModel
#print axioms RicciVerification.L1TwoModelPlaneComparison.recenteredClip_disagreement_card
#print axioms RicciVerification.L1TwoModelPlaneComparison.restricted_disagreement_triangle
#print axioms RicciVerification.L1TwoModelPlaneComparison.recenteredClip_disagreement_le_two_errors
#print axioms RicciVerification.L1TwoModelPlaneComparison.cappedErrorTolerance
#print axioms RicciVerification.L1TwoModelPlaneComparison.cappedErrorTolerance_pos
#print axioms RicciVerification.L1TwoModelPlaneComparison.capped_sixth_power
#print axioms RicciVerification.L1TwoModelPlaneComparison.capped_two_errors_normalized_lt
#print axioms RicciVerification.L1TwoModelPlaneComparison.recenteredClip_capped_normalized_disagreement
#print axioms RicciVerification.L1TwoModelPlaneComparison.finitePlaneModel_capped_normalized_disagreement
#print axioms RicciVerification.L1TwoModelPlaneComparison.exists_capped_two_model_coefficient_modulus
#print axioms RicciVerification.L1TwoModelPlaneComparison.exists_capped_two_model_center_modulus
#print axioms RicciVerification.L1TwoModelPlaneComparison.leftWordBall_two_center_subset
#print axioms RicciVerification.L1TwoModelPlaneComparison.observation_subset_parent_box
#print axioms RicciVerification.L1TwoModelPlaneComparison.observation_subset_child_box
