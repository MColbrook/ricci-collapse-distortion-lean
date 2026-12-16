module

public import RicciVerification.L1OrientedPlaneStability
public import RicciVerification.L1CharacteristicCenterStability
public import RicciVerification.HeisenbergHalfspaceTileSampling
public import RicciVerification.HeisenbergFiniteRegionLift
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega

/-! Uniform actual finite-plane sampling and discrete local-L1 fidelity.

This implements a separately credited unexecuted mathematical_review AI
draft, with primary elaboration fixes as recorded. The author participated
in the authored sampling, coordinate/CLE-Haar, plane/center and NY/CK
suppliers and is excluded from independent review of these bodies and
those imported authored implementations. No Lean, native command, SSH,
logs, kernel replay or Comparator were run by the draft author.

The actual chart is CLE after the actual symmetric shear. Its pushforward
of ordinary product coordinate volume is DERIVED to be a fixed positive
NNReal multiple of Euclidean5 volume, from canonical Haar uniqueness and
the owned exact measure-preserving symmetric chart. No isometry or
measure-preserving property of the arbitrary CLE is assumed.

Plane parameters have actual unit Euclidean normals. Sampling uses the
literal normalized lattice tile index, with the original signed central
floor/shear correction. Variable parameters converging to a unit plane and
natural radii tending to infinity give local indicator convergence off the
proved null limiting plane. Dominated convergence pays actual local L1.
Compactness then DERIVES uniform sampling on bounded plane families.

For Euclidean inner cube H the inverse chart of a containing compact ball
constructs one actual source coordinateBox(2,K), before the planes. The
finite model at natural radius r is the actual finiteHalfcut clipped to
integerBox(2,(K+4)*r). Exact index localization identifies its lift on the
source box. The model is also identified with the existing actual
symmetricPlanarBoxCut, with horizontal coefficients r^-1 and central r^-2.
True fine-tile mass, not ideal/coarse-cell equality, gives normalized
discrete disagreement card/r^6.

A same-radius finite-model disagreement bound therefore implies the actual
Euclidean plane/coefficient and characteristic-center moduli, with explicit
inner/outer observation guards. All constants/radius thresholds precede
both planes. A finite same-cut symmetric-difference triangle is also paid.

This supplies no mixed-radius ancestor/descendant reparametrization, bound
for arbitrary unnormalized degenerate planes, bad-profile preservation,
Carleson prevalence, graph corona or critical H5 NY endpoint. Any later
source-regularity application must fit these FIXED clipping constants into
the original 14R window at its actual microscopic scales.

Owned exact tiling/sampling, Haar/hyperplane, compactness, plane and center
suppliers retain their separate author/primary-fix provenance. Canonical
Haar uniqueness, measurable equivalences, Bochner/DCT, compact subsequences,
finite sums, scalar order and proof-producing tactics retain the pinned
Lean/Mathlib/TauCeti original authorship and Apache 2.0 licenses. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option Elab.async false

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators Pointwise symmDiff NNReal ENNReal RealInnerProductSpace InnerProductSpace
namespace RicciVerification.L1UniformPlaneTileSampling
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.L1OrientedPlaneStability
open RicciVerification.L1CharacteristicCenterStability
open RicciVerification.HeisenbergCoordinateMeasure
open RicciVerification.HeisenbergCoordinateBoxes
open RicciVerification.HeisenbergCoordinateBoxContainment
open RicciVerification.HeisenbergCoordinateBoxApproximation
open RicciVerification.HeisenbergFiniteRegionLift
open RicciVerification.HeisenbergHalfspaceTileSampling
open RicciVerification.HeisenbergSymmetricCoordinates
open RicciVerification.HeisenbergSymmetricMeasure
open RicciVerification.HeisenbergTileRightAction
open RicciVerification.HeisenbergTileLift
open RicciVerification.HeisenbergTileIndexLocalization
attribute [local instance] Classical.propDecidable

def symmetricEuclideanChart : CoordinateSpace 2≃ₜPlaneSpace :=
  (symmetricCoordinateHomeomorph 2).trans
    RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv.toHomeomorph

theorem symmetricEuclideanChart_apply (x : CoordinateSpace 2) :
    symmetricEuclideanChart x=
      RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv (toSymmetric x) := rfl

/-- A fixed positive scale is DERIVED from actual additive Haar measures. -/
theorem exists_symmetricEuclidean_haar_scale :
    ∃c : ℝ≥0,0<c ∧ MeasurePreserving symmetricEuclideanChart
      (volume : Measure (CoordinateSpace 2)) (c • (volume : Measure PlaneSpace)) := by
  letI : IsAddHaarMeasure (volume : Measure (CoordinateSpace 2)) :=
    RicciVerification.EuclideanAELineClassification.coordinateVolume_isAddHaarMeasure 2
  let e := RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv
  letI : IsAddHaarMeasure ((volume : Measure (CoordinateSpace 2)).map e) :=
    e.isAddHaarMeasure_map _
  let c : ℝ≥0 := addHaarScalarFactor
    ((volume : Measure (CoordinateSpace 2)).map e) (volume : Measure PlaneSpace)
  have hc : 0<c := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have he : MeasurePreserving e (volume : Measure (CoordinateSpace 2))
      (c • (volume : Measure PlaneSpace)) :=
    ⟨e.continuous.measurable,isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨c,hc,?_⟩
  change MeasurePreserving
    (fun x : CoordinateSpace 2 =>
      RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv (toSymmetric x))
    (volume : Measure (CoordinateSpace 2)) (c • (volume : Measure PlaneSpace))
  exact he.comp (toSymmetric_measurePreserving 2)

theorem symmetricEuclidean_integral_scale
    (c : ℝ≥0) (hc : MeasurePreserving symmetricEuclideanChart
      (volume : Measure (CoordinateSpace 2)) (c • (volume : Measure PlaneSpace)))
    (f : PlaneSpace→ℝ) :
    (∫x : CoordinateSpace 2,f (symmetricEuclideanChart x) ∂volume)=
      (c : ℝ)*(∫y : PlaneSpace,f y ∂volume) := by
  simpa only [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul] using
    hc.integral_comp symmetricEuclideanChart.toMeasurableEquiv.measurableEmbedding f

/-- The source observation box is constructed from an actual inverse image
of a compact Euclidean ball, before all plane parameters. -/
theorem exists_source_observation_box (H : ℝ) (hH : 0≤H) :
    ∃K : ℕ,1≤K ∧ ∀x : CoordinateSpace 2,
      symmetricEuclideanChart x∈openEuclideanCube (5*H+1) → x∈coordinateBox 2 K := by
  have hcompact : IsCompact
      (symmetricEuclideanChart.symm '' Metric.closedBall (0 : PlaneSpace) (5*(5*H+1))) :=
    (isCompact_closedBall (0 : PlaneSpace) (5*(5*H+1))).image
      symmetricEuclideanChart.symm.continuous
  obtain ⟨K,hK,hcover⟩ := isCompact_subset_coordinateBox hcompact
  refine ⟨K,hK,?_⟩
  intro x hx
  have hclosed : symmetricEuclideanChart x∈euclideanCube (5*H+1) :=
    fun i => (hx i).le
  have hnorm := euclideanCube_norm_le (5*H+1) (by positivity)
    (symmetricEuclideanChart x) hclosed
  apply hcover
  refine ⟨symmetricEuclideanChart x,?_,symmetricEuclideanChart.symm_apply_apply x⟩
  simpa only [Metric.mem_closedBall,dist_zero_right] using hnorm

def pullbackFunctional (n : PlaneSpace) : CoordinateSpace 2→L[ℝ]ℝ :=
  (innerSL ℝ n).comp
    RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv.toContinuousLinearMap

theorem pullbackFunctional_apply (n : PlaneSpace) (x : CoordinateSpace 2) :
    pullbackFunctional n x=
      ⟪n,RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv x⟫_ℝ := rfl

theorem pullbackFunctional_ne_zero (n : PlaneSpace) (hn : n≠0) :
    pullbackFunctional n≠0 := by
  intro hf
  have h := congrArg (fun f : CoordinateSpace 2→L[ℝ]ℝ =>
    f (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv.symm n)) hf
  change ⟪n,RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv
    (RicciVerification.EuclideanAELineClassification.coordinateEuclideanEquiv.symm n)⟫_ℝ=0 at h
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact hn (inner_self_eq_zero.mp h)

def pulledIndicator (p : PlaneParam) : CoordinateSpace 2→ℝ :=
  (symmetricHalfspace (pullbackFunctional p.1) p.2).indicator (fun _ => (1 : ℝ))

theorem pulledIndicator_chart (p : PlaneParam) (x : CoordinateSpace 2) :
    pulledIndicator p x=planeIndicator p (symmetricEuclideanChart x) := rfl

theorem integrableOn_pulledIndicator (p : PlaneParam) (K : ℕ) :
    IntegrableOn (pulledIndicator p) (coordinateBox 2 K)
      (volume : Measure (CoordinateSpace 2)) :=
  (integrableOn_const (C:=(1 : ℝ)) (coordinateBox_volume_ne_top 2 K)).indicator
    (measurableSet_symmetricHalfspace (pullbackFunctional p.1) p.2)

def planeSample (r : ℝ) (p : PlaneParam) : CoordinateSpace 2→ℝ :=
  sampledHalfspace r (pullbackFunctional p.1) p.2

def samplingError (K r : ℕ) (p : PlaneParam) : ℝ :=
  ∫x in coordinateBox 2 K,‖planeSample (r : ℝ) p x-pulledIndicator p x‖ ∂volume

def sourcePairError (K : ℕ) (p q : PlaneParam) : ℝ :=
  ∫x in coordinateBox 2 K,‖pulledIndicator p x-pulledIndicator q x‖ ∂volume

def finitePlaneModel (r K : ℕ) (p : PlaneParam) : Finset (Point 2) :=
  finiteHalfcut (r : ℝ) ((K+4)*r) (pullbackFunctional p.1) p.2

theorem finitePlaneModel_subset (r K : ℕ) (p : PlaneParam) :
    finitePlaneModel r K p⊆integerBox 2 ((K+4)*r) :=
  Finset.filter_subset _ _

theorem finitePlaneModel_eq_planar (r K : ℕ) (p : PlaneParam) :
    finitePlaneModel r K p=
      symmetricPlanarBoxCut
        (fun j => (r : ℝ)⁻¹*pullbackFunctional p.1 (basisX j))
        (fun j => (r : ℝ)⁻¹*pullbackFunctional p.1 (basisY j))
        (((r : ℝ)⁻¹)^2*pullbackFunctional p.1 basisZ) (-p.2)
        (1 : Point 2) ((K+4)*r) :=
  finiteHalfcut_eq_symmetricPlanarBoxCut (r : ℝ) ((K+4)*r) (pullbackFunctional p.1) p.2

theorem finitePlaneModel_lift_eq_sample {r : ℕ} (hr : 1≤r)
    (K : ℕ) (p : PlaneParam) (x : CoordinateSpace 2) (hx : x∈coordinateBox 2 K) :
    scaledCutFunction (r : ℝ) (finitePlaneModel r K p) x=planeSample (r : ℝ) p x := by
  have hb := (mem_coordinateBox x).mp hx
  have hindex : scaledTileIndex (r : ℝ) x∈integerBox 2 ((K+4)*r) := by
    change coordinateTileIndex
      (RicciVerification.HeisenbergCoordinateDilation.coordinateDilation (r : ℝ) x)∈
        integerBox 2 ((K+4)*r)
    exact coordinateTileIndex_mem_integerBox hr K x hb.1 hb.2.1 hb.2.2
  exact finiteHalfcut_lift_eq_sampled (r : ℝ) ((K+4)*r) (pullbackFunctional p.1) p.2 x hindex

theorem integrableOn_planeSample {r : ℕ} (hr : 1≤r) (K : ℕ) (p : PlaneParam) :
    IntegrableOn (planeSample (r : ℝ) p) (coordinateBox 2 K)
      (volume : Measure (CoordinateSpace 2)) :=
  sampledHalfspace_integrableOn_box hr K (pullbackFunctional p.1) p.2

theorem planeSample_difference_le_one (r : ℝ) (p : PlaneParam) (x : CoordinateSpace 2) :
    ‖planeSample r p x-pulledIndicator p x‖≤1 :=
  sampledHalfspace_difference_norm_le_one r (pullbackFunctional p.1) p.2 x

/-- Variable unit-plane parameters and actual lattice radii converge jointly.
Only the LIMIT normal must be nonzero for the null-plane argument. -/
theorem samplingError_tendsto_varying (K : ℕ) (r : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (p : ℕ→PlaneParam) (p0 : PlaneParam)
    (hp : Tendsto p atTop (𝓝 p0)) (hp0 : p0.1≠0) :
    Tendsto (fun j => samplingError K (r j) (p j)) atTop (𝓝 (0 : ℝ)) := by
  have hnull := symmetricLevel_null (pullbackFunctional p0.1)
    (pullbackFunctional_ne_zero p0.1 hp0) p0.2
  have hoff : ∀ᵐ x : CoordinateSpace 2 ∂volume,
      pullbackFunctional p0.1 (toSymmetric x)≠p0.2 :=
    measure_eq_zero_iff_ae_notMem.mp hnull
  have hpoint :
      ∀ᵐ x : CoordinateSpace 2 ∂volume.restrict (coordinateBox 2 K),
        Tendsto (fun j => ‖planeSample (r j : ℝ) (p j) x-pulledIndicator (p j) x‖)
          atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae hoff] with x hx
    have hsample : Tendsto
        (fun j => symmetricEuclideanChart (sampledPoint (r j : ℝ) x))
        atTop (𝓝 (symmetricEuclideanChart x)) :=
      (symmetricEuclideanChart.continuous.tendsto x).comp (sampledPoint_tendsto r hr hrTop x)
    have hconstant : Tendsto (fun _j : ℕ => symmetricEuclideanChart x)
        atTop (𝓝 (symmetricEuclideanChart x)) := tendsto_const_nhds
    have hvs : Tendsto
        (fun j => ⟪(p j).1,symmetricEuclideanChart (sampledPoint (r j : ℝ) x)⟫_ℝ-(p j).2)
        atTop (𝓝 (⟪p0.1,symmetricEuclideanChart x⟫_ℝ-p0.2)) :=
      (((continuous_fst.tendsto p0).comp hp).inner hsample).sub ((continuous_snd.tendsto p0).comp hp)
    have hva : Tendsto
        (fun j => ⟪(p j).1,symmetricEuclideanChart x⟫_ℝ-(p j).2)
        atTop (𝓝 (⟪p0.1,symmetricEuclideanChart x⟫_ℝ-p0.2)) :=
      (((continuous_fst.tendsto p0).comp hp).inner hconstant).sub ((continuous_snd.tendsto p0).comp hp)
    have hne : ⟪p0.1,symmetricEuclideanChart x⟫_ℝ-p0.2≠0 := by
      apply sub_ne_zero.mpr
      simpa only [pullbackFunctional_apply,symmetricEuclideanChart_apply] using hx
    have hsi := scalar_indicator_tendsto _ _ hvs hne
    have hai := scalar_indicator_tendsto _ _ hva hne
    have hs : Tendsto (fun j => planeSample (r j : ℝ) (p j) x) atTop
        (𝓝 (pulledIndicator p0 x)) := by
      simpa only [planeSample,sampledHalfspace,pullbackFunctional_apply,
        symmetricEuclideanChart_apply,pulledIndicator,symmetricHalfspace,
        Set.indicator_apply,Set.mem_setOf_eq,sub_pos] using hsi
    have ha : Tendsto (fun j => pulledIndicator (p j) x) atTop
        (𝓝 (pulledIndicator p0 x)) := by
      simpa only [pulledIndicator_chart,planeIndicator,orientedHalfspace,
        Set.indicator_apply,Set.mem_setOf_eq,sub_pos] using hai
    simpa only [sub_self,norm_zero] using (hs.sub ha).norm
  have hlim : Tendsto
      (fun j => ∫x in coordinateBox 2 K,
        ‖planeSample (r j : ℝ) (p j) x-pulledIndicator (p j) x‖ ∂volume)
      atTop (𝓝 (∫_x in coordinateBox 2 K,(0 : ℝ) ∂volume)) := by
    apply tendsto_integral_of_dominated_convergence
      (μ:=(volume : Measure (CoordinateSpace 2)).restrict (coordinateBox 2 K))
      (fun _x : CoordinateSpace 2 => (1 : ℝ))
    · intro j
      exact ((integrableOn_planeSample (hr j) K (p j)).sub
        (integrableOn_pulledIndicator (p j) K)).norm.aestronglyMeasurable
    · exact integrableOn_const (C:=(1 : ℝ)) (coordinateBox_volume_ne_top 2 K)
    · intro j
      exact Eventually.of_forall (fun x => by
        simpa only [norm_norm] using planeSample_difference_le_one (r j : ℝ) (p j) x)
    · exact hpoint
  simpa only [samplingError,integral_zero] using hlim

/-- The bounded family is compact and actual sampling errors are uniformly
small. This uniformity is derived, not assumed in a varying-plane hypothesis. -/
theorem exists_uniform_sampling_radius (K : ℕ) (L epsilon : ℝ)
    (hL : 0≤L) (hepsilon : 0<epsilon) :
    ∃r0 : ℕ,1≤r0 ∧ ∀r : ℕ,r0≤r →
      ∀p∈normalizedFamily L,samplingError K r p<epsilon := by
  classical
  by_contra hfailure
  have hex (N : ℕ) :
      ∃r : ℕ,max N 1≤r ∧ ∃p∈normalizedFamily L,epsilon≤samplingError K r p := by
    by_contra hnone
    apply hfailure
    refine ⟨max N 1,le_max_right _ _,?_⟩
    intro r hr p hp
    by_contra hh
    exact hnone ⟨r,hr,p,hp,le_of_not_gt hh⟩
  choose r hr p hp hbad using hex
  have hr1 (j : ℕ) : 1≤r j := (le_max_right j 1).trans (hr j)
  have hrtop : Tendsto r atTop atTop := by
    apply tendsto_atTop.2
    intro N
    exact (eventually_ge_atTop N).mono
      (fun j hj => hj.trans ((le_max_left j 1).trans (hr j)))
  obtain ⟨p0,hp0,phi,hphi,hpPhi⟩ :=
    (isCompact_normalizedFamily L).tendsto_subseq hp
  have hn0 : p0.1≠0 := by
    intro hz
    have hnorm := hp0.1
    rw [hz,norm_zero] at hnorm
    norm_num at hnorm
  have hlim := samplingError_tendsto_varying K (r∘phi)
    (fun j => hr1 (phi j)) (hrtop.comp hphi.tendsto_atTop) (p∘phi) p0 hpPhi hn0
  have hevent : ∀ᶠ j : ℕ in atTop,samplingError K (r (phi j)) (p (phi j))<epsilon :=
    hlim.eventually (Iio_mem_nhds hepsilon)
  obtain ⟨j,hj⟩ := hevent.exists
  exact (not_lt_of_ge (hbad (phi j))) hj

/-- Exact true fine-tile disagreement mass in homogeneous dimension six. -/
theorem integral_scaledCut_difference {r : ℝ} (hr : 0<r)
    (A B : Finset (Point 2)) :
    (∫x : CoordinateSpace 2,
      ‖scaledCutFunction r A x-scaledCutFunction r B x‖ ∂volume)=
        ((A∆B).card : ℝ)/r^6 := by
  have hpoint (x : CoordinateSpace 2) :
      ‖scaledCutFunction r A x-scaledCutFunction r B x‖=
        ‖scaledCutFunction r (A∆B) x‖ := by
    rw [scaledCutFunction_apply,scaledCutFunction_apply,scaledCutFunction_apply]
    by_cases ha : coordinateTileIndex
        (RicciVerification.HeisenbergCoordinateDilation.coordinateDilation r x)∈A <;>
      by_cases hb : coordinateTileIndex
        (RicciVerification.HeisenbergCoordinateDilation.coordinateDilation r x)∈B <;>
      norm_num [cutIndicator,Finset.mem_symmDiff,ha,hb]
  calc
    _=(∫x : CoordinateSpace 2,‖scaledCutFunction r (A∆B) x‖ ∂volume) :=
      integral_congr_ae (Eventually.of_forall hpoint)
    _=(r^6)⁻¹*((A∆B).card : ℝ) := by
      have h := integral_norm_scaledRegionLift (m:=2) hr (A∆B) (fun _ => (1 : ℝ))
      simpa only [scaledCutFunction,show 2*2+2=6 by decide,abs_one,Finset.sum_const,
        nsmul_eq_mul,mul_one] using h
    _=_ := by ring

theorem sampled_pair_error_le_card {r : ℕ} (hr : 1≤r) (K : ℕ) (p q : PlaneParam) :
    (∫x in coordinateBox 2 K,‖planeSample (r : ℝ) p x-planeSample (r : ℝ) q x‖ ∂volume)≤
      ((finitePlaneModel r K p∆finitePlaneModel r K q).card : ℝ)/(r : ℝ)^6 := by
  have hrR : 0<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  have heq :
      (fun x => ‖planeSample (r : ℝ) p x-planeSample (r : ℝ) q x‖)=ᵐ[
        (volume : Measure (CoordinateSpace 2)).restrict (coordinateBox 2 K)]
      (fun x => ‖scaledCutFunction (r : ℝ) (finitePlaneModel r K p) x-
        scaledCutFunction (r : ℝ) (finitePlaneModel r K q) x‖) := by
    filter_upwards [ae_restrict_mem (measurableSet_coordinateBox 2 K)] with x hx
    rw [finitePlaneModel_lift_eq_sample hr K p x hx,finitePlaneModel_lift_eq_sample hr K q x hx]
  rw [integral_congr_ae heq]
  calc
    _≤∫x : CoordinateSpace 2,
        ‖scaledCutFunction (r : ℝ) (finitePlaneModel r K p) x-
          scaledCutFunction (r : ℝ) (finitePlaneModel r K q) x‖ ∂volume :=
      setIntegral_le_integral
        ((integrable_scaledCutFunction hrR _).sub (integrable_scaledCutFunction hrR _)).norm
        (Eventually.of_forall (fun _ => norm_nonneg _))
    _=_ := integral_scaledCut_difference hrR _ _

theorem sourcePairError_le_sampling_and_card {r : ℕ} (hr : 1≤r)
    (K : ℕ) (p q : PlaneParam) :
    sourcePairError K p q≤samplingError K r p+samplingError K r q+
      ((finitePlaneModel r K p∆finitePlaneModel r K q).card : ℝ)/(r : ℝ)^6 := by
  have hep := ((integrableOn_planeSample hr K p).sub (integrableOn_pulledIndicator p K)).norm
  have heq := ((integrableOn_planeSample hr K q).sub (integrableOn_pulledIndicator q K)).norm
  have hem := ((integrableOn_planeSample hr K p).sub (integrableOn_planeSample hr K q)).norm
  have het := ((integrableOn_pulledIndicator p K).sub (integrableOn_pulledIndicator q K)).norm
  have htriangle (x : CoordinateSpace 2) :
      ‖pulledIndicator p x-pulledIndicator q x‖≤
        ‖planeSample (r : ℝ) p x-pulledIndicator p x‖+
          (‖planeSample (r : ℝ) p x-planeSample (r : ℝ) q x‖+
            ‖planeSample (r : ℝ) q x-pulledIndicator q x‖) := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub
      (pulledIndicator p x) (planeSample (r : ℝ) p x) (pulledIndicator q x)
    have h2 := norm_sub_le_norm_sub_add_norm_sub
      (planeSample (r : ℝ) p x) (planeSample (r : ℝ) q x) (pulledIndicator q x)
    have h := h1.trans (add_le_add le_rfl h2)
    have hrev : ‖pulledIndicator p x-planeSample (r : ℝ) p x‖=
        ‖planeSample (r : ℝ) p x-pulledIndicator p x‖ := norm_sub_rev _ _
    simpa only [hrev] using h
  have hi := integral_mono_ae het (hep.add (hem.add heq))
    (Eventually.of_forall htriangle)
  have hbound := sampled_pair_error_le_card hr K p q
  change (∫x in coordinateBox 2 K,‖pulledIndicator p x-pulledIndicator q x‖ ∂volume)≤_ at hi
  simp only [Pi.add_apply,Pi.sub_apply] at hep hem heq het hi
  have hinner : IntegrableOn
      (fun x : CoordinateSpace 2 =>
        ‖planeSample (r : ℝ) p x-planeSample (r : ℝ) q x‖+
          ‖planeSample (r : ℝ) q x-pulledIndicator q x‖)
      (coordinateBox 2 K) (volume : Measure (CoordinateSpace 2)) := hem.add heq
  rw [integral_add hep hinner,integral_add hem heq] at hi
  change sourcePairError K p q≤samplingError K r p+
    ((∫x in coordinateBox 2 K,‖planeSample (r : ℝ) p x-planeSample (r : ℝ) q x‖ ∂volume)+
      samplingError K r q) at hi
  linarith only [hi,hbound]

/-- Actual chart/Haar comparison on a guarded observation set. The scalar
factor is the derived Haar factor, not an isometry normalization. -/
theorem euclidean_pairError_le_source
    (c : ℝ≥0) (hc : MeasurePreserving symmetricEuclideanChart
      (volume : Measure (CoordinateSpace 2)) (c • (volume : Measure PlaneSpace)))
    (U : Set PlaneSpace) (hU : MeasurableSet U) (K : ℕ)
    (hcover : ∀x : CoordinateSpace 2,symmetricEuclideanChart x∈U → x∈coordinateBox 2 K)
    (p q : PlaneParam) :
    (c : ℝ)*(∫y in U,‖planeIndicator p y-planeIndicator q y‖ ∂volume)≤
      sourcePairError K p q := by
  let f : PlaneSpace→ℝ := fun y => ‖planeIndicator p y-planeIndicator q y‖
  let g : PlaneSpace→ℝ := U.indicator f
  have hfm : Measurable f := ((measurable_planeIndicator p).sub
    (measurable_planeIndicator q)).norm
  have hgm : Measurable (fun x : CoordinateSpace 2 => g (symmetricEuclideanChart x)) :=
    (hfm.indicator hU).comp symmetricEuclideanChart.continuous.measurable
  have hK := measurableSet_coordinateBox 2 K
  have hone : Integrable ((coordinateBox 2 K).indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)))
      (volume : Measure (CoordinateSpace 2)) :=
    (integrableOn_const (C:=(1 : ℝ)) (coordinateBox_volume_ne_top 2 K)).integrable_indicator hK
  have hgBound (x : CoordinateSpace 2) :
      ‖g (symmetricEuclideanChart x)‖≤(coordinateBox 2 K).indicator
        (fun _ : CoordinateSpace 2 => (1 : ℝ)) x := by
    by_cases hx : symmetricEuclideanChart x∈U
    · have hxK := hcover x hx
      simpa only [g,f,Set.indicator_of_mem hx,Set.indicator_of_mem hxK,norm_norm] using
        planeIndicator_difference_le_one p q (symmetricEuclideanChart x)
    · by_cases hxK : x∈coordinateBox 2 K <;>
        simp only [g,Set.indicator_of_notMem hx,Set.indicator_apply,hxK,ite_true,ite_false,norm_zero] <;>
        norm_num
  have hgi : Integrable (fun x : CoordinateSpace 2 => g (symmetricEuclideanChart x))
      (volume : Measure (CoordinateSpace 2)) :=
    hone.mono' hgm.aestronglyMeasurable (Eventually.of_forall hgBound)
  have hdi : IntegrableOn
      (fun x : CoordinateSpace 2 => ‖pulledIndicator p x-pulledIndicator q x‖)
      (coordinateBox 2 K) (volume : Measure (CoordinateSpace 2)) :=
    ((integrableOn_pulledIndicator p K).sub (integrableOn_pulledIndicator q K)).norm
  have hright : Integrable ((coordinateBox 2 K).indicator
      (fun x : CoordinateSpace 2 => ‖pulledIndicator p x-pulledIndicator q x‖))
      (volume : Measure (CoordinateSpace 2)) := hdi.integrable_indicator hK
  have hpoint (x : CoordinateSpace 2) :
      g (symmetricEuclideanChart x)≤(coordinateBox 2 K).indicator
        (fun z => ‖pulledIndicator p z-pulledIndicator q z‖) x := by
    by_cases hx : symmetricEuclideanChart x∈U
    · have hxK := hcover x hx
      simpa only [g,f,Set.indicator_of_mem hx,Set.indicator_of_mem hxK,pulledIndicator_chart] using
        (le_refl (‖planeIndicator p (symmetricEuclideanChart x)-
          planeIndicator q (symmetricEuclideanChart x)‖))
    · by_cases hxK : x∈coordinateBox 2 K
      · simpa only [g,Set.indicator_of_notMem hx,Set.indicator_of_mem hxK] using
          norm_nonneg (pulledIndicator p x-pulledIndicator q x)
      · simp only [g,Set.indicator_of_notMem hx,Set.indicator_of_notMem hxK,le_refl]
  have hi := integral_mono hgi hright hpoint
  have hleft :
      (∫x : CoordinateSpace 2,g (symmetricEuclideanChart x) ∂volume)=
        (c : ℝ)*(∫y in U,‖planeIndicator p y-planeIndicator q y‖ ∂volume) := by
    rw [symmetricEuclidean_integral_scale c hc]
    dsimp only [g,f]
    rw [integral_indicator hU]
  have hrightEq :
      (∫x : CoordinateSpace 2,(coordinateBox 2 K).indicator
        (fun z => ‖pulledIndicator p z-pulledIndicator q z‖) x ∂volume)=
        sourcePairError K p q := by
    rw [integral_indicator hK]
    rfl
  rwa [hleft,hrightEq] at hi

/-- All observation constants precede BOTH planes and the lattice radius.
The source guard and literal clipping radius are part of the conclusion. -/
theorem exists_discrete_plane_fidelity_modulus (H epsilon : ℝ)
    (hH : 0≤H) (hepsilon : 0<epsilon) :
    ∃K r0 : ℕ,∃tau : ℝ,1≤K ∧ 1≤r0 ∧ 0<tau ∧
      (∀x : CoordinateSpace 2,symmetricEuclideanChart x∈openEuclideanCube (5*H+1) →
        x∈coordinateBox 2 K) ∧
      ∀r : ℕ,r0≤r → ∀p q : PlaneParam,‖p.1‖=1 → ‖q.1‖=1 →
        (∃x∈euclideanCube H,⟪p.1,x⟫_ℝ=p.2) →
        (∃x∈euclideanCube H,⟪q.1,x⟫_ℝ=q.2) →
        ((finitePlaneModel r K p∆finitePlaneModel r K q).card : ℝ)/(r : ℝ)^6<tau →
        (∫y in openEuclideanCube (5*H+1),
          ‖planeIndicator p y-planeIndicator q y‖ ∂volume)<epsilon := by
  obtain ⟨c,hcPos,hc⟩ := exists_symmetricEuclidean_haar_scale
  have hcR : 0<(c : ℝ) := by exact_mod_cast hcPos
  obtain ⟨K,hK,hcover⟩ := exists_source_observation_box H hH
  have hsample : 0<(c : ℝ)*epsilon/8 := by positivity
  obtain ⟨r0,hr0,huniform⟩ :=
    exists_uniform_sampling_radius K (5*H) ((c : ℝ)*epsilon/8) (by positivity) hsample
  refine ⟨K,r0,(c : ℝ)*epsilon/4,hK,hr0,by positivity,hcover,?_⟩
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

/-- The actual five SOURCE coefficients, not arbitrary Euclidean components,
are uniformly controlled by normalized finite lattice disagreement. -/
theorem exists_discrete_source_coefficient_modulus (H epsilon : ℝ)
    (hH : 0≤H) (hepsilon : 0<epsilon) :
    ∃K r0 : ℕ,∃tau : ℝ,1≤K ∧ 1≤r0 ∧ 0<tau ∧
      (∀x : CoordinateSpace 2,symmetricEuclideanChart x∈openEuclideanCube (5*H+1) →
        x∈coordinateBox 2 K) ∧
      ∀r : ℕ,r0≤r → ∀p q : PlaneParam,‖p.1‖=1 → ‖q.1‖=1 →
        (∃x∈euclideanCube H,⟪p.1,x⟫_ℝ=p.2) →
        (∃x∈euclideanCube H,⟪q.1,x⟫_ℝ=q.2) →
        ((finitePlaneModel r K p∆finitePlaneModel r K q).card : ℝ)/(r : ℝ)^6<tau →
        (∀i : Fin 5,|sourceCoefficient p.1 i-sourceCoefficient q.1 i|<epsilon) ∧
          |p.2-q.2|<epsilon := by
  obtain ⟨delta,hdelta,hmod⟩ :=
    exists_uniform_source_coefficient_cube_modulus H epsilon hH hepsilon
  obtain ⟨K,r0,tau,hK,hr0,htau,hcover,hfidelity⟩ :=
    exists_discrete_plane_fidelity_modulus H delta hH hdelta
  refine ⟨K,r0,tau,hK,hr0,htau,hcover,?_⟩
  intro r hr p q hp hq hbp hbq herr
  exact hmod p q hp hq hbp hbq (hfidelity r hr p q hp hq hbp hbq herr)

/-- Eta is chosen before H/epsilon, and K/r0/tau before BOTH planes.
No nonverticality premise is imposed on the second plane. -/
theorem exists_discrete_characteristic_center_modulus (rho : ℝ) (hrho : 0≤rho) :
    ∃eta : ℝ,0<eta ∧
      (∀n∈dominantNormals rho,eta≤|normalGamma n|) ∧
      ∀H epsilon : ℝ,0≤H → 0<epsilon →
        ∃K r0 : ℕ,∃tau : ℝ,1≤K ∧ 1≤r0 ∧ 0<tau ∧
          (∀x : CoordinateSpace 2,symmetricEuclideanChart x∈openEuclideanCube (5*H+1) →
            x∈coordinateBox 2 K) ∧
          ∀r : ℕ,r0≤r → ∀p q : PlaneParam,
            p.1∈dominantNormals rho → ‖q.1‖=1 →
            (∃x∈euclideanCube H,⟪p.1,x⟫_ℝ=p.2) →
            (∃x∈euclideanCube H,⟪q.1,x⟫_ℝ=q.2) →
            ((finitePlaneModel r K p∆finitePlaneModel r K q).card : ℝ)/(r : ℝ)^6<tau →
              eta/2< |normalGamma q.1| ∧ normalGamma p.1≠0 ∧ normalGamma q.1≠0 ∧
              dist (normalCenter p.1) (normalCenter q.1)<epsilon ∧
              (∀j : Fin 2,|(normalCenter p.1).1 j|≤2*rho ∧ |(normalCenter p.1).2 j|≤2*rho) ∧
              (∀j : Fin 2,|(normalCenter q.1).1 j|≤2*rho+epsilon ∧
                |(normalCenter q.1).2 j|≤2*rho+epsilon) := by
  obtain ⟨eta,heta,hfloor,hmod⟩ := exists_uniform_characteristic_center_modulus rho hrho
  refine ⟨eta,heta,hfloor,?_⟩
  intro H epsilon hH hepsilon
  obtain ⟨delta,hdelta,hcenter⟩ := hmod H epsilon hH hepsilon
  obtain ⟨K,r0,tau,hK,hr0,htau,hcover,hfidelity⟩ :=
    exists_discrete_plane_fidelity_modulus H delta hH hdelta
  refine ⟨K,r0,tau,hK,hr0,htau,hcover,?_⟩
  intro r hr p q hp hq hbp hbq herr
  exact hcenter p q hp hq hbp hbq (hfidelity r hr p q hp.1 hq hbp hbq herr)

/-- Both finite planar models lie in the SAME actual clipping box. Their
disagreement is controlled by their two errors against any ORIGINAL cut A.
No change/truncation of the cut defining global runs is made. -/
theorem finitePlaneModel_disagreement_le_same_cut (A : Finset (Point 2))
    (r K : ℕ) (p q : PlaneParam) :
    (finitePlaneModel r K p∆finitePlaneModel r K q).card≤
      ((A∆finitePlaneModel r K p)∩integerBox 2 ((K+4)*r)).card+
        ((A∆finitePlaneModel r K q)∩integerBox 2 ((K+4)*r)).card := by
  have hsubset : finitePlaneModel r K p∆finitePlaneModel r K q⊆
      ((A∆finitePlaneModel r K p)∩integerBox 2 ((K+4)*r))∪
        ((A∆finitePlaneModel r K q)∩integerBox 2 ((K+4)*r)) := by
    intro a ha
    have hP : a∈finitePlaneModel r K p → a∈integerBox 2 ((K+4)*r) :=
      fun hp => finitePlaneModel_subset r K p hp
    have hQ : a∈finitePlaneModel r K q → a∈integerBox 2 ((K+4)*r) :=
      fun hq => finitePlaneModel_subset r K q hq
    simp only [Finset.mem_symmDiff,Finset.mem_union,Finset.mem_inter] at ha ⊢
    tauto
  exact (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)

end
end RicciVerification.L1UniformPlaneTileSampling
end

#print axioms RicciVerification.L1UniformPlaneTileSampling.symmetricEuclideanChart
#print axioms RicciVerification.L1UniformPlaneTileSampling.symmetricEuclideanChart_apply
#print axioms RicciVerification.L1UniformPlaneTileSampling.exists_symmetricEuclidean_haar_scale
#print axioms RicciVerification.L1UniformPlaneTileSampling.symmetricEuclidean_integral_scale
#print axioms RicciVerification.L1UniformPlaneTileSampling.exists_source_observation_box
#print axioms RicciVerification.L1UniformPlaneTileSampling.pullbackFunctional
#print axioms RicciVerification.L1UniformPlaneTileSampling.pullbackFunctional_apply
#print axioms RicciVerification.L1UniformPlaneTileSampling.pullbackFunctional_ne_zero
#print axioms RicciVerification.L1UniformPlaneTileSampling.pulledIndicator
#print axioms RicciVerification.L1UniformPlaneTileSampling.pulledIndicator_chart
#print axioms RicciVerification.L1UniformPlaneTileSampling.integrableOn_pulledIndicator
#print axioms RicciVerification.L1UniformPlaneTileSampling.planeSample
#print axioms RicciVerification.L1UniformPlaneTileSampling.samplingError
#print axioms RicciVerification.L1UniformPlaneTileSampling.sourcePairError
#print axioms RicciVerification.L1UniformPlaneTileSampling.finitePlaneModel
#print axioms RicciVerification.L1UniformPlaneTileSampling.finitePlaneModel_subset
#print axioms RicciVerification.L1UniformPlaneTileSampling.finitePlaneModel_eq_planar
#print axioms RicciVerification.L1UniformPlaneTileSampling.finitePlaneModel_lift_eq_sample
#print axioms RicciVerification.L1UniformPlaneTileSampling.integrableOn_planeSample
#print axioms RicciVerification.L1UniformPlaneTileSampling.planeSample_difference_le_one
#print axioms RicciVerification.L1UniformPlaneTileSampling.samplingError_tendsto_varying
#print axioms RicciVerification.L1UniformPlaneTileSampling.exists_uniform_sampling_radius
#print axioms RicciVerification.L1UniformPlaneTileSampling.integral_scaledCut_difference
#print axioms RicciVerification.L1UniformPlaneTileSampling.sampled_pair_error_le_card
#print axioms RicciVerification.L1UniformPlaneTileSampling.sourcePairError_le_sampling_and_card
#print axioms RicciVerification.L1UniformPlaneTileSampling.euclidean_pairError_le_source
#print axioms RicciVerification.L1UniformPlaneTileSampling.exists_discrete_plane_fidelity_modulus
#print axioms RicciVerification.L1UniformPlaneTileSampling.exists_discrete_source_coefficient_modulus
#print axioms RicciVerification.L1UniformPlaneTileSampling.exists_discrete_characteristic_center_modulus
#print axioms RicciVerification.L1UniformPlaneTileSampling.finitePlaneModel_disagreement_le_same_cut
