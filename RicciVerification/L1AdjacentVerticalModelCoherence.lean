module

public import RicciVerification.L1VerticalModelPrevalence
public import RicciVerification.L1AngularDirectionPalette
public import RicciVerification.L1TiltedBoundaryConcentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega

/-! Adjacent ACTUAL vertical models of one cut have coherent coefficients.

Author: mathematical_review Codex AI. This implements a separately credited
AI draft, with primary elaboration fixes as recorded. The author wrote the
upstream finite sampling, two-model comparison, hierarchy/tilt and vertical
prevalence implementations and participated in shared NY/CK planning.
The author is excluded from independent body review of this new module and
authored imported implementations. A focused native check, if authorized,
is separate execution evidence and concerns only this changed leaf.

The actual sourceBasis/CLE spanning theorem, rather than an identification
of the fifth Euclidean coordinate, proves that a unit normal whose actual
fifth SOURCE coefficient is zero has POSITIVE horizontal L1 mass. Compactness
DERIVES one common positive lower bound. For a genuinely vertical affine
model, positive recentering/dilation multiplies all four coefficients by
one positive factor. Their L1-normalized vector is therefore EXACTLY the
original normalized alpha/beta vector, independent of the signed anchor.

A fixed H0 from actual crossing regularity chooses observation K BEFORE
the window, the radius ratio, approximation tolerance, cut and models.
The window is an arbitrary input W>=5+14*(K+4). Actual child membership
in parent word ball 5R, R=16r, pays BOTH collar containments. Actual errors
against the SAME original global cut pay both fixed-H0 boundary witnesses
and actual finite disagreement. The canonical Haar/sampling fidelity and
owned oriented-plane modulus derive component coherence; it is not assumed.
All source regularity/crossing and original r<=N guards remain explicit.

A separate elementary L1-unit calculation proves that a component stop
forces a nonpivot ratio gap with the same pivot sign. It retains signs and
uses no unproved angle-stop premise. The concrete constants 1/65536,
theta=1/4096, ratio gap 1/16384 and upper component distance 1/128 are
provided for the actual stopping criterion/palette application.

This module asserts no net equivariance, selected region ownership,
Carleson prevalence, bad-profile preservation or final H5 NY inequality.
The true actual model windows remain displayed; no original 14R horizon
is enlarged. Canonical compactness, source norms, Frechet-Riesz/CLE,
finite sums/actions, ordered field and proof-producing tactics retain
their pinned Lean/Mathlib authorship and Apache 2.0 notices. Separately
authored Source covariance/witness and Reuse palette suppliers retain
their recorded provenance; no accepted source is modified. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option Elab.async false
open Set Filter MeasureTheory
open scoped Pointwise symmDiff BigOperators Topology RealInnerProductSpace InnerProductSpace
namespace RicciVerification.L1AdjacentVerticalModelCoherence
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes HeisenbergWideModelFamily
open L1OrientedPlaneStability L1CharacteristicCenterStability L1CharacteristicCenterCovariance
open L1CrossingPlaneWitness L1UniformPlaneTileSampling L1TwoModelPlaneComparison
open L1TiltedBoundaryConcentration L1HierarchyTiltedContraction L1VerticalModelPrevalence
open L1AngularDirectionPalette
attribute [local instance] Classical.propDecidable

def sourceHorizontalMass (n : PlaneSpace) : ℝ :=
  ∑i : Fin 4,|sourceCoefficient n i.castSucc|

def sourceUnitHorizontal (n : PlaneSpace) (i : Fin 4) : ℝ :=
  sourceCoefficient n i.castSucc/sourceHorizontalMass n

def unitVerticalNormals : Set PlaneSpace :=
  {n | ‖n‖=1 ∧ sourceCoefficient n 4=0}

theorem continuous_sourceHorizontalMass : Continuous sourceHorizontalMass := by
  have he (n : PlaneSpace) : sourceHorizontalMass n=
      |sourceCoefficient n 0|+|sourceCoefficient n 1|+
        |sourceCoefficient n 2|+|sourceCoefficient n 3| := by
    unfold sourceHorizontalMass
    rw [sum_four]
    rfl
  have hc : Continuous (fun n : PlaneSpace =>
      |sourceCoefficient n 0|+|sourceCoefficient n 1|+
        |sourceCoefficient n 2|+|sourceCoefficient n 3|) :=
    (((continuous_sourceCoefficient 0).abs.add (continuous_sourceCoefficient 1).abs).add
      (continuous_sourceCoefficient 2).abs).add (continuous_sourceCoefficient 3).abs
  exact hc.congr (fun n => (he n).symm)

theorem sourceHorizontalMass_pos (n : PlaneSpace) (hn : n∈unitVerticalNormals) :
    0<sourceHorizontalMass n := by
  have hnonneg : 0≤sourceHorizontalMass n :=
    Finset.sum_nonneg (fun i _ => abs_nonneg _)
  apply lt_of_le_of_ne hnonneg
  intro hzero
  have hhor (i : Fin 4) : sourceCoefficient n i.castSucc=0 := by
    have hi : |sourceCoefficient n i.castSucc|≤sourceHorizontalMass n := by
      unfold sourceHorizontalMass
      exact Finset.single_le_sum (f := fun j : Fin 4 => |sourceCoefficient n j.castSucc|) (fun j _ => abs_nonneg (sourceCoefficient n j.castSucc)) (Finset.mem_univ i)
    rw [←hzero] at hi
    exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
  have hall (i : Fin 5) : sourceCoefficient n i=0 := by
    fin_cases i
    · exact hhor 0
    · exact hhor 1
    · exact hhor 2
    · exact hhor 3
    · exact hn.2
  have hz := sourceCoefficient_zero_imp n hall
  have hu := hn.1
  rw [hz,norm_zero] at hu
  norm_num at hu

theorem isCompact_unitVerticalNormals : IsCompact unitVerticalNormals := by
  have he : unitVerticalNormals=Metric.sphere (0 : PlaneSpace) 1∩
      {n : PlaneSpace | sourceCoefficient n 4=0} := by
    ext n
    simp only [unitVerticalNormals,Set.mem_setOf_eq,Set.mem_inter_iff,
      Metric.mem_sphere,dist_zero_right]
  rw [he]
  exact (isCompact_sphere (0 : PlaneSpace) 1).inter_right
    (isClosed_eq (continuous_sourceCoefficient 4) continuous_const)

theorem unitVerticalNormals_nonempty : unitVerticalNormals.Nonempty := by
  let alpha : Fin 2→ℝ := ![1,0]
  let f := coefficientFunctional alpha 0 0
  have hf : f≠0 := coefficientFunctional_ne_zero alpha 0 0
    (Or.inl ⟨0,by norm_num [alpha]⟩)
  let n := (normalizedCoordinatePlane f 0).1
  refine ⟨n,normalizedCoordinatePlane_unit f hf 0,?_⟩
  have h := sourceCoefficient_normalized_affine alpha 0 0 0 (4 : Fin 5)
  simpa [n,f,originalCoefficientVector] using h

/-- This positive floor is DERIVED from the actual source basis and compactness. -/
theorem exists_unit_vertical_horizontal_mass_floor :
    ∃eta : ℝ,0<eta ∧ ∀n∈unitVerticalNormals,eta≤sourceHorizontalMass n := by
  obtain ⟨n,hn,hmin⟩ := isCompact_unitVerticalNormals.exists_isMinOn
    unitVerticalNormals_nonempty continuous_sourceHorizontalMass.continuousOn
  exact ⟨sourceHorizontalMass n,sourceHorizontalMass_pos n hn,fun m hm => hmin hm⟩

theorem sourceHorizontalMass_difference_le (n m : PlaneSpace) {sigma : ℝ}
    (h : ∀i : Fin 4,|sourceCoefficient n i.castSucc-sourceCoefficient m i.castSucc|≤sigma) :
    |sourceHorizontalMass n-sourceHorizontalMass m|≤4*sigma := by
  have habs (i : Fin 4) :
      abs (abs (sourceCoefficient n i.castSucc)-abs (sourceCoefficient m i.castSucc))≤sigma :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (h i)
  have h0 := abs_le.mp (habs 0)
  have h1 := abs_le.mp (habs 1)
  have h2 := abs_le.mp (habs 2)
  have h3 := abs_le.mp (habs 3)
  unfold sourceHorizontalMass
  rw [sum_four,sum_four]
  apply abs_le.mpr
  constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

theorem normalized_scalar_difference_le (a b s t sigma : ℝ)
    (hs : 0<s) (ht : 0<t) (hsigma : 0≤sigma)
    (hb : |b|≤t) (hab : |a-b|≤sigma) (hst : |s-t|≤4*sigma) :
    |a/s-b/t|≤5*sigma/s := by
  have hid : a/s-b/t=((a-b)*t+b*(t-s))/(s*t) := by
    field_simp [hs.ne',ht.ne']
    <;> ring
  have hnum : |(a-b)*t+b*(t-s)|≤5*sigma*t := by
    calc
      _≤|(a-b)*t|+|b*(t-s)| := abs_add_le _ _
      _=|a-b| *t+|b| *|s-t| := by
        rw [abs_mul,abs_mul,abs_of_pos ht,abs_sub_comm t s]
      _≤sigma*t+|b| *(4*sigma) :=
        add_le_add (mul_le_mul_of_nonneg_right hab ht.le)
          (mul_le_mul_of_nonneg_left hst (abs_nonneg b))
      _≤sigma*t+t*(4*sigma) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (by positivity))
      _=5*sigma*t := by ring
  rw [hid,abs_div,abs_mul,abs_of_pos hs,abs_of_pos ht]
  apply (div_le_iff₀ (mul_pos hs ht)).mpr
  convert hnum using 1 <;> field_simp [hs.ne'] <;> ring

theorem sourceUnitHorizontal_close
    (eta epsilon : ℝ) (heta : 0<eta) (hepsilon : 0<epsilon)
    (hfloor : ∀n∈unitVerticalNormals,eta≤sourceHorizontalMass n)
    (n m : PlaneSpace) (hn : n∈unitVerticalNormals) (hm : m∈unitVerticalNormals)
    (hclose : ∀i : Fin 5,|sourceCoefficient n i-sourceCoefficient m i|<epsilon*eta/10) :
    ∀i : Fin 4,|sourceUnitHorizontal n i-sourceUnitHorizontal m i|<epsilon := by
  let sigma := epsilon*eta/10
  have hsigma : 0≤sigma := by dsimp only [sigma];positivity
  have hcoeff (i : Fin 4) :
      |sourceCoefficient n i.castSucc-sourceCoefficient m i.castSucc|≤sigma :=
    (hclose i.castSucc).le
  have hmass := sourceHorizontalMass_difference_le n m hcoeff
  have hs := sourceHorizontalMass_pos n hn
  have ht := sourceHorizontalMass_pos m hm
  intro i
  have hb : |sourceCoefficient m i.castSucc|≤sourceHorizontalMass m := by
    unfold sourceHorizontalMass
    exact Finset.single_le_sum (f := fun j : Fin 4 => |sourceCoefficient m j.castSucc|) (fun j _ => abs_nonneg (sourceCoefficient m j.castSucc)) (Finset.mem_univ i)
  have hr := normalized_scalar_difference_le _ _ _ _ sigma hs ht hsigma hb (hcoeff i) hmass
  have hlast : 5*sigma/sourceHorizontalMass n≤epsilon/2 := by
    apply (div_le_iff₀ hs).mpr
    have h := mul_le_mul_of_nonneg_left (hfloor n hn) hepsilon.le
    dsimp only [sigma]
    nlinarith only [h]
  change |sourceCoefficient n i.castSucc/sourceHorizontalMass n-
    sourceCoefficient m i.castSucc/sourceHorizontalMass m|<epsilon
  exact (hr.trans hlast).trans_lt (by linarith only [hepsilon])


theorem normalizedVertical_vector_mass (m : AffineModel) (hm : NormalizedVertical m) :
    (∑i : Fin 4,|coefficientVector m.alpha m.beta i|)=1 := by
  rw [coefficientVector_mass]
  simpa only [Fin.sum_univ_two,horizontalMass,add_assoc] using hm.2

theorem modelPlane_mem_unitVerticalNormals (m : AffineModel) (hm : NormalizedVertical m)
    (a : Point 2) (r : ℝ) (hr : 0<r) :
    (modelPlane m a r).1∈unitVerticalNormals := by
  have hf := normalizedVertical_nonconstant m hm
  refine ⟨recenteredPlane_unit m.alpha m.beta m.gamma m.d
    (pointEquiv 2 (realify a)) r hr.ne' hf,?_⟩
  change normalGamma (normalizedCoordinatePlane
    (coefficientFunctional
      (recenterAlpha m.alpha m.gamma (pointEquiv 2 (realify a)) r)
      (recenterBeta m.beta m.gamma (pointEquiv 2 (realify a)) r)
      (recenterGamma m.gamma r))
    (-(recenterConstant m.alpha m.beta m.gamma m.d (pointEquiv 2 (realify a))))).1=0
  rw [normalGamma_normalized_affine]
  simp only [recenterGamma,hm.1,mul_zero,zero_div]

/-- Gamma=0 gives a common POSITIVE scalar on all four source coefficients;
the derived horizontal normalization exactly recovers the ORIGINAL vector. -/
theorem modelPlane_sourceUnitHorizontal (m : AffineModel) (hm : NormalizedVertical m)
    (a : Point 2) (r : ℝ) (hr : 0<r) (i : Fin 4) :
    sourceUnitHorizontal (modelPlane m a r).1 i=coefficientVector m.alpha m.beta i := by
  let ap := recenterAlpha m.alpha m.gamma (pointEquiv 2 (realify a)) r
  let bp := recenterBeta m.beta m.gamma (pointEquiv 2 (realify a)) r
  let gp := recenterGamma m.gamma r
  let dp := recenterConstant m.alpha m.beta m.gamma m.d (pointEquiv 2 (realify a))
  let f := coefficientFunctional ap bp gp
  let N := ‖functionalNormal (euclideanFunctional f)‖
  have hf : f≠0 := recenter_functional_ne_zero m.alpha m.beta m.gamma
    (pointEquiv 2 (realify a)) r hr.ne' (normalizedVertical_nonconstant m hm)
  have hN : 0<N := norm_pos_iff.mpr
    (functionalNormal_ne_zero _ (euclideanFunctional_ne_zero f hf))
  let k := r/N
  have hk : 0<k := div_pos hr hN
  have hcoef (j : Fin 4) : sourceCoefficient (modelPlane m a r).1 j.castSucc=
      k*coefficientVector m.alpha m.beta j := by
    have h := sourceCoefficient_normalized_affine ap bp gp dp j.castSucc
    change sourceCoefficient (modelPlane m a r).1 j.castSucc=
      originalCoefficientVector ap bp gp j.castSucc/N at h
    rw [h]
    fin_cases j <;>
      norm_num [originalCoefficientVector,coefficientVector,ap,bp,gp,
        recenterAlpha,recenterBeta,recenterGamma,hm.1,k] <;> ring
  have hmass : sourceHorizontalMass (modelPlane m a r).1=k := by
    unfold sourceHorizontalMass
    calc
      _=k*(∑j : Fin 4,|coefficientVector m.alpha m.beta j|) := by
        simp only [hcoef,abs_mul,abs_of_pos hk,Finset.mul_sum]
      _=k := by rw [normalizedVertical_vector_mass m hm,mul_one]
  unfold sourceUnitHorizontal
  rw [hcoef,hmass]
  field_simp [hk.ne']

/-- This is the fixed-observation interface; K is an INPUT and therefore
precedes the later ratio/error choice. No target coefficient bound is assumed. -/
theorem fixed_observation_vertical_coherence
    (H : ℝ) (hH : 0≤H) (K : ℕ)
    (hcover : ∀x : CoordinateSpace 2,symmetricEuclideanChart x∈openEuclideanCube (5*H+1) →
      x∈coordinateBox 2 K) (accuracy : ℝ) (haccuracy : 0<accuracy) :
    ∃r0 : ℕ,∃tau : ℝ,1≤r0 ∧ 0<tau ∧
      ∀(M r R parentBoxRadius childBoxRadius : ℕ)(a b : Point 2)(A TP TQ : Finset (Point 2))
        (parent child : AffineModel),
        r0≤r → R≤M*r → NormalizedVertical parent → NormalizedVertical child →
        (∃x∈euclideanCube H,⟪(modelPlane parent b (r : ℝ)).1,x⟫_ℝ=
          (modelPlane parent b (r : ℝ)).2) →
        (∃x∈euclideanCube H,⟪(modelPlane child b (r : ℝ)).1,x⟫_ℝ=
          (modelPlane child b (r : ℝ)).2) →
        b • integerBox 2 ((K+4)*r)⊆TP →
        b • integerBox 2 ((K+4)*r)⊆TQ →
        recenteredClip b (integerBox 2 ((K+4)*r)) (modelCut parent a parentBoxRadius)=
          finitePlaneModel r K (modelPlane parent b (r : ℝ)) →
        recenteredClip b (integerBox 2 ((K+4)*r)) (modelCut child b childBoxRadius)=
          finitePlaneModel r K (modelPlane child b (r : ℝ)) →
        (((A∆modelCut parent a parentBoxRadius)∩TP).card : ℝ)≤cappedErrorTolerance M tau*(R : ℝ)^6 →
        (((A∆modelCut child b childBoxRadius)∩TQ).card : ℝ)≤cappedErrorTolerance M tau*(r : ℝ)^6 →
        ∀i : Fin 4,|coefficientVector parent.alpha parent.beta i-
          coefficientVector child.alpha child.beta i|<accuracy := by
  obtain ⟨eta,heta,hfloor⟩ := exists_unit_vertical_horizontal_mass_floor
  have hsmall : 0<accuracy*eta/10 := by positivity
  obtain ⟨delta,hdelta,hmod⟩ :=
    exists_uniform_source_coefficient_cube_modulus H (accuracy*eta/10) hH hsmall
  obtain ⟨r0,tau,hr0,htau,hfidelity⟩ :=
    fixed_observation_discrete_fidelity H hH K hcover delta hdelta
  refine ⟨r0,tau,hr0,htau,?_⟩
  intro M r R parentBoxRadius childBoxRadius a b A TP TQ parent child hr hcap hp hq hbp hbq hPC hQC hpid hqid hPE hQE
  have hrpos : 0<(r : ℝ) := by
    exact_mod_cast (show 0<r from lt_of_lt_of_le Nat.zero_lt_one (hr0.trans hr))
  let p := modelPlane parent b (r : ℝ)
  let q := modelPlane child b (r : ℝ)
  have hpV := modelPlane_mem_unitVerticalNormals parent hp b (r : ℝ) hrpos
  have hqV := modelPlane_mem_unitVerticalNormals child hq b (r : ℝ) hrpos
  have hdisagreement := finitePlaneModel_capped_normalized_disagreement b A
    (modelCut parent a parentBoxRadius) (modelCut child b childBoxRadius) TP TQ K (hr0.trans hr) hcap
    hPC hQC p q hpid hqid htau hPE hQE
  have hL1 := hfidelity r hr p q hpV.1 hqV.1 hbp hbq hdisagreement
  have hcoeff := (hmod p q hpV.1 hqV.1 hbp hbq hL1).1
  have hnorm := sourceUnitHorizontal_close eta accuracy heta haccuracy hfloor
    p.1 q.1 hpV hqV hcoeff
  intro i
  simpa only [p,q,modelPlane_sourceUnitHorizontal parent hp b (r : ℝ) hrpos i,
    modelPlane_sourceUnitHorizontal child hq b (r : ℝ) hrpos i] using hnorm i


/-- K is fixed from H0 FIRST. B chooses a tolerance/cutoff UNIFORMLY BEFORE
EVERY sufficiently wide W and all actual cuts/models. Thus a later model
prevalence theorem may choose W from a requested epsilon without circular
parameter selection. R=16r and actual child displacement pay the collars. -/
theorem exists_adjacent_vertical_model_coherence :
    ∃K : ℕ,1≤K ∧
      (∀x : CoordinateSpace 2,
        symmetricEuclideanChart x∈openEuclideanCube (5*sourcePlaneWitnessRadius+1) →
          x∈coordinateBox 2 K) ∧
      ∀accuracy : ℝ,0<accuracy → ∀B : ℕ,
        ∃r0 : ℕ,∃epsilon : ℝ,1≤r0 ∧ 0<epsilon ∧
          ∀W : ℕ,5+14*(K+4)≤W →
          ∀(A : Finset (Point 2))(N r R : ℕ)(a b : Point 2)(step : Letter 2)
            (parent child : AffineModel),
            SourceRegularThrough A B N → r0≤r → r≤N → R=16*r →
            b∈leftWordBall a (5*R) → b∈A → b*step.value∉A →
            NormalizedVertical parent → NormalizedVertical child →
            modelError W A a R parent≤epsilon*(R : ℝ)^6 →
            modelError W A b r child≤epsilon*(r : ℝ)^6 →
            ∀i : Fin 4,|coefficientVector parent.alpha parent.beta i-
              coefficientVector child.alpha child.beta i|<accuracy := by
  have hH0 : 0≤sourcePlaneWitnessRadius := sourcePlaneWitnessRadius_pos.le
  obtain ⟨K,hK,hcover⟩ := exists_source_observation_box sourcePlaneWitnessRadius hH0
  refine ⟨K,hK,hcover,?_⟩
  intro accuracy haccuracy B
  obtain ⟨r0,tau,hr0,htau,hcompare⟩ :=
    fixed_observation_vertical_coherence sourcePlaneWitnessRadius hH0 K hcover accuracy haccuracy
  let epsilon := min (cappedErrorTolerance 16 tau)
    (min (crossingErrorTolerance B 16) (crossingErrorTolerance B 1))
  have hepsilon : 0<epsilon := lt_min (cappedErrorTolerance_pos 16 htau)
    (lt_min (crossingErrorTolerance_pos B 16) (crossingErrorTolerance_pos B 1))
  have hsample : epsilon≤cappedErrorTolerance 16 tau := min_le_left _ _
  have hparent : epsilon≤crossingErrorTolerance B 16 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hchild : epsilon≤crossingErrorTolerance B 1 :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r0,epsilon,hr0,hepsilon,?_⟩
  intro W hW A N r R a b step parent child hreg hr hrN hscale hnear hbA hbout hp hq hPE hQE
  have hr1 : 1≤r := hr0.trans hr
  have hrR : r≤R := by rw [hscale];omega
  have hcap : R≤16*r := hscale.le
  have hWK : K+4≤W := by omega
  have hPC : b • integerBox 2 ((K+4)*r)⊆modelRegion W a R := by
    apply observation_subset_parent_box a b r K (5*R) (W*R) hr1 hnear
    have hc := Nat.mul_le_mul_left (14*(K+4)) hrR
    calc
      5*R+14*((K+4)*r)=5*R+(14*(K+4))*r := by ring
      _≤5*R+(14*(K+4))*R := Nat.add_le_add (le_refl _) hc
      _=(5+14*(K+4))*R := by ring
      _≤W*R := Nat.mul_le_mul hW (le_refl R)
  have hQC : b • integerBox 2 ((K+4)*r)⊆modelRegion W b r :=
    observation_subset_child_box b r K (W*r) (Nat.mul_le_mul hWK (le_refl r))
  have hPB : leftWordBall b (r+1)⊆modelRegion W a R :=
    (observation_contains_crossing_ball b r K hr1).trans hPC
  have hQB : leftWordBall b (r+1)⊆modelRegion W b r :=
    (observation_contains_crossing_ball b r K hr1).trans hQC
  have hEP : modelError W A a R parent≤crossingErrorTolerance B 16*(R : ℝ)^6 :=
    hPE.trans (mul_le_mul_of_nonneg_right hparent (by positivity))
  have hEQ : modelError W A b r child≤crossingErrorTolerance B 1*(r : ℝ)^6 :=
    hQE.trans (mul_le_mul_of_nonneg_right hchild (by positivity))
  have hSP : B^6*(affineDisagreement A (modelRegion W a R)
      parent.alpha parent.beta parent.gamma parent.d).card<r^6 := by
    apply common_parent_error_small hr1 hcap
    rw [←modelError_eq_affineDisagreement W A a R parent]
    exact hEP
  have hSQ : B^6*(affineDisagreement A (modelRegion W b r)
      child.alpha child.beta child.gamma child.d).card<r^6 := by
    apply common_parent_error_small hr1 (show r≤1*r by omega)
    rw [←modelError_eq_affineDisagreement W A b r child]
    exact hEQ
  have hPW := crossing_recenteredPlane_cube_witness hreg b step hbA hbout hr1 hrN
    parent.alpha parent.beta parent.gamma parent.d hPB hSP
  have hQW := crossing_recenteredPlane_cube_witness hreg b step hbA hbout hr1 hrN
    child.alpha child.beta child.gamma child.d hQB hSQ
  have hPID := actual_model_clip_identity parent a b r K (W*R) hr1 hPW.1 hPC
  have hQID := actual_model_clip_identity child b b r K (W*r) hr1 hQW.1 hQC
  have hPEsample : modelError W A a R parent≤cappedErrorTolerance 16 tau*(R : ℝ)^6 :=
    hPE.trans (mul_le_mul_of_nonneg_right hsample (by positivity))
  have hQEsample : modelError W A b r child≤cappedErrorTolerance 16 tau*(r : ℝ)^6 :=
    hQE.trans (mul_le_mul_of_nonneg_right hsample (by positivity))
  exact hcompare 16 r R (W*R) (W*r) a b A (modelRegion W a R) (modelRegion W b r)
    parent child hr hcap hp hq hPW.2.2 hQW.2.2 hPC hQC hPID hQID hPEsample hQEsample

/-- The exact requested adjacent threshold, with K still before W/B/models. -/
theorem exists_adjacent_component_threshold :
    ∃K : ℕ,1≤K ∧ ∀B : ℕ,
      ∃r0 : ℕ,∃epsilon : ℝ,1≤r0 ∧ 0<epsilon ∧
        ∀W : ℕ,5+14*(K+4)≤W →
        ∀(A : Finset (Point 2))(N r R : ℕ)(a b : Point 2)(step : Letter 2)
          (parent child : AffineModel),
          SourceRegularThrough A B N → r0≤r → r≤N → R=16*r →
          b∈leftWordBall a (5*R) → b∈A → b*step.value∉A →
          NormalizedVertical parent → NormalizedVertical child →
          modelError W A a R parent≤epsilon*(R : ℝ)^6 →
          modelError W A b r child≤epsilon*(r : ℝ)^6 →
          ∀i : Fin 4,|coefficientVector parent.alpha parent.beta i-
            coefficientVector child.alpha child.beta i|≤1/65536 := by
  obtain ⟨K,hK,_hcover,hmod⟩ := exists_adjacent_vertical_model_coherence
  refine ⟨K,hK,?_⟩
  intro B
  obtain ⟨r0,epsilon,hr0,hepsilon,hcoherent⟩ :=
    hmod (1/65536) (by norm_num) B
  refine ⟨r0,epsilon,hr0,hepsilon,?_⟩
  intro W hW A N r R a b step parent child hreg hr hrN hscale hnear hb hout hp hq hPE hQE i
  exact (hcoherent W hW A N r R a b step parent child hreg hr hrN hscale hnear hb hout
    hp hq hPE hQE i).le


theorem l1_mass_difference_le (a b : Fin 4→ℝ) :
    |(∑i,|a i|)-(∑i,|b i|)|≤∑i,|a i-b i| := by
  have h (i : Fin 4) := abs_le.mp (abs_abs_sub_abs_le_abs_sub (a i) (b i))
  apply abs_le.mpr
  constructor
  · have hs := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 4))) => (h i).1)
    simpa only [Finset.sum_sub_distrib,Finset.sum_neg_distrib] using hs
  · have hs := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 4))) => (h i).2)
    simpa only [Finset.sum_sub_distrib] using hs

theorem sum_four_nonpivot_le (c : Fin 4→ℝ) (k : Fin 4) (delta : ℝ)
    (hzero : c k=0) (hother : ∀i,i≠k → |c i|≤delta) :
    (∑i,|c i|)≤3*delta := by
  have hbound (i : Fin 4) : |c i|≤(if i=k then 0 else delta) := by
    by_cases hi : i=k
    · subst i
      simp only [hzero,abs_zero,ite_true,le_refl]
    · simpa only [hi,ite_false] using hother i hi
  apply (Finset.sum_le_sum (fun i _ => hbound i)).trans
  have he : (∑i : Fin 4,if i=k then (0 : ℝ) else delta)=3*delta := by
    rw [sum_four]
    fin_cases k <;> norm_num <;> ring
  exact he.le

/-- Same-sign orientation plus L1 mass one DERIVES the factor-four inverse
bound from pivot-ratio errors. No component-coherence premise is used. -/
theorem component_bound_of_ratio_bounds (a b : Fin 4→ℝ)
    (ha : (∑i,|a i|)=1) (hb : (∑i,|b i|)=1) (k : Fin 4)
    (hsign : (0<a k ∧ 0<b k) ∨ (a k<0 ∧ b k<0))
    (delta : ℝ) (hdelta : 0≤delta)
    (hratio : ∀i,i≠k → |b i/b k-a i/a k|≤delta) :
    ∀i,|b i-a i|≤4*delta := by
  have hA : a k≠0 := by rcases hsign with h | h <;> linarith only [h.1]
  have hB : b k≠0 := by rcases hsign with h | h <;> linarith only [h.2]
  let lambda := b k/a k
  have hlambda : 0<lambda := by
    rcases hsign with h | h
    · exact div_pos h.2 h.1
    · exact div_pos_of_neg_of_neg h.2 h.1
  let c : Fin 4→ℝ := fun i => b i-lambda*a i
  have hzero : c k=0 := by dsimp only [c,lambda];field_simp [hA];ring
  have hformula (i : Fin 4) : c i=b k*(b i/b k-a i/a k) := by
    dsimp only [c,lambda]
    field_simp [hA,hB]
    <;> ring
  have hcOther (i : Fin 4) (hi : i≠k) : |c i|≤|b k| *delta := by
    rw [hformula,abs_mul]
    exact mul_le_mul_of_nonneg_left (hratio i hi) (abs_nonneg _)
  have hcSum := sum_four_nonpivot_le c k (|b k| *delta) hzero hcOther
  have hscaled : (∑i : Fin 4,|lambda*a i|)=lambda := by
    simp only [abs_mul,abs_of_pos hlambda,←Finset.mul_sum,ha,mul_one]
  have hmass := l1_mass_difference_le b (fun i => lambda*a i)
  rw [hb,hscaled] at hmass
  have hscale : |lambda-1|≤3*(|b k| *delta) := by
    rw [abs_sub_comm]
    exact hmass.trans hcSum
  have hcAll (i : Fin 4) : |c i|≤|b k| *delta := by
    by_cases hi : i=k
    · subst i
      rw [hzero,abs_zero]
      positivity
    · exact hcOther i hi
  have hbk := unit_coefficient_abs_le_one b hb k
  intro i
  have hai := unit_coefficient_abs_le_one a ha i
  have hsplit : b i-a i=c i+(lambda-1)*a i := by dsimp only [c];ring
  calc
    _≤|c i|+|(lambda-1)*a i| := by rw [hsplit];exact abs_add_le _ _
    _=|c i|+|lambda-1| *|a i| := by rw [abs_mul]
    _≤|b k| *delta+(3*(|b k| *delta))*|a i| :=
      add_le_add (hcAll i) (mul_le_mul_of_nonneg_right hscale (abs_nonneg _))
    _≤|b k| *delta+(3*(|b k| *delta))*1 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hai (by positivity))
    _≤4*delta := by nlinarith only [mul_le_mul_of_nonneg_right hbk hdelta]

theorem ratio_gap_of_component_stop (theta : ℝ) (htheta : 0<theta)
    (a b : Fin 4→ℝ) (ha : (∑i,|a i|)=1) (hb : (∑i,|b i|)=1)
    (k : Fin 4) (hk : (1/4 : ℝ)≤|a k|)
    (hclose : |b k-a k|≤1/128)
    (hstop : ∃i,theta< |b i-a i|) :
    ∃j : Fin 4,j≠k ∧ theta/4≤|b j/b k-a j/a k| := by
  have hsign := (pivot_control hk hclose).2
  by_contra hnone
  have hratio (i : Fin 4) (hi : i≠k) : |b i/b k-a i/a k|≤theta/4 := by
    exact (lt_of_not_ge (fun h => hnone ⟨i,hi,h⟩)).le
  have hbound := component_bound_of_ratio_bounds a b ha hb k hsign (theta/4)
    (by positivity) hratio
  obtain ⟨i,hi⟩ := hstop
  have hbi := hbound i
  linarith only [hi,hbi]

/-- An actual first-child trigger remains within the palette's pivot margin. -/
theorem trigger_component_margin (root parent child : Fin 4→ℝ)
    (hparent : ∀i,|parent i-root i|≤1/4096)
    (hadjacent : ∀i,|child i-parent i|≤1/65536) :
    ∀i,|child i-root i|≤1/128 := by
  intro i
  have h := abs_sub_le (child i) (parent i) (root i)
  have hp := hparent i
  have hc := hadjacent i
  linarith only [h,hp,hc]

/-- The ratio-gap hypothesis of the accepted finite palette is NOW DERIVED
from the literal component stop. The palette precedes all actual models. -/
theorem exists_fixed_palette_of_component_stop :
    ∃(D : Finset (Point 2))(d : ℕ),1≤d ∧
      (∀g∈D,(g.x≠0 ∨ g.y≠0) ∧ doubledSymmetricZ g=0 ∧ g∈wordBall 2 d) ∧
      ∀(a b : Fin 4→ℝ),(∑i,|a i|)=1 → (∑i,|b i|)=1 →
        ∀k : Fin 4,(1/4 : ℝ)≤|a k| → |b k-a k|≤1/128 →
          (∃i,(1/4096 : ℝ)< |b i-a i|) →
            ∃g∈D,1≤sourceDirectional b g ∧ sourceDirectional a g≤-1 := by
  obtain ⟨D,d,hd,hD,hpalette⟩ :=
    exists_fixed_opposed_palette (1/16384) (by norm_num)
  refine ⟨D,d,hd,hD,?_⟩
  intro a b ha hb k hk hclose hstop
  obtain ⟨j,_hjk,hgap⟩ := ratio_gap_of_component_stop (1/4096) (by norm_num)
    a b ha hb k hk hclose hstop
  apply hpalette a b ha hb k j hk hclose
  simpa only [show (1/4096 : ℝ)/4=1/16384 by norm_num] using hgap

theorem ratio_gap_of_large_component_stop
    (a b : Fin 4→ℝ) (ha : (∑i,|a i|)=1) (hb : (∑i,|b i|)=1)
    (k : Fin 4) (hk : (1/4 : ℝ)≤|a k|) (hclose : |b k-a k|≤1/128)
    (hstop : ∃i,(1/1024 : ℝ)≤|b i-a i|) :
    ∃j : Fin 4,j≠k ∧ (1/16384 : ℝ)≤|b j/b k-a j/a k| := by
  obtain ⟨i,hi⟩ := hstop
  have hstop' : ∃i,(1/4096 : ℝ)< |b i-a i| := by
    refine ⟨i,?_⟩
    linarith only [hi]
  obtain ⟨j,hjk,hgap⟩ := ratio_gap_of_component_stop (1/4096) (by norm_num)
    a b ha hb k hk hclose hstop'
  exact ⟨j,hjk,by simpa only [show (1/4096 : ℝ)/4=1/16384 by norm_num] using hgap⟩


end
end RicciVerification.L1AdjacentVerticalModelCoherence
end

#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.sourceHorizontalMass
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.sourceUnitHorizontal
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.unitVerticalNormals
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.continuous_sourceHorizontalMass
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.sourceHorizontalMass_pos
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.isCompact_unitVerticalNormals
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.unitVerticalNormals_nonempty
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.exists_unit_vertical_horizontal_mass_floor
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.sourceHorizontalMass_difference_le
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.normalized_scalar_difference_le
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.sourceUnitHorizontal_close
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.normalizedVertical_vector_mass
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.modelPlane_mem_unitVerticalNormals
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.modelPlane_sourceUnitHorizontal
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.fixed_observation_vertical_coherence
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.exists_adjacent_vertical_model_coherence
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.exists_adjacent_component_threshold
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.l1_mass_difference_le
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.sum_four_nonpivot_le
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.component_bound_of_ratio_bounds
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.ratio_gap_of_component_stop
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.trigger_component_margin
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.exists_fixed_palette_of_component_stop
#print axioms RicciVerification.L1AdjacentVerticalModelCoherence.ratio_gap_of_large_component_stop

