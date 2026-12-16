module

public import RicciVerification.L1ActualTiltedPlaneCarleson
public import RicciVerification.L1CharacteristicVerticalization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual normalized VERTICAL model choice and failure Carleson bounds.

This implements a separately credited mathematical_review AI draft with
primary elaboration fixes as recorded. The author wrote imported finite
sampling/hierarchy/tilt suppliers and participated in shared NY/CK/source
planning, and is excluded from independent review of these bodies and
authored imported implementations. Any authorized focused native check is
separately receipted and concerns only this new changed leaf.

An arbitrary Wmin>=2 is accommodated by choosing W>=Wmin BEFORE epsilon,
rho, any lag/tolerance/cutoff and every actual cut. The accepted construction
is strengthened inside this leaf to every W>=5+14*(K+4) and every positive
USER deltaCap. The actual delta is selected below that cap BEFORE modelAt
is evaluated: neither W nor delta is changed after a model choice.

For gamma!=0 a successful NOT-tilted crossing has characteristic center
distance at least 2*rho*r. On window W*r the actual Verticalization bound
must be multiplied by W^6. Its normalized r^-6 modification error is
  324*W^7/rho + 81*W^5/r.
Those factors determine rho AFTER W/epsilon and a fixed lower active radius.
The original model error is added using the true finite disagreement
triangle. Gamma=0 is exact, and actual crossing/witness nonconstancy rules
out zero horizontal functional. A nonzero horizontal coefficient in the far
case is DERIVED by the accepted four-coordinate argument.

A positive horizontal L1 mass is then derived and normalization by its
positive inverse preserves the global source affine phase, the literal
finite model cut and its error. Normalized vertical models have gamma=0,
horizontal L1 mass=1 and nonzero horizontal functional. verticalModelAt
chooses an actual such approximant when it exists, with an explicit
normalized vertical fallback and no error assertion at failed nodes.

Every active failure of existence is contained in the actual source-failed
OR tilted mark for the SAME common delta/modelAt. Source's proved failed
packing and the derived tilted packing share n/ell. Their bounds give an
actual finite all-center/all-level failure Carleson theorem, without an
assigned-model or prevalence hypothesis. Global A is unchanged.

The original SourceRegularThrough horizon, all fixed-window observation,
prefix capacity/outer and active-radius guards remain explicit. There is
no rescaling of test base or net spacing. Bottom microscopic scales,
coherent region ownership, graph/cut localization, preservation of a bad
vertical profile and the full H5 NY endpoint remain separate.

The flexible-window proof explicitly adapts the accepted mathematical_review
construction with Primary fixes. Actual verticalization is Reuse-authored
and actual model choice/failed packing is Source-authored. All retain their
recorded provenance; canonical finite sums/actions, positive normalization,
ordered fields/powers and proof-producing tactics retain their pinned
Lean/Mathlib original authorship and Apache2 notices. No canonical source
is copied or modified. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option Elab.async false
open Set Filter MeasureTheory
open scoped Topology Pointwise symmDiff BigOperators RealInnerProductSpace InnerProductSpace
namespace RicciVerification.L1VerticalModelPrevalence
noncomputable section
open Lattice L1Perimeter
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes HeisenbergWideModelFamily
open L1OrientedPlaneStability L1CharacteristicCenterStability L1CharacteristicCenterCovariance
open L1CrossingPlaneWitness L1UniformPlaneTileSampling L1TwoModelPlaneComparison
open L1TiltedBoundaryConcentration L1HierarchyTiltedContraction L1ActualTiltedPlaneCarleson
open L1NestedInnerCells L1NestedMarkedPacking L1MacroscopicChargePacking
open L1MacroscopicChargeBands L1BoundaryNetMass L1FiniteTestPacking L1CountableGoodScale
open L1CharacteristicVerticalization L1NearVerticalPlanarApproximation
attribute [local instance] Classical.propDecidable


/-- All constants precede the cut. K/W precede rho and the lag; the lag is
fixed before the sampling cutoff and error tolerance. -/
theorem exists_padded_boundary_hierarchy_contraction :
    ∃K : ℕ,1≤K ∧ ∀W : ℕ,5+14*(K+4)≤W →
      ∀rho : ℝ,10≤rho → ∀B : ℕ,∀deltaCap : ℝ,0<deltaCap →
        ∃C L r0 : ℕ,∃delta : ℝ,
          8≤C ∧ 2*rho+1≤(C : ℝ) ∧ 1≤L ∧ 1≤r0 ∧ 0<delta ∧ delta≤deltaCap ∧
          56*C+1≤16^L ∧ 2*(56*C+1)*B^2≤16^L ∧
          (∀(A F : Finset (Point 2))(N j : ℕ)(a : Point 2),
            SourceRegularThrough A B N →
            (∀b∈F,b∈A ∧ ∃s : Letter 2,b*s.value∉A) →
            a∈innerNet F (j+L) →
            5*innerRadius (j+L)+innerRadius j≤N →
            fiberMass F (tiltedMark W delta r0 rho A) j (j+L) a≤
              (1/2 : ℝ)*nodeWeight (tiltedMark W delta r0 rho A) (j+L) a+
                ((6 : ℝ)^5*(B : ℝ)^10)*
                  nodeWeight (failedMark W delta r0 A) (j+L) a) ∧
          (∀(A F : Finset (Point 2))(N T : ℕ),
            SourceRegularThrough A B N →
            (∀b∈F,b∈A ∧ ∃s : Letter 2,b*s.value∉A) → L≤T →
            (∀j∈Finset.range (T-L),5*innerRadius (j+L)+innerRadius j≤N) →
            (∑j∈Finset.range T,
              levelMass F (tiltedMark W delta r0 rho A) j)≤
              2*(∑j∈Finset.range L,
                levelMass F (tiltedMark W delta r0 rho A) ((T-L)+j))+
                2*((6 : ℝ)^5*(B : ℝ)^10)*
                  (∑j∈Finset.range T,
                    levelMass F (failedMark W delta r0 A) j)) := by
  let H0 := sourcePlaneWitnessRadius
  have hH0 : 0≤H0 := sourcePlaneWitnessRadius_pos.le
  obtain ⟨K,hK,hcover,hselected⟩ := exists_tilted_boundary_concentration H0 hH0
  refine ⟨K,hK,?_⟩
  intro W hW rho hrho B deltaCap hdeltaCap
  have hWK : K+4≤W := by omega
  have hrho0 : 0≤rho := by linarith only [hrho]
  obtain ⟨C,hC8,hCrho,hcounter⟩ := hselected rho hrho0
  let target : ℕ := max 16 (max (56*C+1) (2*(56*C+1)*B^2))
  obtain ⟨L,hLarge⟩ := pow_unbounded_of_one_lt target (by norm_num : (1 : ℕ)<16)
  have hM16 : 16≤16^L := (le_max_left 16 _).trans hLarge.le
  have hMHorizon : 56*C+1≤16^L :=
    (le_max_left _ _).trans ((le_max_right 16 _).trans hLarge.le)
  have hMGap : 2*(56*C+1)*B^2≤16^L :=
    (le_max_right _ _).trans ((le_max_right 16 _).trans hLarge.le)
  have hL : 1≤L := by
    by_contra h
    have hz : L=0 := by omega
    simp only [hz,pow_zero] at hM16
    omega
  let M : ℕ := 16^L
  obtain ⟨rCount,deltaCount,hrCount,hdeltaCount,hCount⟩ := hcounter B M
  obtain ⟨rCenter,tauCenter,hrCenter,htauCenter,hCompare⟩ :=
    fixed_observation_center_comparison rho H0 hrho0 hH0 K hcover
  let r0 : ℕ := max rCount rCenter
  let safeDelta : ℝ := min deltaCount
    (min (cappedErrorTolerance M tauCenter)
      (min (crossingErrorTolerance B M) (crossingErrorTolerance B 1)))
  have hsafeDelta : 0<safeDelta := lt_min hdeltaCount
    (lt_min (cappedErrorTolerance_pos M htauCenter)
      (lt_min (crossingErrorTolerance_pos B M) (crossingErrorTolerance_pos B 1)))
  have hsafeCount : safeDelta≤deltaCount := min_le_left _ _
  have hsafeCenter : safeDelta≤cappedErrorTolerance M tauCenter :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hsafeParent : safeDelta≤crossingErrorTolerance B M :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsafeChild : safeDelta≤crossingErrorTolerance B 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let delta : ℝ := min deltaCap safeDelta
  have hdelta : 0<delta := lt_min hdeltaCap hsafeDelta
  have hdeltaCap' : delta≤deltaCap := min_le_left _ _
  have hsafe : delta≤safeDelta := min_le_right _ _
  have hdCount : delta≤deltaCount := hsafe.trans hsafeCount
  have hdCenter : delta≤cappedErrorTolerance M tauCenter := hsafe.trans hsafeCenter
  have hdParent : delta≤crossingErrorTolerance B M := hsafe.trans hsafeParent
  have hdChild : delta≤crossingErrorTolerance B 1 := hsafe.trans hsafeChild
  have hr01 : 1≤r0 := hrCount.trans (le_max_left _ _)
  have hlocal :
      ∀(A F : Finset (Point 2))(N j : ℕ)(a : Point 2),
        SourceRegularThrough A B N →
        (∀b∈F,b∈A ∧ ∃s : Letter 2,b*s.value∉A) →
        a∈innerNet F (j+L) →
        5*innerRadius (j+L)+innerRadius j≤N →
        fiberMass F (tiltedMark W delta r0 rho A) j (j+L) a≤
          (1/2 : ℝ)*nodeWeight (tiltedMark W delta r0 rho A) (j+L) a+
            ((6 : ℝ)^5*(B : ℝ)^10)*nodeWeight (failedMark W delta r0 A) (j+L) a := by
    intro A F N j a hreg hF _ha hN
    let r := innerRadius j
    let R := innerRadius (j+L)
    let mark := tiltedMark W delta r0 rho A
    let S := finiteFiber F mark j (j+L) a
    let parent := modelAt W delta A a R
    have hr1 : 1≤r := Nat.succ_le_iff.mpr (innerRadius_pos j)
    have hRr : r≤R := fine_radius_le_coarse j L
    have hscale : R=M*r := innerRadius_add j L
    have hcap : R≤M*r := hscale.le
    have hgap : 2*(56*C+1)*B^2*r≤R := by
      rw [hscale]
      exact Nat.mul_le_mul hMGap (le_refl r)
    have h2r : 2*r≤R := by
      rw [hscale]
      exact Nat.mul_le_mul (by omega : 2≤M) (le_refl r)
    have hactiveParent : r0≤r → r0≤R := fun h => h.trans hRr
    have hrightNonneg :
        0≤(1/2 : ℝ)*nodeWeight mark (j+L) a+
          ((6 : ℝ)^5*(B : ℝ)^10)*nodeWeight (failedMark W delta r0 A) (j+L) a :=
      add_nonneg (mul_nonneg (by norm_num) (nodeWeight_nonneg mark (j+L) a))
        (mul_nonneg (by positivity) (nodeWeight_nonneg (failedMark W delta r0 A) (j+L) a))
    by_cases hactive : r0≤r
    · have hParentActive := hactiveParent hactive
      have hrCount' : rCount≤r := (le_max_left _ _).trans hactive
      have hrCenter' : rCenter≤r := (le_max_right _ _).trans hactive
      have hCross : ∀b∈S,b∈A ∧ ∃s : Letter 2,b*s.value∉A :=
        finiteFiber_crossings A F hF mark j (j+L) a
      have hOuter : ∀b∈S,b∈leftWordBall a (5*R) :=
        finiteFiber_outer F mark j (j+L) a
      have hSep : WordSeparated r S := finiteFiber_separated F mark j (j+L) a
      have hChildData (b : Point 2) (hb : b∈S) :
          Good W delta A b r ∧ GeometricallyTilted rho
            (modelAt W delta A b r).alpha (modelAt W delta A b r).beta
            (modelAt W delta A b r).gamma b r := by
        have h := ((mem_finiteFiber F mark j (j+L) a b).mp hb).2.2
        exact h.2
      have hParentContain (b : Point 2) (hb : b∈S) :
          b • integerBox 2 ((K+4)*r)⊆modelRegion W a R := by
        apply observation_subset_parent_box a b r K (5*R) (W*R) hr1 (hOuter b hb)
        have hc := Nat.mul_le_mul_left (14*(K+4)) hRr
        calc
          5*R+14*((K+4)*r)=5*R+(14*(K+4))*r := by ring
          _≤5*R+(14*(K+4))*R := Nat.add_le_add (le_refl _) hc
          _=(5+14*(K+4))*R := by ring
          _≤W*R := Nat.mul_le_mul hW (le_refl R)
      have hChildContain (b : Point 2) :
          b • integerBox 2 ((K+4)*r)⊆modelRegion W b r :=
        observation_subset_child_box b r K (W*r) (Nat.mul_le_mul hWK (le_refl r))
      have hParentBall (b : Point 2) (hb : b∈S) :
          leftWordBall b (r+1)⊆modelRegion W a R :=
        (observation_contains_crossing_ball b r K hr1).trans (hParentContain b hb)
      have hChildBall (b : Point 2) :
          leftWordBall b (r+1)⊆modelRegion W b r :=
        (observation_contains_crossing_ball b r K hr1).trans (hChildContain b)
      have hrN : r≤N := (le_trans hRr (by omega : R≤5*R+r)).trans hN
      by_cases hGoodParent : Good W delta A a R
      · by_cases hS : S.Nonempty
        · have hEParent : modelError W A a R parent<delta*(R : ℝ)^6 := hGoodParent
          have hCommonParent :
              B^6*(affineDisagreement A (modelRegion W a R)
                parent.alpha parent.beta parent.gamma parent.d).card<r^6 := by
            apply common_parent_error_small hr1 hcap
            rw [←modelError_eq_affineDisagreement W A a R parent]
            exact hEParent.le.trans (mul_le_mul_of_nonneg_right hdParent (by positivity))
          have hChildError (b : Point 2) (hb : b∈S) :
              modelError W A b r (modelAt W delta A b r)<delta*(r : ℝ)^6 :=
            (hChildData b hb).1
          have hCommonChild (b : Point 2) (hb : b∈S) :
              B^6*(affineDisagreement A (modelRegion W b r)
                (modelAt W delta A b r).alpha (modelAt W delta A b r).beta
                (modelAt W delta A b r).gamma (modelAt W delta A b r).d).card<r^6 := by
            apply common_parent_error_small hr1 (show r≤1*r by omega)
            rw [←modelError_eq_affineDisagreement W A b r (modelAt W delta A b r)]
            exact (hChildError b hb).le.trans (mul_le_mul_of_nonneg_right hdChild (by positivity))
          have hParentWitness (b : Point 2) (hb : b∈S) :
              coefficientFunctional parent.alpha parent.beta parent.gamma≠0 ∧
                ‖(modelPlane parent b (r : ℝ)).1‖=1 ∧
                ∃x∈euclideanCube H0,⟪(modelPlane parent b (r : ℝ)).1,x⟫_ℝ=
                  (modelPlane parent b (r : ℝ)).2 := by
            obtain ⟨hbA,step,hbout⟩ := hCross b hb
            exact crossing_recenteredPlane_cube_witness hreg b step hbA hbout hr1 hrN
              parent.alpha parent.beta parent.gamma parent.d (hParentBall b hb) hCommonParent
          have hChildWitness (b : Point 2) (hb : b∈S) :
              coefficientFunctional (modelAt W delta A b r).alpha
                  (modelAt W delta A b r).beta (modelAt W delta A b r).gamma≠0 ∧
                ‖(modelPlane (modelAt W delta A b r) b (r : ℝ)).1‖=1 ∧
                ∃x∈euclideanCube H0,
                  ⟪(modelPlane (modelAt W delta A b r) b (r : ℝ)).1,x⟫_ℝ=
                    (modelPlane (modelAt W delta A b r) b (r : ℝ)).2 := by
            obtain ⟨hbA,step,hbout⟩ := hCross b hb
            exact crossing_recenteredPlane_cube_witness hreg b step hbA hbout hr1 hrN
              (modelAt W delta A b r).alpha (modelAt W delta A b r).beta
              (modelAt W delta A b r).gamma (modelAt W delta A b r).d (hChildBall b)
              (hCommonChild b hb)
          have hDominant (b : Point 2) (hb : b∈S) :
              (modelPlane (modelAt W delta A b r) b (r : ℝ)).1∈dominantNormals rho :=
            tilted_pulled_dominance rho (modelAt W delta A b r).alpha
              (modelAt W delta A b r).beta (modelAt W delta A b r).gamma
              (modelAt W delta A b r).d b r hr1 (hChildData b hb).2
          have hParentID (b : Point 2) (hb : b∈S) :
              recenteredClip b (integerBox 2 ((K+4)*r)) (modelCut parent a (W*R))=
                finitePlaneModel r K (modelPlane parent b (r : ℝ)) :=
            actual_model_clip_identity parent a b r K (W*R) hr1
              (hParentWitness b hb).1 (hParentContain b hb)
          have hChildID (b : Point 2) (hb : b∈S) :
              recenteredClip b (integerBox 2 ((K+4)*r))
                  (modelCut (modelAt W delta A b r) b (W*r))=
                finitePlaneModel r K (modelPlane (modelAt W delta A b r) b (r : ℝ)) :=
            actual_model_clip_identity (modelAt W delta A b r) b b r K (W*r) hr1
              (hChildWitness b hb).1 (hChildContain b)
          have hPECount :
              modelError W A a R parent≤deltaCount*(R : ℝ)^6 :=
            hEParent.le.trans (mul_le_mul_of_nonneg_right hdCount (by positivity))
          have hQECount (b : Point 2) (hb : b∈S) :
              modelError W A b r (modelAt W delta A b r)≤deltaCount*(r : ℝ)^6 :=
            (hChildError b hb).le.trans (mul_le_mul_of_nonneg_right hdCount (by positivity))
          have hPECenter :
              modelError W A a R parent≤cappedErrorTolerance M tauCenter*(R : ℝ)^6 :=
            hEParent.le.trans (mul_le_mul_of_nonneg_right hdCenter (by positivity))
          have hQECenter (b : Point 2) (hb : b∈S) :
              modelError W A b r (modelAt W delta A b r)≤
                cappedErrorTolerance M tauCenter*(r : ℝ)^6 :=
            (hChildError b hb).le.trans (mul_le_mul_of_nonneg_right hdCenter (by positivity))

          obtain ⟨b0,hb0⟩ := hS
          have hfParent : coefficientFunctional parent.alpha parent.beta parent.gamma≠0 :=
            (hParentWitness b0 hb0).1
          have hGoodHorizon : (56*C+1)*r≤N := by
            have hrad : (56*C+1)*r≤R := by
              rw [hscale]
              exact Nat.mul_le_mul hMHorizon (le_refl r)
            exact hrad.trans ((by omega : R≤5*R+r).trans hN)
          have hPacking := hCount r R N A S a (W*R)
            parent.alpha parent.beta parent.gamma parent.d
            (fun b => modelCut (modelAt W delta A b r) b (W*r))
            (fun b => modelRegion W b r)
            (fun b => modelPlane (modelAt W delta A b r) b (r : ℝ))
            hrCount' hcap hreg hGoodHorizon hfParent hSep hCross hDominant
            (fun b hb => (hChildWitness b hb).2.2)
            (fun b hb => (hParentWitness b hb).2.2)
            hParentContain (fun b _hb => hChildContain b)
            hParentID hChildID hPECount hQECount
          have hDecay : 32*(S.card*r^5)≤R^5 :=
            fixed_jump_fifth_power_decay hPacking.1 hgap
          have hDecayR : (32 : ℝ)*((S.card : ℝ)*(r : ℝ)^5)≤(R : ℝ)^5 := by
            exact_mod_cast hDecay
          have hPhysical (b : Point 2) (hb : b∈S) :
              parent.gamma≠0 ∧ dist (characteristicCenter parent.alpha parent.beta parent.gamma)
                (pointEquiv 2 (realify b)).1≤(2*rho+1)*(r : ℝ) :=
            hCompare M r R b A (modelCut parent a (W*R))
              (modelCut (modelAt W delta A b r) b (W*r))
              (modelRegion W a R) (modelRegion W b r)
              parent.alpha parent.beta parent.gamma parent.d
              (modelPlane (modelAt W delta A b r) b (r : ℝ))
              hrCenter' hcap hfParent (hDominant b hb)
              (hChildWitness b hb).2.2 (hParentWitness b hb).2.2
              (hParentContain b hb) (hChildContain b) (hParentID b hb) (hChildID b hb)
              hPECenter (hQECenter b hb)
          have hParentTilt : GeometricallyTilted rho parent.alpha parent.beta parent.gamma a R :=
            parent_tilted_of_fine_proximity rho parent.alpha parent.beta parent.gamma
              a b0 r R hrho h2r (hPhysical b0 hb0).1 (hOuter b0 hb0) (hPhysical b0 hb0).2
          have hParentMark : mark (j+L) a := ⟨hParentActive,hGoodParent,hParentTilt⟩
          have hFailedFalse : ¬failedMark W delta r0 A (j+L) a := by
            intro h
            exact h.2 hGoodParent
          have hMarkedWeight : nodeWeight mark (j+L) a=(R : ℝ)^5 := by
            rw [nodeWeight,if_pos hParentMark]
          have hFailedWeight : nodeWeight (failedMark W delta r0 A) (j+L) a=0 := by
            rw [nodeWeight,if_neg hFailedFalse]
          rw [hMarkedWeight,hFailedWeight,mul_zero,add_zero,finite_fiberMass_eq]
          change (S.card : ℝ)*(r : ℝ)^5≤(1/2 : ℝ)*(R : ℝ)^5
          have hRnonneg : 0≤(R : ℝ)^5 := by positivity
          nlinarith only [hDecayR,hRnonneg]
        · have hSEmpty : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
          have hz : fiberMass F mark j (j+L) a=0 := by
            rw [finite_fiberMass_eq]
            change (S.card : ℝ)*(r : ℝ)^5=0
            rw [hSEmpty,Finset.card_empty,Nat.cast_zero,zero_mul]
          rw [hz]
          exact hrightNonneg
      · have hParentMarkFalse : ¬mark (j+L) a := by
          intro h
          exact hGoodParent h.2.1
        have hFailedTrue : failedMark W delta r0 A (j+L) a := ⟨hParentActive,hGoodParent⟩
        have hMarkedWeight : nodeWeight mark (j+L) a=0 := by
          rw [nodeWeight,if_neg hParentMarkFalse]
        have hFailedWeight : nodeWeight (failedMark W delta r0 A) (j+L) a=(R : ℝ)^5 := by
          rw [nodeWeight,if_pos hFailedTrue]
        rw [hMarkedWeight,hFailedWeight,mul_zero,zero_add]
        exact universal_finite_fiber_mass_bound hreg F hF mark j L a hN
    · have hz : fiberMass F mark j (j+L) a=0 :=
        inactive_finite_fiber_zero F W r0 delta rho A j (j+L) a hactive
      rw [hz]
      exact hrightNonneg
  refine ⟨C,L,r0,delta,hC8,hCrho,hL,hr01,hdelta,hdeltaCap',hMHorizon,hMGap,hlocal,?_⟩
  intro A F N T hreg hF hLT hHorizons
  apply hierarchy_half_packing F (tiltedMark W delta r0 rho A)
    (failedMark W delta r0 A) T L hLT ((6 : ℝ)^5*(B : ℝ)^10) (by positivity)
  intro j hj a ha
  exact hlocal A F N j a hreg hF ha (hHorizons j hj)



/-- A single fixed window and capped tolerance produce BOTH actual bad-model
and tilted Carleson bounds with the SAME n/ell, before every cut. -/
theorem exists_padded_actual_carleson :
    ∃K : ℕ,1≤K ∧ ∀W : ℕ,5+14*(K+4)≤W →
      ∀tilt : ℝ,10≤tilt → ∀B : ℕ,∀deltaCap : ℝ,0<deltaCap →
        ∃L cutoff n ell : ℕ,∃delta Ctilt Cfailed : ℝ,
          1≤L ∧ 1≤cutoff ∧ n+1≤cutoff ∧ 0<delta ∧ delta≤deltaCap ∧
          0<Ctilt ∧ 0≤Cfailed ∧
          ∀(A : Finset (Point 2))(N : ℕ)(parent : Point 2)(R rho T : ℕ),
            SourceRegularThrough A B N → 1≤R → L≤T →
            (∀j∈Finset.range T,innerRadius j≤rho) → 6*rho≤N →
            prefixChargeHorizon n*rho≤N →
            R+prefixSpatial n*rho+(n+1)≤N → rho≤R → n+1≤R →
            (∑j∈Finset.range T,
              levelMass (actualBoundaryStarts A parent R)
                (tiltedMark W delta cutoff tilt A) j)≤Ctilt*(R : ℝ)^5 ∧
            (∑j∈Finset.range T,
              levelMass (actualBoundaryStarts A parent R)
                (failedMark W delta cutoff A) j)≤Cfailed*(R : ℝ)^5 := by
  obtain ⟨K,hK,hselected⟩ := exists_padded_boundary_hierarchy_contraction
  refine ⟨K,hK,?_⟩
  intro W hW tilt htilt B deltaCap hdeltaCap
  obtain ⟨C,L,baseCutoff,delta,_hC,_hTilt,hL,hbaseCutoff,hdelta,hdeltaCap',_hLag,_hGap,hLocal,_hPeriod⟩ :=
    hselected W hW tilt htilt B deltaCap hdeltaCap
  obtain ⟨n,ell,hFailed⟩ := exists_innerNet_failed_wide_packing B W delta hdelta
  let cutoff := max baseCutoff (n+1)
  let Cb : ℝ := (6 : ℝ)^5*(B : ℝ)^10
  let Cstar : ℝ := 1+carlesonCoefficient B L n ell
  let Cfailed : ℝ := ((prefixDirections n).card : ℝ)*
    budgetCoefficient B (n+1) (n+1) (n+1) ell/prefixTopThreshold n
  have hCfailed : 0≤Cfailed := by
    exact div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (budgetCoefficient_nonneg B (n+1) (n+1) (n+1) ell))
      (prefixTopThreshold_pos n).le
  have hcut1 : 1≤cutoff := hbaseCutoff.trans (le_max_left _ _)
  have hcutn : n+1≤cutoff := le_max_right _ _
  have hcutbase : baseCutoff≤cutoff := le_max_left _ _
  have hCstar : 0<Cstar := by
    have h := carlesonCoefficient_nonneg B L n ell
    dsimp only [Cstar]
    linarith only [h]
  refine ⟨L,cutoff,n,ell,delta,Cstar,Cfailed,hL,hcut1,hcutn,hdelta,hdeltaCap',hCstar,hCfailed,?_⟩
  intro A N parent R rho T hreg hR hLT hradii hlocalN hcapacity houter
  let F := actualBoundaryStarts A parent R
  let mark := tiltedMark W delta cutoff tilt A
  let charged := failedMark W delta cutoff A
  let J := (Finset.range T).filter (fun j => cutoff≤ innerRadius j)
  have hF : ∀a∈F,a∈A ∧ ∃s : Letter 2,a*s.value∉A := by
    intro a ha
    have h := (mem_actualBoundaryStarts_iff A parent a R).mp ha
    exact ⟨h.1,h.2.2⟩
  have htopN : R+rho≤N := source_outer_pays_top_horizon houter
  have hFiber :
      ∀j∈Finset.range (T-L),∀a∈innerNet F (j+L),
        fiberMass F mark j (j+L) a≤
          (1/2 : ℝ)*nodeWeight mark (j+L) a+Cb*nodeWeight charged (j+L) a := by
    intro j hj a ha
    have hjT : j<T := by have h:=Finset.mem_range.mp hj;omega
    have hJT : j+L<T := by have h:=Finset.mem_range.mp hj;omega
    have hrj := hradii j (Finset.mem_range.mpr hjT)
    have hrJ := hradii (j+L) (Finset.mem_range.mpr hJT)
    have hN : 5*innerRadius (j+L)+innerRadius j≤N :=
      (show 5*innerRadius (j+L)+innerRadius j≤6*rho by omega).trans hlocalN
    have hbase := hLocal A F N j a hreg hF ha hN
    exact enlarge_active_cutoff_bound F A W baseCutoff cutoff delta tilt Cb j (j+L) a
      hcutbase (fine_radius_le_coarse j L) (by dsimp only [Cb];positivity) hbase
  have hAccounting := hierarchy_half_packing F mark charged T L hLT Cb
    (by dsimp only [Cb];positivity) hFiber
  have hTop := top_level_sum_bound hreg parent R rho T L mark hLT hradii htopN
  have hJmin : ∀j∈J,n+1≤ innerRadius j := by
    intro j hj
    exact hcutn.trans (Finset.mem_filter.mp hj).2
  have hJmax : ∀j∈J,innerRadius j≤rho := by
    intro j hj
    exact hradii j (Finset.mem_filter.mp hj).1
  have hFailedActual := hFailed A N parent R rho J hreg hR hJmin hJmax hcapacity houter
  have hSum := failed_mass_eq_active_sum F A W cutoff T delta
  have hFailedMass :
      prefixTopThreshold n*(∑j∈Finset.range T,levelMass F charged j)≤
        ((prefixDirections n).card : ℝ)*regularBadMassBudget B (n+1) (n+1) (n+1) ell R rho := by
    rw [hSum]
    exact hFailedActual
  have hFailedBound :
      (∑j∈Finset.range T,levelMass F charged j)≤
        (((prefixDirections n).card : ℝ)*
          regularBadMassBudget B (n+1) (n+1) (n+1) ell R rho)/prefixTopThreshold n := by
    apply (le_div_iff₀ (prefixTopThreshold_pos n)).mpr
    calc
      _=prefixTopThreshold n*(∑j∈Finset.range T,levelMass F charged j) := mul_comm _ _
      _≤_ := hFailedMass
  have hUpper :
      (∑j∈Finset.range T,levelMass F mark j)≤
        2*(L : ℝ)*(B : ℝ)^10*(((R+rho : ℕ) : ℝ)^5)+
          2*Cb*((((prefixDirections n).card : ℝ)*
            regularBadMassBudget B (n+1) (n+1) (n+1) ell R rho)/prefixTopThreshold n) := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hTop (by norm_num : (0 : ℝ)≤2))
      (mul_le_mul_of_nonneg_left hFailedBound (by dsimp only [Cb];positivity : (0 : ℝ)≤2*Cb))
    exact hAccounting.trans (by convert h using 1 <;> ring)
  intro hrhoR hnR
  constructor
  ·
    have hAbsorbed := hUpper.trans (displayed_bound_le_R_five B L n ell R rho hrhoR hnR)
    have hC : carlesonCoefficient B L n ell≤Cstar := by dsimp only [Cstar];linarith
    exact hAbsorbed.trans (mul_le_mul_of_nonneg_right hC (by positivity))

  · have hb := regular_budget_le_R_five B (n+1) (n+1) (n+1) ell R rho hrhoR hnR
    have hm := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (prefixDirections n).card)
    have hd := div_le_div_of_nonneg_right hm (prefixTopThreshold_pos n).le
    apply hFailedBound.trans
    convert hd using 1 <;> dsimp only [Cfailed] <;> ring

/-- Positive L1 mass of the FOUR actual horizontal coefficients. -/
def horizontalMass (m : AffineModel) : ℝ :=
  |m.alpha 0|+|m.alpha 1|+|m.beta 0|+|m.beta 1|

theorem horizontalMass_nonneg (m : AffineModel) : 0≤horizontalMass m := by
  unfold horizontalMass
  positivity

theorem horizontalMass_eq_zero_iff (m : AffineModel) :
    horizontalMass m=0 ↔ (∀j,m.alpha j=0) ∧ (∀j,m.beta j=0) := by
  constructor
  · intro h
    have ha0 := abs_nonneg (m.alpha 0)
    have ha1 := abs_nonneg (m.alpha 1)
    have hb0 := abs_nonneg (m.beta 0)
    have hb1 := abs_nonneg (m.beta 1)
    unfold horizontalMass at h
    have heA0 : |m.alpha 0|=0 := by linarith
    have heA1 : |m.alpha 1|=0 := by linarith
    have heB0 : |m.beta 0|=0 := by linarith
    have heB1 : |m.beta 1|=0 := by linarith
    constructor
    · intro j
      fin_cases j
      · exact abs_eq_zero.mp heA0
      · exact abs_eq_zero.mp heA1
    · intro j
      fin_cases j
      · exact abs_eq_zero.mp heB0
      · exact abs_eq_zero.mp heB1
  · rintro ⟨ha,hb⟩
    simp only [horizontalMass,ha,hb,abs_zero,add_zero]

theorem horizontalMass_pos_of_nonconstant (m : AffineModel) (hg : m.gamma=0)
    (hf : coefficientFunctional m.alpha m.beta m.gamma≠0) :
    0<horizontalMass m := by
  apply lt_of_le_of_ne (horizontalMass_nonneg m)
  intro hz
  obtain ⟨ha,hb⟩ := (horizontalMass_eq_zero_iff m).mp hz.symm
  exact hf ((coefficientFunctional_eq_zero_iff _ _ _).mpr ⟨ha,hb,hg⟩)

theorem horizontalMass_pos_of_coefficient (m : AffineModel) (side : Bool) (j : Fin 2)
    (h : horizontalCoefficient m.alpha m.beta side j≠0) :
    0<horizontalMass m := by
  apply lt_of_le_of_ne (horizontalMass_nonneg m)
  intro hz
  obtain ⟨ha,hb⟩ := (horizontalMass_eq_zero_iff m).mp hz.symm
  cases side
  · exact h (ha j)
  · exact h (hb j)

/-- Normalization uses a POSITIVE mass; its validity is proved below. -/
def normalizeVertical (m : AffineModel) : AffineModel :=
  ⟨(fun j => (horizontalMass m)⁻¹*m.alpha j),
    (fun j => (horizontalMass m)⁻¹*m.beta j),0,(horizontalMass m)⁻¹*m.d⟩

def NormalizedVertical (m : AffineModel) : Prop :=
  m.gamma=0 ∧ horizontalMass m=1

theorem normalizedVertical_nonconstant (m : AffineModel) (h : NormalizedVertical m) :
    coefficientFunctional m.alpha m.beta m.gamma≠0 := by
  intro hf
  obtain ⟨ha,hb,_⟩ := (coefficientFunctional_eq_zero_iff _ _ _).mp hf
  have hz := (horizontalMass_eq_zero_iff m).mpr ⟨ha,hb⟩
  linarith only [h.2,hz]

theorem normalizeVertical_spec (m : AffineModel) (hm : 0<horizontalMass m) :
    NormalizedVertical (normalizeVertical m) := by
  refine ⟨rfl,?_⟩
  have hi : 0≤(horizontalMass m)⁻¹ := inv_nonneg.mpr hm.le
  change |(horizontalMass m)⁻¹*m.alpha 0|+|(horizontalMass m)⁻¹*m.alpha 1|+
    |(horizontalMass m)⁻¹*m.beta 0|+|(horizontalMass m)⁻¹*m.beta 1|=1
  simp only [abs_mul,abs_of_nonneg hi]
  calc
    _=(horizontalMass m)⁻¹*horizontalMass m := by unfold horizontalMass;ring
    _=1 := inv_mul_cancel₀ hm.ne'

theorem normalizeVertical_value (m : AffineModel) (hg : m.gamma=0) (p : Point 2) :
    symmetricAffineValue (normalizeVertical m).alpha (normalizeVertical m).beta
      (normalizeVertical m).gamma (normalizeVertical m).d p=
        (horizontalMass m)⁻¹*symmetricAffineValue m.alpha m.beta m.gamma m.d p := by
  simp only [symmetricAffineValue,normalizeVertical,hg,Fin.sum_univ_two]
  ring

/-- Equality of the GLOBAL oriented phases, before any clipping. -/
theorem normalizeVertical_phase (m : AffineModel) (hg : m.gamma=0)
    (hm : 0<horizontalMass m) (p : Point 2) :
    0<symmetricAffineValue (normalizeVertical m).alpha (normalizeVertical m).beta
      (normalizeVertical m).gamma (normalizeVertical m).d p ↔
        0<symmetricAffineValue m.alpha m.beta m.gamma m.d p := by
  rw [normalizeVertical_value m hg p]
  exact mul_pos_iff_of_pos_left (inv_pos.mpr hm)

theorem normalizeVertical_modelCut (m : AffineModel) (hg : m.gamma=0)
    (hm : 0<horizontalMass m) (a : Point 2) (R : ℕ) :
    modelCut (normalizeVertical m) a R=modelCut m a R := by
  ext p
  simp only [modelCut,mem_symmetricPlanarBoxCut,normalizeVertical_phase m hg hm]

theorem normalizeVertical_error (m : AffineModel) (hg : m.gamma=0)
    (hm : 0<horizontalMass m) (W : ℕ) (A : Finset (Point 2)) (a : Point 2) (r : ℕ) :
    modelError W A a r (normalizeVertical m)=modelError W A a r m := by
  unfold modelError
  rw [normalizeVertical_modelCut m hg hm]

def ExistsNormalizedVerticalApprox (W : ℕ) (epsilon : ℝ)
    (A : Finset (Point 2)) (a : Point 2) (r : ℕ) : Prop :=
  ∃m : AffineModel,NormalizedVertical m ∧ modelError W A a r m<epsilon*(r : ℝ)^6

def unitVerticalFallback : AffineModel := ⟨![1,0],0,0,0⟩

theorem unitVerticalFallback_spec : NormalizedVertical unitVerticalFallback := by
  norm_num [NormalizedVertical,unitVerticalFallback,horizontalMass]

def verticalModelAt (W : ℕ) (epsilon : ℝ)
    (A : Finset (Point 2)) (a : Point 2) (r : ℕ) : AffineModel :=
  if h : ExistsNormalizedVerticalApprox W epsilon A a r then Classical.choose h
  else unitVerticalFallback

theorem verticalModelAt_normalized (W : ℕ) (epsilon : ℝ)
    (A : Finset (Point 2)) (a : Point 2) (r : ℕ) :
    NormalizedVertical (verticalModelAt W epsilon A a r) := by
  unfold verticalModelAt
  split
  · exact (Classical.choose_spec ‹ExistsNormalizedVerticalApprox W epsilon A a r›).1
  · exact unitVerticalFallback_spec

theorem verticalModelAt_error {W r : ℕ} {epsilon : ℝ}
    {A : Finset (Point 2)} {a : Point 2}
    (h : ExistsNormalizedVerticalApprox W epsilon A a r) :
    modelError W A a r (verticalModelAt W epsilon A a r)<epsilon*(r : ℝ)^6 := by
  unfold verticalModelAt
  rw [dif_pos h]
  exact (Classical.choose_spec h).2

/-- The exact global vertical cut supplied by anchored verticalization. -/
def verticalizedModel (m : AffineModel) (a : Point 2) : AffineModel :=
  ⟨recenterAlpha m.alpha m.gamma (pointEquiv 2 (realify a)) 1,
    recenterBeta m.beta m.gamma (pointEquiv 2 (realify a)) 1,
    0,m.d+m.gamma*((doubledSymmetricZ a : ℝ)/2)⟩

theorem verticalizedModel_cut (m : AffineModel) (a : Point 2) (R : ℕ) :
    modelCut (verticalizedModel m a) a R=
      anchoredVerticalModel m.alpha m.beta m.gamma m.d a R := rfl

theorem not_tilted_far (rho : ℝ) (hrho : 0≤rho) (m : AffineModel)
    (a : Point 2) (r : ℕ) (hg : m.gamma≠0)
    (hnot : ¬GeometricallyTilted rho m.alpha m.beta m.gamma a r) :
    2*rho*(r : ℝ)≤dist (characteristicCenter m.alpha m.beta m.gamma)
      (pointEquiv 2 (realify a)).1 := by
  by_contra h
  have hnear := (lt_of_not_ge h).le
  have hcoords := horizontal_bounds_of_physical_distance a
    (characteristicCenter m.alpha m.beta m.gamma) (2*rho*(r : ℝ))
    (by positivity) hnear
  apply hnot
  refine ⟨hg,?_⟩
  intro j
  exact ⟨by simpa only [abs_sub_comm] using (hcoords j).1,
    by simpa only [abs_sub_comm] using (hcoords j).2⟩

theorem verticalizedModel_mass_pos (rho : ℝ) (hrho : 0<rho)
    (m : AffineModel) (a : Point 2) {r : ℕ} (hr : 1≤r) (hg : m.gamma≠0)
    (hfar : 2*rho*(r : ℝ)≤dist (characteristicCenter m.alpha m.beta m.gamma)
      (pointEquiv 2 (realify a)).1) :
    0<horizontalMass (verticalizedModel m a) := by
  have hnorm := hfar
  rw [←unit_recenter_center_distance m.alpha m.beta m.gamma hg a] at hnorm
  have hrReal : (1 : ℝ)≤(r : ℝ) := by exact_mod_cast hr
  obtain ⟨side,j,hne,_⟩ := exists_large_horizontalCoefficient_and_ratio
    (2*rho*(r : ℝ))
    (recenterAlpha m.alpha m.gamma (pointEquiv 2 (realify a)) 1)
    (recenterBeta m.beta m.gamma (pointEquiv 2 (realify a)) 1) m.gamma
    (by positivity) (by decide : 1≤(1 : ℕ)) hg (by simpa only [Nat.cast_one,mul_one] using hnorm)
  exact horizontalMass_pos_of_coefficient (verticalizedModel m a) side j hne


/-- The W^6 change of normalization is kept explicitly. -/
theorem verticalized_disagreement_bound
    (W : ℕ) (hW : 1≤W) (rho epsilon : ℝ) (hrho : 0<rho)
    (m : AffineModel) (a : Point 2) {r : ℕ} (hr : 1≤r) (hg : m.gamma≠0)
    (hfar : 2*rho*(r : ℝ)≤dist (characteristicCenter m.alpha m.beta m.gamma)
      (pointEquiv 2 (realify a)).1)
    (hRho : 1296*(W : ℝ)^7≤epsilon*rho)
    (hRadius : 324*(W : ℝ)^5≤epsilon*(r : ℝ)) :
    ((anchoredDisagreement m.alpha m.beta m.gamma m.d a (W*r)).card : ℝ)≤
      (epsilon/2)*(r : ℝ)^6 := by
  have hWp : (0 : ℝ)<(W : ℝ) := by exact_mod_cast (show 0<W by omega)
  have hrp : (0 : ℝ)<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  have hWr : 1≤W*r := by nlinarith only [hW,hr]
  have hnu : 0<2*rho/(W : ℝ) := by positivity
  have hfar' : (2*rho/(W : ℝ))*((W*r : ℕ) : ℝ)≤
      dist (characteristicCenter m.alpha m.beta m.gamma) (pointEquiv 2 (realify a)).1 := by
    convert hfar using 1
    push_cast
    field_simp [hWp.ne']
  have h := anchored_error_bound_of_far_center (2*rho/(W : ℝ))
    m.alpha m.beta m.gamma m.d a hnu hWr hg hfar'
  have hraw := (div_le_iff₀ (by positivity : (0 : ℝ)<((W*r : ℕ) : ℝ)^6)).mp h
  have hscale :
      (648/(2*rho/(W : ℝ))+81/((W*r : ℕ) : ℝ))*((W*r : ℕ) : ℝ)^6=
        (324*(W : ℝ)^7/rho+81*(W : ℝ)^5/(r : ℝ))*(r : ℝ)^6 := by
    push_cast
    field_simp [hrho.ne',hWp.ne',hrp.ne']
    <;> ring
  rw [hscale] at hraw
  have hfirst : 324*(W : ℝ)^7/rho≤epsilon/4 := by
    apply (div_le_iff₀ hrho).mpr
    nlinarith only [hRho]
  have hsecond : 81*(W : ℝ)^5/(r : ℝ)≤epsilon/4 := by
    apply (div_le_iff₀ hrp).mpr
    nlinarith only [hRadius]
  apply hraw.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [hfirst,hsecond]

theorem error_verticalized_le (W : ℕ) (A : Finset (Point 2))
    (m : AffineModel) (a : Point 2) (r : ℕ) :
    modelError W A a r (verticalizedModel m a)≤modelError W A a r m+
      ((anchoredDisagreement m.alpha m.beta m.gamma m.d a (W*r)).card : ℝ) := by
  have htri := restricted_disagreement_triangle (modelCut m a (W*r)) A
    (modelCut (verticalizedModel m a) a (W*r)) (modelRegion W a r)
  have hsub :
      (((modelCut m a (W*r)∆modelCut (verticalizedModel m a) a (W*r))∩
        modelRegion W a r).card)≤
      (anchoredDisagreement m.alpha m.beta m.gamma m.d a (W*r)).card := by
    change ((anchoredDisagreement m.alpha m.beta m.gamma m.d a (W*r))∩
      modelRegion W a r).card≤_
    exact Finset.card_le_card Finset.inter_subset_left
  have hnat := htri.trans (Nat.add_le_add le_rfl hsub)
  rw [symmDiff_comm (modelCut m a (W*r)) A] at hnat
  unfold modelError
  exact_mod_cast hnat

/-- Pure finite geometric conversion. Its nonconstancy hypothesis is paid
from the ACTUAL crossing in the all-node application below. -/
theorem normalized_vertical_of_good_not_tilted
    (W : ℕ) (hW : 1≤W) (rho epsilon delta : ℝ) (hrho : 0<rho)
    (hepsilon : 0<epsilon) (hdelta : delta≤epsilon/4)
    (A : Finset (Point 2)) (a : Point 2) {r : ℕ} (hr : 1≤r)
    (hgood : Good W delta A a r)
    (hf : coefficientFunctional (modelAt W delta A a r).alpha
      (modelAt W delta A a r).beta (modelAt W delta A a r).gamma≠0)
    (hnot : ¬GeometricallyTilted rho (modelAt W delta A a r).alpha
      (modelAt W delta A a r).beta (modelAt W delta A a r).gamma a r)
    (hRho : 1296*(W : ℝ)^7≤epsilon*rho)
    (hRadius : 324*(W : ℝ)^5≤epsilon*(r : ℝ)) :
    ExistsNormalizedVerticalApprox W epsilon A a r := by
  let m := modelAt W delta A a r
  have herror : modelError W A a r m<delta*(r : ℝ)^6 := hgood
  have hpower : (0 : ℝ)<(r : ℝ)^6 := by positivity
  have hdPower := mul_le_mul_of_nonneg_right hdelta hpower.le
  by_cases hg : m.gamma=0
  · have hm := horizontalMass_pos_of_nonconstant m hg hf
    refine ⟨normalizeVertical m,normalizeVertical_spec m hm,?_⟩
    rw [normalizeVertical_error m hg hm]
    have hsum : delta*(r : ℝ)^6<epsilon*(r : ℝ)^6 := by
      have hep := mul_pos hepsilon hpower
      linarith only [hdPower,hep]
    exact herror.trans hsum
  · have hfar := not_tilted_far rho hrho.le m a r hg hnot
    have hm := verticalizedModel_mass_pos rho hrho m a hr hg hfar
    have hbound := verticalized_disagreement_bound W hW rho epsilon hrho m a hr hg hfar hRho hRadius
    have htri := error_verticalized_le W A m a r
    have hsmall : modelError W A a r (verticalizedModel m a)<epsilon*(r : ℝ)^6 := by
      have hep := mul_pos hepsilon hpower
      linarith only [htri,hbound,herror,hdPower,hep]
    refine ⟨normalizeVertical (verticalizedModel m a),
      normalizeVertical_spec (verticalizedModel m a) hm,?_⟩
    rw [normalizeVertical_error (verticalizedModel m a) rfl hm]
    exact hsmall

def verticalFailureMark (W : ℕ) (epsilon : ℝ) (cutoff : ℕ)
    (A : Finset (Point 2)) (j : ℕ) (a : Point 2) : Prop :=
  cutoff≤ innerRadius j ∧ ¬ExistsNormalizedVerticalApprox W epsilon A a (innerRadius j)

theorem failure_implies_failed_or_tilted
    (W : ℕ) (hW : 2≤W) (rho epsilon delta : ℝ)
    {A : Finset (Point 2)} {B N R j cutoffBase cutoff : ℕ}
    (hrho : 0<rho) (hepsilon : 0<epsilon)
    (hd : delta≤epsilon/4) (hcross : (B : ℝ)^6*delta<1)
    (hreg : SourceRegularThrough A B N) (parent a : Point 2)
    (ha : a∈innerNet (actualBoundaryStarts A parent R) j)
    (hN : innerRadius j≤N) (hcut : cutoffBase≤cutoff)
    (hRho : 1296*(W : ℝ)^7≤epsilon*rho)
    (hRadius : 324*(W : ℝ)^5≤epsilon*(innerRadius j : ℝ))
    (hfailure : verticalFailureMark W epsilon cutoff A j a) :
    failedMark W delta cutoffBase A j a ∨
      tiltedMark W delta cutoffBase rho A j a := by
  have hactive : cutoffBase≤ innerRadius j := hcut.trans hfailure.1
  by_cases hgood : Good W delta A a (innerRadius j)
  · have hf := (innerNet_modelAt_crossing_witness hreg parent a ha hW hN hcross hgood).1
    by_cases ht : GeometricallyTilted rho
        (modelAt W delta A a (innerRadius j)).alpha
        (modelAt W delta A a (innerRadius j)).beta
        (modelAt W delta A a (innerRadius j)).gamma a (innerRadius j)
    · exact Or.inr ⟨hactive,hgood,ht⟩
    · exact False.elim (hfailure.2
        (normalized_vertical_of_good_not_tilted W (by omega) rho epsilon delta hrho hepsilon hd
          A a (innerRadius_pos j) hgood hf ht hRho hRadius))
  · exact Or.inl ⟨hactive,hgood⟩

theorem nodeWeight_le_two_marks (m f t : ℕ→Point 2→Prop) (j : ℕ) (a : Point 2)
    (h : m j a → f j a ∨ t j a) :
    nodeWeight m j a≤nodeWeight f j a+nodeWeight t j a := by
  by_cases hm : m j a
  · have hwm : nodeWeight m j a=(innerRadius j : ℝ)^5 := by
      simp only [nodeWeight,if_pos hm]
    rcases h hm with hf | ht
    · have hwf : nodeWeight f j a=(innerRadius j : ℝ)^5 := by
        simp only [nodeWeight,if_pos hf]
      rw [hwm,hwf]
      exact le_add_of_nonneg_right (nodeWeight_nonneg t j a)
    · have hwt : nodeWeight t j a=(innerRadius j : ℝ)^5 := by
        simp only [nodeWeight,if_pos ht]
      rw [hwm,hwt]
      exact le_add_of_nonneg_left (nodeWeight_nonneg f j a)
  · have hwm : nodeWeight m j a=0 := by simp only [nodeWeight,if_neg hm]
    rw [hwm]
    exact add_nonneg (nodeWeight_nonneg f j a) (nodeWeight_nonneg t j a)


/-- The actual model choice is vertical and normalized at EVERY node; its
strict approximation property holds on the proved-success nodes. Constants,
including the common Source model tolerance and prefix, precede ALL cuts. -/
theorem exists_actual_vertical_model_prevalence
    (Wmin : ℕ) (hWmin : 2≤Wmin) (epsilon : ℝ) (hepsilon : 0<epsilon)
    (deltaCap : ℝ) (hdeltaCap : 0<deltaCap) :
    ∃(W : ℕ)(rho : ℝ),Wmin≤W ∧ 10≤rho ∧
      ∀B : ℕ,∃L cutoff n ell : ℕ,∃delta Cstar : ℝ,
        1≤L ∧ 1≤cutoff ∧ n+1≤cutoff ∧
        0<delta ∧ delta≤deltaCap ∧ delta≤epsilon/4 ∧
        (B : ℝ)^6*delta<1 ∧ 0<Cstar ∧
        (∀(A : Finset (Point 2))(N : ℕ)(a : Point 2)(step : Letter 2)(r : ℕ),
          SourceRegularThrough A B N → a∈A → a*step.value∉A →
          cutoff≤r → r≤N → Good W delta A a r →
          ¬GeometricallyTilted rho (modelAt W delta A a r).alpha
            (modelAt W delta A a r).beta (modelAt W delta A a r).gamma a r →
          NormalizedVertical (verticalModelAt W epsilon A a r) ∧
            coefficientFunctional (verticalModelAt W epsilon A a r).alpha
              (verticalModelAt W epsilon A a r).beta
              (verticalModelAt W epsilon A a r).gamma≠0 ∧
            modelError W A a r (verticalModelAt W epsilon A a r)<epsilon*(r : ℝ)^6) ∧
        (∀(A : Finset (Point 2))(N : ℕ)(parent : Point 2)(R rhoMax T : ℕ),
          SourceRegularThrough A B N → 1≤R → L≤T →
          (∀j∈Finset.range T,innerRadius j≤rhoMax) → 6*rhoMax≤N →
          prefixChargeHorizon n*rhoMax≤N →
          R+prefixSpatial n*rhoMax+(n+1)≤N → rhoMax≤R → n+1≤R →
          (∑j∈Finset.range T,
            levelMass (actualBoundaryStarts A parent R)
              (verticalFailureMark W epsilon cutoff A) j)≤Cstar*(R : ℝ)^5) := by
  obtain ⟨K,hK,hpadded⟩ := exists_padded_actual_carleson
  let W := max Wmin (5+14*(K+4))
  have hWmin' : Wmin≤W := le_max_left _ _
  have hWbase : 5+14*(K+4)≤W := le_max_right _ _
  have hW2 : 2≤W := hWmin.trans hWmin'
  have hW1 : 1≤W := by omega
  let rho : ℝ := max 10 (1296*(W : ℝ)^7/epsilon)
  have hrho : 10≤rho := le_max_left _ _
  have hrho0 : 0<rho := by linarith only [hrho]
  have hRho : 1296*(W : ℝ)^7≤epsilon*rho := by
    have h := (div_le_iff₀ hepsilon).mp
      (le_max_right 10 (1296*(W : ℝ)^7/epsilon))
    change 1296*(W : ℝ)^7≤_
    nlinarith only [h]
  obtain ⟨rVert,hrVert⟩ := exists_nat_ge (max 1 (324*(W : ℝ)^5/epsilon))
  have hrVert1 : 1≤rVert := by
    have h : (1 : ℝ)≤(rVert : ℝ) := (le_max_left _ _).trans hrVert
    exact_mod_cast h
  have hRadiusVert : 324*(W : ℝ)^5≤epsilon*(rVert : ℝ) := by
    have h := (div_le_iff₀ hepsilon).mp ((le_max_right _ _).trans hrVert)
    nlinarith only [h]
  refine ⟨W,rho,hWmin',hrho,?_⟩
  intro B
  let safeCap := min deltaCap (min (epsilon/4) (1/(2*((B : ℝ)^6+1))))
  have hsafe : 0<safeCap := by
    unfold safeCap
    apply lt_min hdeltaCap
    apply lt_min (by positivity)
    positivity
  obtain ⟨L,oldCutoff,n,ell,delta,Ctilt,Cfailed,
    hL,hOld1,hOldn,hdelta,hCap,hCtilt,hCfailed,hCarleson⟩ :=
      hpadded W hWbase rho hrho B safeCap hsafe
  have hdCap : delta≤deltaCap := hCap.trans (min_le_left _ _)
  have hdEps : delta≤epsilon/4 :=
    hCap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdCross : delta≤1/(2*((B : ℝ)^6+1)) :=
    hCap.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcross : (B : ℝ)^6*delta<1 := by
    have hden : (0 : ℝ)<2*((B : ℝ)^6+1) := by positivity
    have hmult := (le_div_iff₀ hden).mp hdCross
    have hB6 : (0 : ℝ)≤(B : ℝ)^6 := by positivity
    nlinarith only [hmult,hdelta,hB6]
  let cutoff := max oldCutoff rVert
  let Cstar := 1+Ctilt+Cfailed
  have hCut1 : 1≤cutoff := hOld1.trans (le_max_left _ _)
  have hCutn : n+1≤cutoff := hOldn.trans (le_max_left _ _)
  have hCutOld : oldCutoff≤cutoff := le_max_left _ _
  have hCutVert : rVert≤cutoff := le_max_right _ _
  have hCstar : 0<Cstar := by dsimp only [Cstar];linarith only [hCtilt,hCfailed]
  have hRadius (r : ℕ) (hr : cutoff≤r) : 324*(W : ℝ)^5≤epsilon*(r : ℝ) := by
    have hreal : (rVert : ℝ)≤(r : ℝ) := by exact_mod_cast hCutVert.trans hr
    exact hRadiusVert.trans (mul_le_mul_of_nonneg_left hreal hepsilon.le)
  refine ⟨L,cutoff,n,ell,delta,Cstar,hL,hCut1,hCutn,hdelta,hdCap,hdEps,hcross,hCstar,?_,?_⟩
  · intro A N a step r hreg ha hout hcut hrN hgood hnot
    have hr1 := hCut1.trans hcut
    have hf := (modelAt_crossing_witness hreg a step ha hout hW2 hr1 hrN hcross hgood).1
    have hex := normalized_vertical_of_good_not_tilted W hW1 rho epsilon delta hrho0 hepsilon
      hdEps A a hr1 hgood hf hnot hRho (hRadius r hcut)
    have hnorm := verticalModelAt_normalized W epsilon A a r
    exact ⟨hnorm,normalizedVertical_nonconstant _ hnorm,verticalModelAt_error hex⟩
  · intro A N parent R rhoMax T hreg hR hLT hradii hlocalN hcapacity houter hrhoR hnR
    obtain ⟨hTiltMass,hFailedMass⟩ :=
      hCarleson A N parent R rhoMax T hreg hR hLT hradii hlocalN hcapacity houter hrhoR hnR
    let F := actualBoundaryStarts A parent R
    let vf := verticalFailureMark W epsilon cutoff A
    let fm := failedMark W delta oldCutoff A
    let tm := tiltedMark W delta oldCutoff rho A
    have hNode (j : ℕ) (hj : j∈Finset.range T) (a : Point 2) (ha : a∈innerNet F j) :
        nodeWeight vf j a≤nodeWeight fm j a+nodeWeight tm j a := by
      apply nodeWeight_le_two_marks
      intro hvf
      have hrN : innerRadius j≤N :=
        (hradii j hj).trans ((show rhoMax≤6*rhoMax by omega).trans hlocalN)
      exact failure_implies_failed_or_tilted W hW2 rho epsilon delta hrho0 hepsilon
        hdEps hcross hreg parent a ha hrN hCutOld hRho
        (hRadius (innerRadius j) hvf.1) hvf
    have hLevel (j : ℕ) (hj : j∈Finset.range T) :
        levelMass F vf j≤levelMass F fm j+levelMass F tm j := by
      have h := Finset.sum_le_sum (fun a ha => hNode j hj a ha)
      simpa only [levelMass,Finset.sum_add_distrib] using h
    have hSum := Finset.sum_le_sum (fun j hj => hLevel j hj)
    have hTwo :
        (∑j∈Finset.range T,levelMass F vf j)≤
          (Cfailed+Ctilt)*(R : ℝ)^5 := by
      simp only [Finset.sum_add_distrib] at hSum
      have hbounds := add_le_add hFailedMass hTiltMass
      exact hSum.trans (by convert hbounds using 1 <;> ring)
    have hCoeff : Cfailed+Ctilt≤Cstar := by dsimp only [Cstar];linarith
    exact hTwo.trans (mul_le_mul_of_nonneg_right hCoeff (by positivity))


end
end RicciVerification.L1VerticalModelPrevalence
end

#print axioms RicciVerification.L1VerticalModelPrevalence.exists_padded_boundary_hierarchy_contraction
#print axioms RicciVerification.L1VerticalModelPrevalence.exists_padded_actual_carleson
#print axioms RicciVerification.L1VerticalModelPrevalence.horizontalMass
#print axioms RicciVerification.L1VerticalModelPrevalence.horizontalMass_nonneg
#print axioms RicciVerification.L1VerticalModelPrevalence.horizontalMass_eq_zero_iff
#print axioms RicciVerification.L1VerticalModelPrevalence.horizontalMass_pos_of_nonconstant
#print axioms RicciVerification.L1VerticalModelPrevalence.horizontalMass_pos_of_coefficient
#print axioms RicciVerification.L1VerticalModelPrevalence.normalizeVertical
#print axioms RicciVerification.L1VerticalModelPrevalence.NormalizedVertical
#print axioms RicciVerification.L1VerticalModelPrevalence.normalizedVertical_nonconstant
#print axioms RicciVerification.L1VerticalModelPrevalence.normalizeVertical_spec
#print axioms RicciVerification.L1VerticalModelPrevalence.normalizeVertical_value
#print axioms RicciVerification.L1VerticalModelPrevalence.normalizeVertical_phase
#print axioms RicciVerification.L1VerticalModelPrevalence.normalizeVertical_modelCut
#print axioms RicciVerification.L1VerticalModelPrevalence.normalizeVertical_error
#print axioms RicciVerification.L1VerticalModelPrevalence.ExistsNormalizedVerticalApprox
#print axioms RicciVerification.L1VerticalModelPrevalence.unitVerticalFallback
#print axioms RicciVerification.L1VerticalModelPrevalence.unitVerticalFallback_spec
#print axioms RicciVerification.L1VerticalModelPrevalence.verticalModelAt
#print axioms RicciVerification.L1VerticalModelPrevalence.verticalModelAt_normalized
#print axioms RicciVerification.L1VerticalModelPrevalence.verticalModelAt_error
#print axioms RicciVerification.L1VerticalModelPrevalence.verticalizedModel
#print axioms RicciVerification.L1VerticalModelPrevalence.verticalizedModel_cut
#print axioms RicciVerification.L1VerticalModelPrevalence.not_tilted_far
#print axioms RicciVerification.L1VerticalModelPrevalence.verticalizedModel_mass_pos
#print axioms RicciVerification.L1VerticalModelPrevalence.verticalized_disagreement_bound
#print axioms RicciVerification.L1VerticalModelPrevalence.error_verticalized_le
#print axioms RicciVerification.L1VerticalModelPrevalence.normalized_vertical_of_good_not_tilted
#print axioms RicciVerification.L1VerticalModelPrevalence.verticalFailureMark
#print axioms RicciVerification.L1VerticalModelPrevalence.failure_implies_failed_or_tilted
#print axioms RicciVerification.L1VerticalModelPrevalence.nodeWeight_le_two_marks
#print axioms RicciVerification.L1VerticalModelPrevalence.exists_actual_vertical_model_prevalence
