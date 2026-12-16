module

public import RicciVerification.L1HierarchyTiltedContraction
public import RicciVerification.HeisenbergWideModelFamily
public import RicciVerification.L1GoodScaleHorizon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual finite tilted-plane Carleson bounds for the constructed LOCAL hierarchy.

This implements a separately credited mathematical_review AI draft with
primary elaboration fixes as recorded. The author wrote the imported
hierarchy/tilt/sampling suppliers and participated in shared NY/CK/source
planning; these bodies and authored imported implementations are excluded
from independent review by this author. Any later authorized focused native
check is separately receipted and concerns only this new changed leaf.

The accepted hierarchy theorem used global boundaryStarts A. An independently
constructed innerNet on actualBoundaryStarts A parent R is NOT identified
with a subset of that global hierarchy. This leaf proves the actual
finite-boundary-subset variant using the same exact finite fiber geometry,
then instantiates that variant on the literal local crossing-start set.
The original global cut A is unchanged in every model, energy, charge and
SourceRegularThrough occurrence.

Good is ALREADY the accepted STRICT source-model error predicate for the
actual modelAt choice. There is no unjustified <=/strict equivalence.
The active cutoff is raised to max(baseCutoff,n+1); monotonicity of masked
weights and zero inactive fibers pay this change. The charged level sum is
EXACTLY reindexed to failedWideCenters over the active finite level set.

The actual Source ALL-failed-innerNet theorem bounds that sum. Actual
regular-boundary packing bounds each retained top level, using net
separation, subset membership and actual inside crossings. No model
assignment, failed-charge bound, contraction, top-mass estimate or Carleson
conclusion is left as a premise of the final actual-cut theorem.

All constants are selected BEFORE A, parent, R, rho, N or the finite height.
The local 6*rho horizon pays fiber geometry; the distinct Source outer
horizon pays R+rho for top packing. Prefix capacity, minimum active radius,
outer radius and original SourceRegularThrough horizon stay explicit.
When rho<=R and n+1<=R, the ACTUAL regularBadMassBudget formula gives a
fixed positive constant times R^5. It does not require an unjustified
doubled-outer-radius bound.

The active bottom cutoff and the finite hierarchy's top-L remainder are
accounted for as displayed. Bottom microscopic profiles, preservation of
a bad vertical profile, graph/corona stopping regions and the critical
H5 NY endpoint remain separate. N may be instantiated as the original
14*globalRadius only when ALL displayed local/capacity/outer guards fit;
no larger regularity horizon is asserted.

The finite-boundary proof explicitly adapts mathematical_review's accepted
Hierarchy22 implementation with Primary fixes; its model data remain the
Source-authored WideModelFamily25. Root's actual hierarchy accounting,
Source's all-failed-prefix packing and canonical finite sum/filter,
Haar-independent scalar, ordered-power and proof-producing arithmetic APIs
retain their separately recorded authorship and pinned Apache2 notices.
No canonical implementation is copied or modified. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option Elab.async false
open Set Filter MeasureTheory
open scoped Topology Pointwise symmDiff BigOperators RealInnerProductSpace InnerProductSpace
namespace RicciVerification.L1ActualTiltedPlaneCarleson
noncomputable section
open Lattice L1Perimeter
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergWideModelFamily
open L1OrientedPlaneStability L1CharacteristicCenterStability L1CharacteristicCenterCovariance
open L1CrossingPlaneWitness L1UniformPlaneTileSampling L1TwoModelPlaneComparison
open L1TiltedBoundaryConcentration L1HierarchyTiltedContraction
open L1NestedInnerCells L1NestedMarkedPacking L1MacroscopicChargePacking
open L1MacroscopicChargeBands L1BoundaryNetMass L1FiniteTestPacking L1CountableGoodScale
attribute [local instance] Classical.propDecidable

def finiteFiber (F : Finset (Point 2)) (mark : ℕ→Point 2→Prop)
    (j J : ℕ) (a : Point 2) : Finset (Point 2) :=
  (innerNet F j).filter (fun b => b∈innerCluster F J a ∧ mark j b)

theorem mem_finiteFiber (F : Finset (Point 2)) (mark : ℕ→Point 2→Prop)
    (j J : ℕ) (a b : Point 2) :
    b∈finiteFiber F mark j J a ↔
      b∈innerNet F j ∧ b∈innerCluster F J a ∧ mark j b := by
  simp only [finiteFiber,Finset.mem_filter]

theorem finiteFiber_separated (F : Finset (Point 2)) (mark : ℕ→Point 2→Prop)
    (j J : ℕ) (a : Point 2) : WordSeparated (innerRadius j) (finiteFiber F mark j J a) := by
  intro b hb c hc hbc
  exact innerNet_separated F j b ((mem_finiteFiber F mark j J a b).mp hb).1
    c ((mem_finiteFiber F mark j J a c).mp hc).1 hbc

theorem finiteFiber_outer (F : Finset (Point 2)) (mark : ℕ→Point 2→Prop)
    (j J : ℕ) (a : Point 2) :
    ∀b∈finiteFiber F mark j J a,b∈leftWordBall a (5*innerRadius J) := by
  intro b hb
  exact innerCluster_outer F J a ((mem_finiteFiber F mark j J a b).mp hb).2.1

theorem finiteFiber_crossings (A F : Finset (Point 2))
    (hF : ∀b∈F,b∈A ∧ ∃s : Letter 2,b*s.value∉A)
    (mark : ℕ→Point 2→Prop) (j J : ℕ) (a : Point 2) :
    ∀b∈finiteFiber F mark j J a,b∈A ∧ ∃s : Letter 2,b*s.value∉A := by
  intro b hb
  exact hF b (innerNet_subset F j ((mem_finiteFiber F mark j J a b).mp hb).1)

theorem finite_fiberMass_eq (F : Finset (Point 2)) (mark : ℕ→Point 2→Prop)
    (j J : ℕ) (a : Point 2) :
    fiberMass F mark j J a=((finiteFiber F mark j J a).card : ℝ)*(innerRadius j : ℝ)^5 := by
  calc
    _=∑_b∈finiteFiber F mark j J a,(innerRadius j : ℝ)^5 := by
      unfold fiberMass finiteFiber nodeWeight
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _hb
      by_cases hc : b∈innerCluster F J a <;>
        by_cases hm : mark j b <;> simp only [hc,hm,ite_true,ite_false,and_self,and_false,false_and]
    _=_ := by simp

theorem universal_finite_fiber_mass_bound {A : Finset (Point 2)} {B N : ℕ}
    (hreg : SourceRegularThrough A B N) (F : Finset (Point 2))
    (hF : ∀b∈F,b∈A ∧ ∃s : Letter 2,b*s.value∉A)
    (mark : ℕ→Point 2→Prop) (j L : ℕ) (a : Point 2)
    (hN : 5*innerRadius (j+L)+innerRadius j≤N) :
    fiberMass F mark j (j+L) a≤(6 : ℝ)^5*(B : ℝ)^10*(innerRadius (j+L) : ℝ)^5 := by
  let S := finiteFiber F mark j (j+L) a
  have hr : 1≤ innerRadius j := Nat.succ_le_iff.mpr (innerRadius_pos j)
  have hR := fine_radius_le_coarse j L
  have hp := sourceRegularThrough_boundary_packing hreg a hr hN
    (finiteFiber_outer F mark j (j+L) a)
    (finiteFiber_separated F mark j (j+L) a)
    (finiteFiber_crossings A F hF mark j (j+L) a)
  have hrad : 5*innerRadius (j+L)+innerRadius j≤6*innerRadius (j+L) := by omega
  have hNat : S.card*(innerRadius j)^5≤6^5*B^10*(innerRadius (j+L))^5 := by
    calc
      _≤B^10*(5*innerRadius (j+L)+innerRadius j)^5 := hp
      _≤B^10*(6*innerRadius (j+L))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad 5)
      _=_ := by ring
  rw [finite_fiberMass_eq]
  exact_mod_cast hNat

theorem inactive_finite_fiber_zero (F : Finset (Point 2)) (W r0 : ℕ)
    (delta tilt : ℝ) (A : Finset (Point 2)) (j J : ℕ) (a : Point 2)
    (h : ¬r0≤ innerRadius j) :
    fiberMass F (tiltedMark W delta r0 tilt A) j J a=0 := by
  unfold fiberMass nodeWeight tiltedMark
  simp only [h,false_and,ite_false,ite_self,Finset.sum_const_zero]

/-- All constants precede the cut. K/W precede rho and the lag; the lag is
fixed before the sampling cutoff and error tolerance. -/
theorem exists_finite_boundary_hierarchy_contraction :
    ∃K W : ℕ,1≤K ∧ W=5+14*(K+4) ∧
      ∀rho : ℝ,10≤rho → ∀B : ℕ,
        ∃C L r0 : ℕ,∃delta : ℝ,
          8≤C ∧ 2*rho+1≤(C : ℝ) ∧ 1≤L ∧ 1≤r0 ∧ 0<delta ∧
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
  let W : ℕ := 5+14*(K+4)
  have hWK : K+4≤W := by dsimp only [W];omega
  refine ⟨K,W,hK,rfl,?_⟩
  intro rho hrho B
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
  let delta : ℝ := min deltaCount
    (min (cappedErrorTolerance M tauCenter)
      (min (crossingErrorTolerance B M) (crossingErrorTolerance B 1)))
  have hdelta : 0<delta := lt_min hdeltaCount
    (lt_min (cappedErrorTolerance_pos M htauCenter)
      (lt_min (crossingErrorTolerance_pos B M) (crossingErrorTolerance_pos B 1)))
  have hdCount : delta≤deltaCount := min_le_left _ _
  have hdCenter : delta≤cappedErrorTolerance M tauCenter :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hdParent : delta≤crossingErrorTolerance B M :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdChild : delta≤crossingErrorTolerance B 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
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
          _=W*R := by dsimp only [W];ring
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
  refine ⟨C,L,r0,delta,hC8,hCrho,hL,hr01,hdelta,hMHorizon,hMGap,hlocal,?_⟩
  intro A F N T hreg hF hLT hHorizons
  apply hierarchy_half_packing F (tiltedMark W delta r0 rho A)
    (failedMark W delta r0 A) T L hLT ((6 : ℝ)^5*(B : ℝ)^10) (by positivity)
  intro j hj a ha
  exact hlocal A F N j a hreg hF ha (hHorizons j hj)


theorem nodeWeight_mono_mark (mark other : ℕ→Point 2→Prop) (j : ℕ)
    (h : ∀p,mark j p→ other j p) (a : Point 2) :
    nodeWeight mark j a≤nodeWeight other j a := by
  by_cases hm : mark j a
  · have ho := h a hm
    simp only [nodeWeight,if_pos hm,if_pos ho,le_refl]
  · rw [nodeWeight,if_neg hm]
    exact nodeWeight_nonneg other j a

theorem fiberMass_mono_mark (F : Finset (Point 2))
    (mark other : ℕ→Point 2→Prop) (j J : ℕ) (a : Point 2)
    (h : ∀p,mark j p→ other j p) :
    fiberMass F mark j J a≤fiberMass F other j J a := by
  unfold fiberMass
  apply Finset.sum_le_sum
  intro p _hp
  by_cases hc : p∈innerCluster F J a
  · rw [if_pos hc,if_pos hc]
    exact nodeWeight_mono_mark mark other j h p
  · simpa only [if_neg hc] using (le_refl (0 : ℝ))

/-- The new active cutoff is paid; no old low-radius stability is asserted. -/
theorem enlarge_active_cutoff_bound
    (F A : Finset (Point 2)) (W baseCutoff cutoff : ℕ) (delta tilt Cb : ℝ)
    (j J : ℕ) (a : Point 2) (hcutoff : baseCutoff≤cutoff)
    (hR : innerRadius j≤ innerRadius J) (hCb : 0≤Cb)
    (hlocal : fiberMass F (tiltedMark W delta baseCutoff tilt A) j J a≤
      (1/2 : ℝ)*nodeWeight (tiltedMark W delta baseCutoff tilt A) J a+
        Cb*nodeWeight (failedMark W delta baseCutoff A) J a) :
    fiberMass F (tiltedMark W delta cutoff tilt A) j J a≤
      (1/2 : ℝ)*nodeWeight (tiltedMark W delta cutoff tilt A) J a+
        Cb*nodeWeight (failedMark W delta cutoff A) J a := by
  by_cases hp : cutoff≤ innerRadius J
  · have hbase : baseCutoff≤ innerRadius J := hcutoff.trans hp
    have htilt : tiltedMark W delta baseCutoff tilt A J a↔tiltedMark W delta cutoff tilt A J a := by
      simp only [tiltedMark,hbase,hp,true_and]
    have hfail : failedMark W delta baseCutoff A J a↔failedMark W delta cutoff A J a := by
      simp only [failedMark,hbase,hp,true_and]
    have hwTilt : nodeWeight (tiltedMark W delta baseCutoff tilt A) J a=
        nodeWeight (tiltedMark W delta cutoff tilt A) J a := by
      simp only [nodeWeight,htilt]
    have hwFail : nodeWeight (failedMark W delta baseCutoff A) J a=
        nodeWeight (failedMark W delta cutoff A) J a := by
      simp only [nodeWeight,hfail]
    have hm := fiberMass_mono_mark F (tiltedMark W delta cutoff tilt A)
      (tiltedMark W delta baseCutoff tilt A) j J a
      (fun p h => ⟨hcutoff.trans h.1,h.2⟩)
    have h := hm.trans hlocal
    rwa [hwTilt,hwFail] at h
  · have hj : ¬cutoff≤ innerRadius j := fun h => hp (h.trans hR)
    rw [inactive_finite_fiber_zero F W cutoff delta tilt A j J a hj]
    exact add_nonneg
      (mul_nonneg (by norm_num) (nodeWeight_nonneg (tiltedMark W delta cutoff tilt A) J a))
      (mul_nonneg hCb (nodeWeight_nonneg (failedMark W delta cutoff A) J a))

theorem nodeWeight_le_radius (mark : ℕ→Point 2→Prop) (j : ℕ) (a : Point 2) :
    nodeWeight mark j a≤(innerRadius j : ℝ)^5 := by
  unfold nodeWeight
  split_ifs
  · exact le_rfl
  · positivity

theorem actual_level_mass_bound {A : Finset (Point 2)} {B N : ℕ}
    (hreg : SourceRegularThrough A B N) (parent : Point 2) (R rho j : ℕ)
    (mark : ℕ→Point 2→Prop) (hrad : innerRadius j≤rho) (hN : R+rho≤N) :
    levelMass (actualBoundaryStarts A parent R) mark j≤
      (B : ℝ)^10*(((R+rho : ℕ) : ℝ)^5) := by
  let F := actualBoundaryStarts A parent R
  have hcontained : ∀a∈innerNet F j,a∈leftWordBall parent R := by
    intro a ha
    exact ((mem_actualBoundaryStarts_iff A parent a R).mp (innerNet_subset F j ha)).2.1
  have hcross : ∀a∈innerNet F j,a∈A ∧ ∃s : Letter 2,a*s.value∉A := by
    intro a ha
    have h := (mem_actualBoundaryStarts_iff A parent a R).mp (innerNet_subset F j ha)
    exact ⟨h.1,h.2.2⟩
  have hp := sourceRegularThrough_boundary_packing hreg parent
    (Nat.succ_le_iff.mpr (innerRadius_pos j))
    ((Nat.add_le_add (le_refl R) hrad).trans hN) hcontained
    (innerNet_separated F j) hcross
  have hNat : (innerNet F j).card*(innerRadius j)^5≤B^10*(R+rho)^5 :=
    hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add (le_refl R) hrad) 5))
  calc
    _≤∑_a∈innerNet F j,(innerRadius j : ℝ)^5 :=
      Finset.sum_le_sum (fun a _ha => nodeWeight_le_radius mark j a)
    _=((innerNet F j).card : ℝ)*(innerRadius j : ℝ)^5 := by simp
    _≤_ := by exact_mod_cast hNat

theorem active_failed_level_mass (F A : Finset (Point 2)) (W cutoff j : ℕ)
    (delta : ℝ) (hactive : cutoff≤ innerRadius j) :
    levelMass F (failedMark W delta cutoff A) j=
      ((failedWideCenters W delta A (innerRadius j) (innerNet F j)).card : ℝ)*
        (innerRadius j : ℝ)^5 := by
  calc
    _=∑_a∈(innerNet F j).filter (fun a => ¬Good W delta A a (innerRadius j)),
        (innerRadius j : ℝ)^5 := by
      unfold levelMass nodeWeight failedMark
      rw [Finset.sum_filter]
      simp only [hactive,true_and]
    _=_ := by rw [failedWideCenters_eq_filter_not_good];simp

theorem inactive_failed_level_mass (F A : Finset (Point 2)) (W cutoff j : ℕ)
    (delta : ℝ) (hactive : ¬cutoff≤ innerRadius j) :
    levelMass F (failedMark W delta cutoff A) j=0 := by
  unfold levelMass nodeWeight failedMark
  simp only [hactive,false_and,ite_false,Finset.sum_const_zero]

/-- Exact finite active-level reindexing, including empty filtered sets. -/
theorem failed_mass_eq_active_sum (F A : Finset (Point 2)) (W cutoff T : ℕ) (delta : ℝ) :
    (∑j∈Finset.range T,levelMass F (failedMark W delta cutoff A) j)=
      ∑j∈(Finset.range T).filter (fun j => cutoff≤ innerRadius j),
        ((failedWideCenters W delta A (innerRadius j) (innerNet F j)).card : ℝ)*
          (innerRadius j : ℝ)^5 := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases ha : cutoff≤ innerRadius j
  · rw [if_pos ha]
    exact active_failed_level_mass F A W cutoff j delta ha
  · rw [if_neg ha]
    exact inactive_failed_level_mass F A W cutoff j delta ha

def prefixSpatial (n : ℕ) : ℕ := 14*(n+5)+(n+1)*(n+1)

theorem source_outer_pays_top_horizon {n R rho N : ℕ}
    (houter : R+prefixSpatial n*rho+(n+1)≤N) : R+rho≤N := by
  have hc : 1≤prefixSpatial n := by unfold prefixSpatial;omega
  have hm : rho≤prefixSpatial n*rho := by
    simpa only [one_mul] using Nat.mul_le_mul hc (le_refl rho)
  omega

def budgetCoefficient (B d H M ell : ℕ) : ℝ :=
  ((((ell+macroLogWidth M)*chargeOverlapConstant (14*(H+4)+M*d) : ℕ) : ℝ))*
    (d : ℝ)*(B : ℝ)^5*((((14*(H+4)+M*d+2 : ℕ) : ℝ))^5)

theorem budgetCoefficient_nonneg (B d H M ell : ℕ) : 0≤budgetCoefficient B d H M ell := by
  unfold budgetCoefficient
  positivity

/-- The actual budget is bounded without an unjustified doubled-radius guard. -/
theorem regular_budget_le_R_five (B d H M ell R rho : ℕ)
    (hrho : rho≤R) (hd : d≤R) :
    regularBadMassBudget B d H M ell R rho≤budgetCoefficient B d H M ell*(R : ℝ)^5 := by
  let c : ℕ := 14*(H+4)+M*d
  have hmul : c*rho≤c*R := Nat.mul_le_mul_left c hrho
  have houter : R+c*rho+d≤(c+2)*R := by
    calc
      _≤R+c*R+R := Nat.add_le_add (Nat.add_le_add (le_refl R) hmul) hd
      _=_ := by ring
  have hcast : ((R+c*rho+d : ℕ) : ℝ)≤((c+2 : ℕ) : ℝ)*(R : ℝ) := by
    exact_mod_cast houter
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (R+c*rho+d)) hcast 5
  let a : ℝ := ((((ell+macroLogWidth M)*chargeOverlapConstant c : ℕ) : ℝ))*
    (d : ℝ)*(B : ℝ)^5
  have ha : 0≤a := by dsimp only [a];positivity
  calc
    _=a*(((R+c*rho+d : ℕ) : ℝ)^5) := rfl
    _≤a*((((c+2 : ℕ) : ℝ)*(R : ℝ))^5) := mul_le_mul_of_nonneg_left hpow ha
    _=budgetCoefficient B d H M ell*(R : ℝ)^5 := by
      unfold budgetCoefficient
      dsimp only [a,c]
      ring

theorem top_level_sum_bound {A : Finset (Point 2)} {B N : ℕ}
    (hreg : SourceRegularThrough A B N) (parent : Point 2) (R rho T L : ℕ)
    (mark : ℕ→Point 2→Prop) (hLT : L≤T)
    (hradii : ∀j∈Finset.range T,innerRadius j≤rho) (hN : R+rho≤N) :
    (∑j∈Finset.range L,levelMass (actualBoundaryStarts A parent R) mark ((T-L)+j))≤
      (L : ℝ)*(B : ℝ)^10*(((R+rho : ℕ) : ℝ)^5) := by
  calc
    _≤∑_j∈Finset.range L,(B : ℝ)^10*(((R+rho : ℕ) : ℝ)^5) := by
      apply Finset.sum_le_sum
      intro j hj
      have hindex : (T-L)+j<T := by have h:=Finset.mem_range.mp hj;omega
      exact actual_level_mass_bound hreg parent R rho ((T-L)+j) mark
        (hradii _ (Finset.mem_range.mpr hindex)) hN
    _=_ := by simp;ring

def carlesonCoefficient (B L n ell : ℕ) : ℝ :=
  64*(L : ℝ)*(B : ℝ)^10+
    2*((6 : ℝ)^5*(B : ℝ)^10)*
      ((((prefixDirections n).card : ℝ)*budgetCoefficient B (n+1) (n+1) (n+1) ell)/
        prefixTopThreshold n)

theorem carlesonCoefficient_nonneg (B L n ell : ℕ) : 0≤carlesonCoefficient B L n ell := by
  have ht := prefixTopThreshold_pos n
  have hb := budgetCoefficient_nonneg B (n+1) (n+1) (n+1) ell
  unfold carlesonCoefficient
  positivity

theorem displayed_bound_le_R_five (B L n ell R rho : ℕ)
    (hrho : rho≤R) (hn : n+1≤R) :
    2*(L : ℝ)*(B : ℝ)^10*(((R+rho : ℕ) : ℝ)^5)+
      2*((6 : ℝ)^5*(B : ℝ)^10)*
        ((((prefixDirections n).card : ℝ)*
          regularBadMassBudget B (n+1) (n+1) (n+1) ell R rho)/prefixTopThreshold n)≤
      carlesonCoefficient B L n ell*(R : ℝ)^5 := by
  have hRadius : ((R+rho : ℕ) : ℝ)≤2*(R : ℝ) := by exact_mod_cast (show R+rho≤2*R by omega)
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (R+rho)) hRadius 5
  have hTop :
      2*(L : ℝ)*(B : ℝ)^10*(((R+rho : ℕ) : ℝ)^5)≤
        64*(L : ℝ)*(B : ℝ)^10*(R : ℝ)^5 := by
    calc
      _≤(2*(L : ℝ)*(B : ℝ)^10)*((2*(R : ℝ))^5) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _=_ := by ring
  have hbudget := regular_budget_le_R_five B (n+1) (n+1) (n+1) ell R rho hrho hn
  have hdiv :
      (((prefixDirections n).card : ℝ)*
        regularBadMassBudget B (n+1) (n+1) (n+1) ell R rho)/prefixTopThreshold n≤
      ((((prefixDirections n).card : ℝ)*budgetCoefficient B (n+1) (n+1) (n+1) ell)/
        prefixTopThreshold n)*(R : ℝ)^5 := by
    have hmul := mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg (prefixDirections n).card)
    have h := div_le_div_of_nonneg_right hmul (prefixTopThreshold_pos n).le
    convert h using 1 <;> ring
  have hBad := mul_le_mul_of_nonneg_left hdiv
    (by positivity : (0 : ℝ)≤2*((6 : ℝ)^5*(B : ℝ)^10))
  have h := add_le_add hTop hBad
  unfold carlesonCoefficient
  convert h using 1 <;> ring

/-- An ACTUAL finite tilt Carleson bound: no assigned models, failed-charge
budget, top-mass estimate or geometric contraction is an input. -/
theorem exists_actual_tilted_plane_carleson :
    ∃K W : ℕ,1≤K ∧ W=5+14*(K+4) ∧
      ∀tilt : ℝ,10≤tilt → ∀B : ℕ,
        ∃L cutoff n ell : ℕ,∃delta Cstar : ℝ,
          1≤L ∧ 1≤cutoff ∧ n+1≤cutoff ∧ 0<delta ∧ 0<Cstar ∧
          ∀(A : Finset (Point 2))(N : ℕ)(parent : Point 2)(R rho T : ℕ),
            SourceRegularThrough A B N → 1≤R → L≤T →
            (∀j∈Finset.range T,innerRadius j≤rho) → 6*rho≤N →
            prefixChargeHorizon n*rho≤N →
            R+prefixSpatial n*rho+(n+1)≤N →
            ((∑j∈Finset.range T,
                levelMass (actualBoundaryStarts A parent R) (tiltedMark W delta cutoff tilt A) j)≤
              2*(L : ℝ)*(B : ℝ)^10*(((R+rho : ℕ) : ℝ)^5)+
                2*((6 : ℝ)^5*(B : ℝ)^10)*
                  ((((prefixDirections n).card : ℝ)*
                    regularBadMassBudget B (n+1) (n+1) (n+1) ell R rho)/prefixTopThreshold n)) ∧
            (rho≤R → n+1≤R →
              (∑j∈Finset.range T,
                levelMass (actualBoundaryStarts A parent R) (tiltedMark W delta cutoff tilt A) j)≤
                  Cstar*(R : ℝ)^5) := by
  obtain ⟨K,W,hK,hW,hselected⟩ := exists_finite_boundary_hierarchy_contraction
  refine ⟨K,W,hK,hW,?_⟩
  intro tilt htilt B
  obtain ⟨C,L,baseCutoff,delta,_hC,_hTilt,hL,hbaseCutoff,hdelta,_hLag,_hGap,hLocal,_hPeriod⟩ :=
    hselected tilt htilt B
  obtain ⟨n,ell,hFailed⟩ := exists_innerNet_failed_wide_packing B W delta hdelta
  let cutoff := max baseCutoff (n+1)
  let Cb : ℝ := (6 : ℝ)^5*(B : ℝ)^10
  let Cstar : ℝ := 1+carlesonCoefficient B L n ell
  have hcut1 : 1≤cutoff := hbaseCutoff.trans (le_max_left _ _)
  have hcutn : n+1≤cutoff := le_max_right _ _
  have hcutbase : baseCutoff≤cutoff := le_max_left _ _
  have hCstar : 0<Cstar := by
    have h := carlesonCoefficient_nonneg B L n ell
    dsimp only [Cstar]
    linarith only [h]
  refine ⟨L,cutoff,n,ell,delta,Cstar,hL,hcut1,hcutn,hdelta,hCstar,?_⟩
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
  refine ⟨hUpper,?_⟩
  intro hrhoR hnR
  have hAbsorbed := hUpper.trans (displayed_bound_le_R_five B L n ell R rho hrhoR hnR)
  have hC : carlesonCoefficient B L n ell≤Cstar := by dsimp only [Cstar];linarith
  exact hAbsorbed.trans (mul_le_mul_of_nonneg_right hC (by positivity))

end
end RicciVerification.L1ActualTiltedPlaneCarleson
end

#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.finiteFiber
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.mem_finiteFiber
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.finiteFiber_separated
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.finiteFiber_outer
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.finiteFiber_crossings
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.finite_fiberMass_eq
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.universal_finite_fiber_mass_bound
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.inactive_finite_fiber_zero
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.exists_finite_boundary_hierarchy_contraction
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.nodeWeight_mono_mark
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.fiberMass_mono_mark
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.enlarge_active_cutoff_bound
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.nodeWeight_le_radius
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.actual_level_mass_bound
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.active_failed_level_mass
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.inactive_failed_level_mass
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.failed_mass_eq_active_sum
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.prefixSpatial
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.source_outer_pays_top_horizon
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.budgetCoefficient
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.budgetCoefficient_nonneg
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.regular_budget_le_R_five
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.top_level_sum_bound
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.carlesonCoefficient
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.carlesonCoefficient_nonneg
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.displayed_bound_le_R_five
#print axioms RicciVerification.L1ActualTiltedPlaneCarleson.exists_actual_tilted_plane_carleson
