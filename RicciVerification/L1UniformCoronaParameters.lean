module

public import RicciVerification.L1AdjacentVerticalModelCoherence
public import RicciVerification.L1MicroscopicVerticalBand
public import RicciVerification.L1CoherentAngularPacking
public import RicciVerification.L1CommonRegionCellGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic.Omega

/-! Uniform actual corona parameters and one common vertical model choice.

Author: mathematical_review Codex AI. This implements a separately credited
AI draft with primary elaboration fixes as recorded. The author wrote
imported sampling, adjacent-coherence, hierarchy/tilt, vertical-prevalence
and other suppliers, and participated in shared NY/CK/source strategy.
These new bodies and authored imported implementations are excluded from
the author's independent review counts. Any focused cached-import native
check is separately receipted; no ancestor rebuild, successful replay,
full-closure audit, Comparator or completed NY claim is made.

The constants are selected BEFORE EVERY actual finite global cut:
theta -> fixed finite palette/common signed word cost ->
kappa/Whitney cutoff -> localization divisor/floor and angular macro ->
fixed observation collar -> adjacent tolerance independent of W ->
actual vertical error epsilon -> ONE actual W and source tolerance ->
ONE shared lag, prefix, charge depth, bottom cutoff and failure budget.
The adjacent theorem's strengthened order is used; there is no circular
window/tolerance selection and no change of modelAt after its choice.

UniformParameters is CONSTRUCTED from accepted actual suppliers. Its
failure-budget and adjacent-supplier proof fields are derived here, not
assumed as additional stopping or corona hypotheses. All selected models,
including defaults, are genuinely gamma=0 with positive horizontal L1
normalization one. Actual eligibility supplies their literal finite model
error. The same global cut is retained in all phase/run/source statements.

The strict angular cap is epsilon*B^6*(4096*d)^6<1. A SEPARATE positive
floor-error cap also derives epsilon*B^6<((2D)^6)^(-1), exactly as needed
by the actual regional/selected-pivot model graph theorem. Both caps are
selected BEFORE W/model choice, rather than inferred from one another.
Actual floor
arithmetic derives radius<=4096*d*anglePhase and positive phase scales.
The resulting natural-cardinality smallness uses true modelRegion and
affineDisagreement, with no assumed phase agreement or endpoint budget.
The actual active failure mass uses the SAME W/epsilon/prefix and original
capacity/outer/horizon guards. No arbitrary assigned model is substituted.

The final cutoff is allowed to be arbitrarily large. ALL original shifts
up to cutoff^2 are paid separately by the actual microscopic energy theorem,
with explicit 8*cutoff+2<=R and 2R<=N guards. No small-cutoff assertion,
inactive-node Carleson bound, desired profile premise or original14R horizon
upgrade is introduced. Actual root/stopping construction, regional graph
localization and the final critical H5 endpoint remain separate assemblies.

Reuse's angular palette/charge and Root's microscopic/graph suppliers retain
their separate provenance. Source's affine/witness/model/actual region
interfaces are reused unchanged. Canonical choice, finite sums, source group
words, floors, ordered powers and proof-producing arithmetic retain pinned
Lean/Mathlib original authorship and Apache2 notices. No canonical source
or accepted owned source is modified; no custom axiom/global instance is added.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option maxRecDepth 100000
set_option Elab.async false
open scoped Pointwise symmDiff BigOperators Topology RealInnerProductSpace InnerProductSpace
namespace RicciVerification.L1UniformCoronaParameters
noncomputable section
open RicciVerification.Lattice L1Perimeter
open L1NestedInnerCells L1CoherentStoppingHierarchy L1NestedMarkedPacking
open L1ActualTiltedPlaneCarleson L1VerticalModelPrevalence L1AdjacentVerticalModelCoherence
open L1HierarchyTiltedContraction L1OrientedPlaneStability
open HeisenbergWideModelFamily L1MacroscopicChargePacking L1FiniteTestPacking
open L1CoherentAngularPacking L1AngularDirectionPalette L1AngularRunCharge
open L1MicroscopicVerticalBand
attribute [local instance] Classical.propDecidable

def continuationTheta : ℝ := 1/4096
def ratioTheta : ℝ := 1/16384
def paletteScale : ℕ := 262144
def directionBudget : ℕ := 156*paletteScale
def fixedPalette : Finset (Point 2) := directionPalette paletteScale
def whitneyThreshold : ℕ := 2*(16*(15+1)+28672+10)+1
def fixedKappa : ℕ := max 14336 whitneyThreshold
def localizationDivisor : ℕ := max (4*fixedKappa) (4096*directionBudget)
def minimumWindow (K : ℕ) : ℕ :=
  max (8*fixedKappa) (max 209 (5+14*(K+4)))

/- Keep the symbolic finite palette opaque while instantiating its proved
interfaces; unfolding a concrete enormous finite direction set is unnecessary. -/
attribute [local irreducible] paletteScale L1AngularDirectionPalette.directionPalette


theorem fixed_constants :
    1≤paletteScale ∧ 1≤directionBudget ∧
      0<continuationTheta ∧ 0<ratioTheta ∧ 16≤(paletteScale : ℝ)*ratioTheta ∧
      14336≤fixedKappa ∧ whitneyThreshold≤fixedKappa ∧
      4*fixedKappa≤localizationDivisor ∧ 4096*directionBudget≤localizationDivisor := by
  norm_num [paletteScale,directionBudget,continuationTheta,ratioTheta,
    fixedKappa,whitneyThreshold,localizationDivisor]

theorem fixedPalette_spec (g : Point 2) (hg : g∈fixedPalette) :
    (g.x≠0 ∨ g.y≠0) ∧ doubledSymmetricZ g=0 ∧ g∈wordBall 2 directionBudget := by
  unfold fixedPalette at hg
  simpa only [directionBudget] using directionPalette_spec paletteScale fixed_constants.1 g hg

theorem fixedPalette_component_stop (a b : Fin 4→ℝ)
    (ha : (∑i,|a i|)=1) (hb : (∑i,|b i|)=1) (k : Fin 4)
    (hk : (1/4 : ℝ)≤|a k|) (hclose : |b k-a k|≤1/128)
    (hstop : ∃i,continuationTheta< |b i-a i|) :
    ∃g∈fixedPalette,1≤sourceDirectional b g ∧ sourceDirectional a g≤ -1 ∧
      (g.x≠0 ∨ g.y≠0) ∧ doubledSymmetricZ g=0 ∧ g∈wordBall 2 directionBudget := by
  obtain ⟨j,_hjk,hgap⟩ := ratio_gap_of_component_stop continuationTheta fixed_constants.2.2.1
    a b ha hb k hk hclose hstop
  have hgap' : ratioTheta≤|b j/b k-a j/a k| := by
    simpa only [continuationTheta,ratioTheta,show (1/4096 : ℝ)/4=1/16384 by norm_num] using hgap
  obtain ⟨g,hg,hp,hn,_hz,_hw⟩ := exists_opposed_palette_direction paletteScale
    fixed_constants.1 ratioTheta fixed_constants.2.2.2.1 fixed_constants.2.2.2.2.1
    a b ha hb k j hk hclose hgap'
  have hg' : g∈fixedPalette := by simpa only [fixedPalette] using hg
  exact ⟨g,hg',hp,hn,fixedPalette_spec g hg'⟩

def angularErrorCap (B : ℕ) : ℝ :=
  1/(2*((B : ℝ)^6+1)*(((4096*directionBudget : ℕ) : ℝ)^6))

theorem angularErrorCap_pos (B : ℕ) : 0<angularErrorCap B := by
  have hd : 0<directionBudget := by have h:=fixed_constants.2.1;omega
  have hs : (0 : ℝ)<((4096*directionBudget : ℕ) : ℝ) := by
    exact_mod_cast (show 0<4096*directionBudget by omega)
  unfold angularErrorCap
  positivity

theorem angular_error_cap_strict (B : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon)
    (hcap : epsilon≤angularErrorCap B) :
    (B : ℝ)^6*epsilon*(((4096*directionBudget : ℕ) : ℝ)^6)<1 := by
  have hs : (0 : ℝ)<(((4096*directionBudget : ℕ) : ℝ)^6) := by
    have hd : 0<directionBudget := by have h:=fixed_constants.2.1;omega
    positivity
  have hden : (0 : ℝ)<2*((B : ℝ)^6+1)*(((4096*directionBudget : ℕ) : ℝ)^6) := by positivity
  have hp := mul_pos hepsilon hs
  have hb : (0 : ℝ)≤(B : ℝ)^6 := by positivity
  have hpB := mul_nonneg hb hp.le
  unfold angularErrorCap at hcap
  have hm' := (le_div_iff₀ hden).mp hcap
  nlinarith only [hm',hp,hpB]


def floorErrorCap (B : ℕ) : ℝ :=
  1/(2*((B : ℝ)^6+1)*(2*(localizationDivisor : ℝ))^6)

theorem floorErrorCap_pos (B : ℕ) : 0<floorErrorCap B := by
  have hd : 0<directionBudget := by have h:=fixed_constants.2.1;omega
  have hD := fixed_constants.2.2.2.2.2.2.2.2
  have hDp : (0 : ℝ)<(localizationDivisor : ℝ) := by
    exact_mod_cast (show 0<localizationDivisor by omega)
  unfold floorErrorCap
  positivity

theorem floor_error_cap_strict (B : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon)
    (hcap : epsilon≤floorErrorCap B) :
    (B : ℝ)^6*epsilon<((2*(localizationDivisor : ℝ))^6)⁻¹ := by
  have hd : 0<directionBudget := by have h:=fixed_constants.2.1;omega
  have hD := fixed_constants.2.2.2.2.2.2.2.2
  have hDp : (0 : ℝ)<(localizationDivisor : ℝ) := by
    exact_mod_cast (show 0<localizationDivisor by omega)
  have hs : (0 : ℝ)<(2*(localizationDivisor : ℝ))^6 := by positivity
  have hden : (0 : ℝ)<2*((B : ℝ)^6+1)*(2*(localizationDivisor : ℝ))^6 := by positivity
  unfold floorErrorCap at hcap
  have hm := (le_div_iff₀ hden).mp hcap
  have hp := mul_pos hepsilon hs
  have hb : (0 : ℝ)≤(B : ℝ)^6 := by positivity
  have hpB := mul_nonneg hb hp.le
  have hprod : (B : ℝ)^6*epsilon*(2*(localizationDivisor : ℝ))^6<1 := by
    nlinarith only [hm,hp,hpB]
  have hdiv := (lt_div_iff₀ hs).mpr hprod
  simpa only [one_div] using hdiv


/-- Every proof field below is discharged by exists_uniform_parameters;
none is an extra hypothesis of that construction. -/
structure UniformParameters (B : ℕ) (userErrorCap : ℝ) where
  observationK : ℕ
  adjacentRadius : ℕ
  adjacentTolerance : ℝ
  W : ℕ
  epsilon : ℝ
  sourceTolerance : ℝ
  tilt : ℝ
  lag : ℕ
  cutoff : ℕ
  n : ℕ
  ell : ℕ
  failureConstant : ℝ
  observation_pos : 1≤observationK
  adjacentRadius_pos : 1≤adjacentRadius
  adjacentTolerance_pos : 0<adjacentTolerance
  window_geometry : 8*fixedKappa≤W
  window_anchors : 209≤W
  window_adjacent : 5+14*(observationK+4)≤W
  epsilon_pos : 0<epsilon
  epsilon_cap : epsilon≤userErrorCap
  epsilon_adjacent : epsilon≤adjacentTolerance
  epsilon_angular : (B : ℝ)^6*epsilon*(((4096*directionBudget : ℕ) : ℝ)^6)<1
  epsilon_floor : (B : ℝ)^6*epsilon<((2*(localizationDivisor : ℝ))^6)⁻¹
  sourceTolerance_pos : 0<sourceTolerance
  sourceTolerance_cap : sourceTolerance≤userErrorCap
  sourceTolerance_quarter : sourceTolerance≤epsilon/4
  sourceTolerance_crossing : (B : ℝ)^6*sourceTolerance<1
  tilt_large : 10≤tilt
  lag_pos : 1≤lag
  cutoff_pos : 1≤cutoff
  cutoff_prefix : n+1≤cutoff
  cutoff_adjacent : adjacentRadius≤cutoff
  cutoff_localization : localizationDivisor≤cutoff
  cutoff_angular : 4096*directionBudget≤cutoff
  failureConstant_pos : 0<failureConstant
  adjacentSupplier :
    ∀W' : ℕ,5+14*(observationK+4)≤W' →
      ∀(A : Finset (Point 2))(N r R : ℕ)(a b : Point 2)(step : Letter 2)
        (parent child : AffineModel),
        SourceRegularThrough A B N → adjacentRadius≤r → r≤N → R=16*r →
        b∈leftWordBall a (5*R) → b∈A → b*step.value∉A →
        NormalizedVertical parent → NormalizedVertical child →
        modelError W' A a R parent≤adjacentTolerance*(R : ℝ)^6 →
        modelError W' A b r child≤adjacentTolerance*(r : ℝ)^6 →
        ∀i : Fin 4,|coefficientVector parent.alpha parent.beta i-
          coefficientVector child.alpha child.beta i|≤1/65536
  sourceSuccess :
    ∀(A : Finset (Point 2))(N : ℕ)(a : Point 2)(step : Letter 2)(r : ℕ),
      SourceRegularThrough A B N → a∈A → a*step.value∉A →
      cutoff≤r → r≤N → Good W sourceTolerance A a r →
      ¬GeometricallyTilted tilt (modelAt W sourceTolerance A a r).alpha
        (modelAt W sourceTolerance A a r).beta (modelAt W sourceTolerance A a r).gamma a r →
      ExistsNormalizedVerticalApprox W epsilon A a r
  activeFailureBudget :
    ∀(A : Finset (Point 2))(N : ℕ)(parent : Point 2)(R rho T : ℕ),
      SourceRegularThrough A B N → 1≤R → lag≤T →
      (∀j∈Finset.range T,innerRadius j≤rho) → 6*rho≤N →
      prefixChargeHorizon n*rho≤N →
      R+prefixSpatial n*rho+(n+1)≤N → rho≤R → n+1≤R →
      (∑j∈Finset.range T,
        levelMass (actualBoundaryStarts A parent R)
          (verticalFailureMark W epsilon cutoff A) j)≤failureConstant*(R : ℝ)^5

/-- One common selection, with every scalar/window/prefix/cutoff fixed BEFORE A.
The user cap may impose any further positive error margin before model choice. -/
theorem exists_uniform_parameters (B : ℕ) (userErrorCap : ℝ) (hcap : 0<userErrorCap) :
    Nonempty (UniformParameters B userErrorCap) := by
  obtain ⟨K,hK,hAdj⟩ := exists_adjacent_component_threshold
  obtain ⟨rAdj,epsilonAdj,hrAdj,hepsilonAdj,hAdjacent⟩ := hAdj B
  let cap := min userErrorCap (min (angularErrorCap B) (floorErrorCap B))
  have hcapPos : 0<cap := lt_min hcap (lt_min (angularErrorCap_pos B) (floorErrorCap_pos B))
  let epsilon := min epsilonAdj cap
  have hepsilon : 0<epsilon := lt_min hepsilonAdj hcapPos
  have hepsAdj : epsilon≤epsilonAdj := min_le_left _ _
  have hepsCap : epsilon≤cap := min_le_right _ _
  have hepsUser : epsilon≤userErrorCap := hepsCap.trans (min_le_left _ _)
  have hepsAngular : (B : ℝ)^6*epsilon*(((4096*directionBudget : ℕ) : ℝ)^6)<1 :=
    angular_error_cap_strict B epsilon hepsilon
      (hepsCap.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hepsFloor : (B : ℝ)^6*epsilon<((2*(localizationDivisor : ℝ))^6)⁻¹ :=
    floor_error_cap_strict B epsilon hepsilon
      (hepsCap.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hWmin : 2≤minimumWindow K := by
    have h209 : 209≤minimumWindow K := (le_max_left _ _).trans (le_max_right _ _)
    omega
  obtain ⟨W,tilt,hW,htilt,hSelected⟩ :=
    exists_actual_vertical_model_prevalence (minimumWindow K) hWmin epsilon hepsilon cap hcapPos
  obtain ⟨L,baseCutoff,n,ell,delta,Cstar,hL,hBase,hBaseN,hdelta,hdCap,hdQuarter,
    hdCross,hCstar,hSuccess,hFailure⟩ := hSelected B
  let cutoff := max baseCutoff (max rAdj localizationDivisor)
  have hCutBase : baseCutoff≤cutoff := le_max_left _ _
  have hCutAdj : rAdj≤cutoff := (le_max_left _ _).trans (le_max_right _ _)
  have hCutD : localizationDivisor≤cutoff := (le_max_right _ _).trans (le_max_right _ _)
  have hCutMacro : 4096*directionBudget≤cutoff :=
    fixed_constants.2.2.2.2.2.2.2.2.trans hCutD
  have hWgeo : 8*fixedKappa≤W := (le_max_left _ _).trans hW
  have hWanchor : 209≤W := ((le_max_left _ _).trans (le_max_right _ _)).trans hW
  have hWadj : 5+14*(K+4)≤W := ((le_max_right _ _).trans (le_max_right _ _)).trans hW
  refine ⟨{
    observationK := K
    adjacentRadius := rAdj
    adjacentTolerance := epsilonAdj
    W := W
    epsilon := epsilon
    sourceTolerance := delta
    tilt := tilt
    lag := L
    cutoff := cutoff
    n := n
    ell := ell
    failureConstant := Cstar
    observation_pos := hK
    adjacentRadius_pos := hrAdj
    adjacentTolerance_pos := hepsilonAdj
    window_geometry := hWgeo
    window_anchors := hWanchor
    window_adjacent := hWadj
    epsilon_pos := hepsilon
    epsilon_cap := hepsUser
    epsilon_adjacent := hepsAdj
    epsilon_angular := hepsAngular
    epsilon_floor := hepsFloor
    sourceTolerance_pos := hdelta
    sourceTolerance_cap := hdCap.trans (min_le_left _ _)
    sourceTolerance_quarter := hdQuarter
    sourceTolerance_crossing := hdCross
    tilt_large := htilt
    lag_pos := hL
    cutoff_pos := hBase.trans hCutBase
    cutoff_prefix := hBaseN.trans hCutBase
    cutoff_adjacent := hCutAdj
    cutoff_localization := hCutD
    cutoff_angular := hCutMacro
    failureConstant_pos := hCstar
    adjacentSupplier := hAdjacent
    sourceSuccess := ?_
    activeFailureBudget := ?_
  }⟩
  · intro A N a step r hreg ha hout hr hrN hgood hnot
    have h := hSuccess A N a step r hreg ha hout (hCutBase.trans hr) hrN hgood hnot
    exact ⟨verticalModelAt W epsilon A a r,h.1,h.2.2⟩
  · intro A N parent R rho T hreg hR hLT hradii hlocalN hcapacity houter hrhoR hnR
    have hOld := hFailure A N parent R rho T hreg hR hLT hradii hlocalN hcapacity houter hrhoR hnR
    apply le_trans _ hOld
    apply Finset.sum_le_sum
    intro j _hj
    unfold levelMass
    apply Finset.sum_le_sum
    intro a _ha
    apply nodeWeight_mono_mark
    intro x h
    exact ⟨hCutBase.trans h.1,h.2⟩


variable {B : ℕ} {userErrorCap : ℝ}

def selectedModel (p : UniformParameters B userErrorCap) (A : Finset (Point 2))
    (v : CellTag) : AffineModel :=
  verticalModelAt p.W p.epsilon A v.2 (innerRadius v.1)

def selectedCoefficients (p : UniformParameters B userErrorCap) (A : Finset (Point 2))
    (v : CellTag) : Fin 4→ℝ :=
  coefficientVector (selectedModel p A v).alpha (selectedModel p A v).beta

def selectedVertical (p : UniformParameters B userErrorCap) (A : Finset (Point 2))
    (v : CellTag) : VerticalModel :=
  (selectedCoefficients p A v,(selectedModel p A v).d)

def selectedRegion (p : UniformParameters B userErrorCap) (v : CellTag) : Finset (Point 2) :=
  modelRegion p.W v.2 (innerRadius v.1)

def eligibleNode (p : UniformParameters B userErrorCap) (A : Finset (Point 2))
    (v : CellTag) : Prop :=
  p.cutoff≤ innerRadius v.1 ∧
    ExistsNormalizedVerticalApprox p.W p.epsilon A v.2 (innerRadius v.1)

def activeFailure (p : UniformParameters B userErrorCap) (A : Finset (Point 2))
    (v : CellTag) : Prop :=
  p.cutoff≤ innerRadius v.1 ∧ ¬eligibleNode p A v

theorem selectedModel_spec (p : UniformParameters B userErrorCap)
    (A : Finset (Point 2)) (v : CellTag) :
    NormalizedVertical (selectedModel p A v) ∧
      coefficientFunctional (selectedModel p A v).alpha (selectedModel p A v).beta
        (selectedModel p A v).gamma≠0 := by
  have h := verticalModelAt_normalized p.W p.epsilon A v.2 (innerRadius v.1)
  exact ⟨h,normalizedVertical_nonconstant _ h⟩

theorem selectedCoefficients_mass (p : UniformParameters B userErrorCap)
    (A : Finset (Point 2)) (v : CellTag) :
    (∑i,|selectedCoefficients p A v i|)=1 :=
  normalizedVertical_vector_mass _ (selectedModel_spec p A v).1

theorem selectedVertical_fields (p : UniformParameters B userErrorCap)
    (A : Finset (Point 2)) (v : CellTag) :
    modelAlpha (selectedVertical p A v)=(selectedModel p A v).alpha ∧
      modelBeta (selectedVertical p A v)=(selectedModel p A v).beta := by
  constructor <;> funext j <;> fin_cases j <;> rfl

theorem eligible_model_error (p : UniformParameters B userErrorCap)
    (A : Finset (Point 2)) (v : CellTag) (hv : eligibleNode p A v) :
    modelError p.W A v.2 (innerRadius v.1) (selectedModel p A v)<
      p.epsilon*(innerRadius v.1 : ℝ)^6 :=
  verticalModelAt_error hv.2

theorem source_good_not_tilted_eligible (p : UniformParameters B userErrorCap)
    (A : Finset (Point 2)) (N : ℕ) (v : CellTag) (step : Letter 2)
    (hreg : SourceRegularThrough A B N) (ha : v.2∈A) (hout : v.2*step.value∉A)
    (hactive : p.cutoff≤ innerRadius v.1) (hN : innerRadius v.1≤N)
    (hgood : Good p.W p.sourceTolerance A v.2 (innerRadius v.1))
    (hnot : ¬GeometricallyTilted p.tilt
      (modelAt p.W p.sourceTolerance A v.2 (innerRadius v.1)).alpha
      (modelAt p.W p.sourceTolerance A v.2 (innerRadius v.1)).beta
      (modelAt p.W p.sourceTolerance A v.2 (innerRadius v.1)).gamma v.2 (innerRadius v.1)) :
    eligibleNode p A v :=
  ⟨hactive,p.sourceSuccess A N v.2 step (innerRadius v.1) hreg ha hout hactive hN hgood hnot⟩

theorem activeFailure_eq (p : UniformParameters B userErrorCap)
    (A : Finset (Point 2)) (v : CellTag) :
    activeFailure p A v ↔ verticalFailureMark p.W p.epsilon p.cutoff A v.1 v.2 := by
  unfold activeFailure eligibleNode verticalFailureMark
  tauto

theorem actual_active_failure_budget (p : UniformParameters B userErrorCap)
    (A : Finset (Point 2)) (N : ℕ) (parent : Point 2) (R rho T : ℕ)
    (hreg : SourceRegularThrough A B N) (hR : 1≤R) (hLT : p.lag≤T)
    (hradii : ∀j∈Finset.range T,innerRadius j≤rho) (hlocal : 6*rho≤N)
    (hcapacity : prefixChargeHorizon p.n*rho≤N)
    (houter : R+prefixSpatial p.n*rho+(p.n+1)≤N) (hrho : rho≤R) (hn : p.n+1≤R) :
    (∑j∈Finset.range T,
      levelMass (actualBoundaryStarts A parent R) (fun j a => activeFailure p A (j,a)) j)≤
        p.failureConstant*(R : ℝ)^5 := by
  have he : (fun j a => activeFailure p A (j,a))=
      verticalFailureMark p.W p.epsilon p.cutoff A := by
    funext j a
    exact propext (activeFailure_eq p A (j,a))
  rw [he]
  exact p.activeFailureBudget A N parent R rho T hreg hR hLT hradii hlocal hcapacity houter hrho hn

theorem eligible_localization_min (p : UniformParameters B userErrorCap)
    (A : Finset (Point 2)) (v : CellTag) (hv : eligibleNode p A v) :
    localizationDivisor≤ innerRadius v.1 ∧ 4096*directionBudget≤ innerRadius v.1 :=
  ⟨p.cutoff_localization.trans hv.1,p.cutoff_angular.trans hv.1⟩

theorem angle_phase_bounds {d r : ℕ} (hd : 1≤d) (hr : 4096*d≤r) :
    1≤anglePhase d r ∧ anglePhase d r≤r ∧ r≤(4096*d)*anglePhase d r := by
  obtain ⟨hTime,_hTscale,_hSeed,hPhase,_hPhaseTop,hLower,_hUpper⟩ :=
    angle_scale_bounds hd hr (le_refl (16*r))
  have hDouble := L1CoarseScaleChoice.radius_le_double_M_scale
    (by decide : 1≤(16 : ℕ)) (show 16≤angleTime d r by omega)
  have hTimeCap : angleTime d r≤32*anglePhase d r := by
    simpa only [anglePhase,L1CoarseScaleChoice.coarseScale,show 2*(16 : ℕ)=32 by norm_num] using hDouble
  have hPhaseLe : anglePhase d r≤r :=
    (Nat.div_le_self (angleTime d r) 16).trans (Nat.div_le_self r (64*d))
  refine ⟨hPhase,hPhaseLe,?_⟩
  calc
    r≤128*d*angleTime d r := hLower
    _≤128*d*(32*anglePhase d r) := Nat.mul_le_mul_left (128*d) hTimeCap
    _=(4096*d)*anglePhase d r := by ring

theorem eligible_phase_horizon (p : UniformParameters B userErrorCap)
    (A : Finset (Point 2)) (v : CellTag) (hv : eligibleNode p A v)
    (N : ℕ) (hN : innerRadius v.1≤N) :
    1≤anglePhase directionBudget (innerRadius v.1) ∧
      anglePhase directionBudget (innerRadius v.1)≤N := by
  have h := angle_phase_bounds fixed_constants.2.1 (eligible_localization_min p A v hv).2
  exact ⟨h.1,h.2.1.trans hN⟩

/-- The natural-cardinality angular smallness is a CONSEQUENCE of the same
actual model error and paid floor bounds, not a stopping-data assumption. -/
theorem eligible_angular_smallness (p : UniformParameters B userErrorCap)
    (A : Finset (Point 2)) (v : CellTag) (hv : eligibleNode p A v) :
    B^6*(affineDisagreement A (selectedRegion p v)
      (modelAlpha (selectedVertical p A v)) (modelBeta (selectedVertical p A v))
      0 (selectedVertical p A v).2).card<
        (anglePhase directionBudget (innerRadius v.1))^6 := by
  let r := innerRadius v.1
  let s := 4096*directionBudget
  let phase := anglePhase directionBudget r
  let E := (affineDisagreement A (selectedRegion p v)
    (modelAlpha (selectedVertical p A v)) (modelBeta (selectedVertical p A v))
    0 (selectedVertical p A v).2).card
  have hbounds := angle_phase_bounds fixed_constants.2.1 (eligible_localization_min p A v hv).2
  have hPhaseNat : 1≤phase := by simpa only [phase,r] using hbounds.1
  have hphase : (0 : ℝ)<(phase : ℝ) := by
    exact_mod_cast (show 0<phase from Nat.zero_lt_one.trans_le hPhaseNat)
  have hScale : (r : ℝ)≤(s : ℝ)*(phase : ℝ) := by exact_mod_cast hbounds.2.2
  have hpow : (r : ℝ)^6≤(s : ℝ)^6*(phase : ℝ)^6 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg r) hScale 6
  have hE : (E : ℝ)<p.epsilon*(r : ℝ)^6 := by
    have h := eligible_model_error p A v hv
    rw [modelError_eq_affineDisagreement] at h
    have hg := (selectedModel_spec p A v).1.1
    have hfields := selectedVertical_fields p A v
    dsimp only [E]
    rw [hfields.1,hfields.2]
    change ((affineDisagreement A (selectedRegion p v)
      (selectedModel p A v).alpha (selectedModel p A v).beta 0 (selectedModel p A v).d).card : ℝ)<
        p.epsilon*(r : ℝ)^6
    simpa only [selectedRegion,hg,r] using h
  have hEreal : (B : ℝ)^6*(E : ℝ)<(phase : ℝ)^6 := by
    calc
      _≤(B : ℝ)^6*(p.epsilon*(r : ℝ)^6) :=
        mul_le_mul_of_nonneg_left hE.le (by positivity)
      _≤(B : ℝ)^6*(p.epsilon*((s : ℝ)^6*(phase : ℝ)^6)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow p.epsilon_pos.le) (by positivity)
      _=((B : ℝ)^6*p.epsilon*(s : ℝ)^6)*(phase : ℝ)^6 := by ring
      _<1*(phase : ℝ)^6 := mul_lt_mul_of_pos_right p.epsilon_angular (pow_pos hphase 6)
      _=(phase : ℝ)^6 := one_mul _
  exact_mod_cast hEreal


/-- Same actual model selection at adjacent radii, with the supplied source
crossing and parent-center displacement. No component bound is an input. -/
theorem adjacent_selected_models (p : UniformParameters B userErrorCap)
    (A : Finset (Point 2)) (N r R : ℕ) (a b : Point 2) (step : Letter 2)
    (hreg : SourceRegularThrough A B N) (hcut : p.cutoff≤r) (hrN : r≤N)
    (hscale : R=16*r) (hnear : b∈leftWordBall a (5*R))
    (hb : b∈A) (hout : b*step.value∉A)
    (hparent : ExistsNormalizedVerticalApprox p.W p.epsilon A a R)
    (hchild : ExistsNormalizedVerticalApprox p.W p.epsilon A b r) :
    ∀i : Fin 4,
      |coefficientVector (verticalModelAt p.W p.epsilon A a R).alpha
          (verticalModelAt p.W p.epsilon A a R).beta i-
        coefficientVector (verticalModelAt p.W p.epsilon A b r).alpha
          (verticalModelAt p.W p.epsilon A b r).beta i|≤1/65536 := by
  have hPE := (verticalModelAt_error hparent).le.trans
    (mul_le_mul_of_nonneg_right p.epsilon_adjacent (by positivity))
  have hQE := (verticalModelAt_error hchild).le.trans
    (mul_le_mul_of_nonneg_right p.epsilon_adjacent (by positivity))
  exact p.adjacentSupplier p.W p.window_adjacent A N r R a b step
    (verticalModelAt p.W p.epsilon A a R) (verticalModelAt p.W p.epsilon A b r)
    hreg (p.cutoff_adjacent.trans hcut) hrN hscale hnear hb hout
    (verticalModelAt_normalized _ _ _ _ _) (verticalModelAt_normalized _ _ _ _ _) hPE hQE

theorem adjacent_node_coefficients (p : UniformParameters B userErrorCap)
    (A : Finset (Point 2)) (N j : ℕ) (a b : Point 2) (step : Letter 2)
    (hreg : SourceRegularThrough A B N) (hrN : innerRadius j≤N)
    (hnear : b∈leftWordBall a (5*innerRadius (j+1)))
    (hb : b∈A) (hout : b*step.value∉A)
    (hparent : eligibleNode p A (j+1,a)) (hchild : eligibleNode p A (j,b)) :
    ∀i : Fin 4,|selectedCoefficients p A (j+1,a) i-
      selectedCoefficients p A (j,b) i|≤1/65536 :=
  adjacent_selected_models p A N (innerRadius j) (innerRadius (j+1)) a b step
    hreg hchild.1 hrN (innerRadius_succ j) hnear hb hout hparent.2 hchild.2

/-- Every excluded low-radius band belongs to the one global microscopic
central-shift range. This is not a bound on a sum of inactive node masses. -/
theorem inactive_shift_is_microscopic (p : UniformParameters B userErrorCap)
    (j k : ℕ) (hinactive : innerRadius j<p.cutoff) (hk : k≤(innerRadius j)^2) :
    k≤p.cutoff^2 :=
  hk.trans (Nat.pow_le_pow_left hinactive.le 2)

/-- ALL finite bottom shifts are paid from the ORIGINAL cut and start set.
The chosen cutoff can be arbitrarily large; the horizon guards stay explicit. -/
theorem actual_microscopic_bottom_profile (p : UniformParameters B userErrorCap)
    {A T : Finset (Point 2)} {N R K : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2)
    (hT : T⊆leftWordBall a R) (hK : K≤p.cutoff^2)
    (hsmall : 8*p.cutoff+2≤R) (hN : 2*R≤N) :
    ‖localCutVerticalVector A T K‖≤
      32*(p.cutoff : ℝ)*((8*p.cutoff+2 : ℕ) : ℝ)*(B : ℝ)^5*(R : ℝ)^5 :=
  regular_microscopic_radius_five hreg a hT hK hsmall hN

/-- A literal cut-independent parameter choice; subsequent A-dependent models
are evaluated only AFTER this common choice. -/
def parameters (B : ℕ) (userErrorCap : ℝ) (hcap : 0<userErrorCap) :
    UniformParameters B userErrorCap :=
  Classical.choice (exists_uniform_parameters B userErrorCap hcap)


end
end RicciVerification.L1UniformCoronaParameters
end

#print axioms RicciVerification.L1UniformCoronaParameters.continuationTheta
#print axioms RicciVerification.L1UniformCoronaParameters.ratioTheta
#print axioms RicciVerification.L1UniformCoronaParameters.paletteScale
#print axioms RicciVerification.L1UniformCoronaParameters.directionBudget
#print axioms RicciVerification.L1UniformCoronaParameters.fixedPalette
#print axioms RicciVerification.L1UniformCoronaParameters.whitneyThreshold
#print axioms RicciVerification.L1UniformCoronaParameters.fixedKappa
#print axioms RicciVerification.L1UniformCoronaParameters.localizationDivisor
#print axioms RicciVerification.L1UniformCoronaParameters.minimumWindow
#print axioms RicciVerification.L1UniformCoronaParameters.fixed_constants
#print axioms RicciVerification.L1UniformCoronaParameters.fixedPalette_spec
#print axioms RicciVerification.L1UniformCoronaParameters.fixedPalette_component_stop
#print axioms RicciVerification.L1UniformCoronaParameters.angularErrorCap
#print axioms RicciVerification.L1UniformCoronaParameters.angularErrorCap_pos
#print axioms RicciVerification.L1UniformCoronaParameters.angular_error_cap_strict
#print axioms RicciVerification.L1UniformCoronaParameters.floorErrorCap
#print axioms RicciVerification.L1UniformCoronaParameters.floorErrorCap_pos
#print axioms RicciVerification.L1UniformCoronaParameters.floor_error_cap_strict
#print axioms RicciVerification.L1UniformCoronaParameters.UniformParameters
#print axioms RicciVerification.L1UniformCoronaParameters.exists_uniform_parameters
#print axioms RicciVerification.L1UniformCoronaParameters.selectedModel
#print axioms RicciVerification.L1UniformCoronaParameters.selectedCoefficients
#print axioms RicciVerification.L1UniformCoronaParameters.selectedVertical
#print axioms RicciVerification.L1UniformCoronaParameters.selectedRegion
#print axioms RicciVerification.L1UniformCoronaParameters.eligibleNode
#print axioms RicciVerification.L1UniformCoronaParameters.activeFailure
#print axioms RicciVerification.L1UniformCoronaParameters.selectedModel_spec
#print axioms RicciVerification.L1UniformCoronaParameters.selectedCoefficients_mass
#print axioms RicciVerification.L1UniformCoronaParameters.selectedVertical_fields
#print axioms RicciVerification.L1UniformCoronaParameters.eligible_model_error
#print axioms RicciVerification.L1UniformCoronaParameters.source_good_not_tilted_eligible
#print axioms RicciVerification.L1UniformCoronaParameters.activeFailure_eq
#print axioms RicciVerification.L1UniformCoronaParameters.actual_active_failure_budget
#print axioms RicciVerification.L1UniformCoronaParameters.eligible_localization_min
#print axioms RicciVerification.L1UniformCoronaParameters.angle_phase_bounds
#print axioms RicciVerification.L1UniformCoronaParameters.eligible_phase_horizon
#print axioms RicciVerification.L1UniformCoronaParameters.eligible_angular_smallness
#print axioms RicciVerification.L1UniformCoronaParameters.adjacent_selected_models
#print axioms RicciVerification.L1UniformCoronaParameters.adjacent_node_coefficients
#print axioms RicciVerification.L1UniformCoronaParameters.inactive_shift_is_microscopic
#print axioms RicciVerification.L1UniformCoronaParameters.actual_microscopic_bottom_profile
#print axioms RicciVerification.L1UniformCoronaParameters.parameters
