module

public import RicciVerification.L1CommonRegionCellGeometry
public import RicciVerification.L1CoarseScaleChoice
public import RicciVerification.L1ResolvedBoundaryGraph
public import RicciVerification.L1BoundaryNetMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual regional graph in an explicit dominant X1 frame.

Author: source_inventory Codex AI, exclusively authorized to author this ONE
new leaf and excluded from independent body review. Earlier common-cell,
stopping-distance, ancestor/inner-cell, phase/model, resolved-pair and shared
NY/CK planning contributions are disclosed. Initial drafting is source-only;
any focused native check of THIS changed leaf with cached imports is separately
receipted. No ancestor rebuild, successful-source replay, full audit or
Comparator acceptance is asserted.

Every actual region node carries a VERTICAL affine model: gamma=0, the
four horizontal coefficients have L1 mass one, and literal finite error on
modelRegion W is strictly below epsilon*radius^6. Its four coefficient
components differ from the root model's by at most 1/128. The root X1
coefficient has absolute value at least 1/4 and dominates the other three;
EITHER sign is allowed. These are explicit regional model/coherence inputs,
not a claim that an arbitrary cut or stopping criterion supplies them.

The new common_cell_of_gauge_bound reuses the actual minimum-cost and first
ancestor construction from this author's accepted CommonRegionCellGeometry.
It needs only rho<=64*Rtop, without requiring endpoints in the root cluster
or its radius32 ball. For the complementary far case rho>64*Rtop, the actual
root itself supplies the common model domain. Thus the boundary domain is
the actual inside crossing set in root word ball Ldom*Rtop, for any FIXED
Ldom>=32, with W>=8*kappa and W>=Ldom+1. No root-cell X1-convexity or canonical
hierarchy equivariance under an axis change is asserted.

The regional minimum radius is at least D, D>=4*kappa, kappa>=14336. The
localization scale is the ACTUAL floor s=radius/D. The natural division
inequality radius<=2D*s and the scalar guard
B^6*epsilon<1/(2D)^6 derive the finite error bound B^6*error<s^6. The
smaller-scale error is NOT an additional model premise. Source regularity
is the original SourceRegularThrough A B N; Rtop<=N pays s<=N.

Component coherence derives the nonzero common-cell X1 pivot and bounds the
other three coefficients by twice it. gamma=0 pays the central tilt guard.
Actual common-model availability and every Source resolved-pair condition
are therefore conclusions. The separately credited Reuse graph supplier
then constructs the actual selected skeleton, ConeFree, interpolating graph,
polygon slope, critical rounded-graph perimeter and word-cover tracking.

This is an X1-FRAME theorem with explicit models/coherence and eligibility.
It does not select an arbitrary root pivot, transport a classical net under
axis changes, derive adjacent coherence, bound angular stops, identify cut
and graph, or prove a corona/NY endpoint.

Root's coherent-label recursion, Reuse's actual graph/word tracking and
polygon extension, Math's natural floor-scale inequality, and the owned
model/source-word/phase suppliers retain their separately recorded provenance.
Canonical finite sets/choice, inverse/division, absolute values and ordered
algebra retain the pinned Lean/Mathlib contributors and Apache 2.0 notices.
No canonical implementation is copied or modified, no global instance or
custom axiom is introduced.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
open scoped Pointwise BigOperators
namespace RicciVerification.L1RegionalGraph
noncomputable section
open RicciVerification.Lattice L1Perimeter L1NestedInnerCells
open L1CoherentStoppingHierarchy L1CoherentRegionAncestors L1CoherentStoppingDistance
open L1CommonRegionCellGeometry L1ResolvedBoundaryConeFree L1ResolvedBoundaryGraph
open L1VariableRadiusSkeleton L1PolygonCones L1PolygonConeGraphExtension
open HeisenbergWideModelFamily L1MacroscopicChargePacking L1BoundaryNetMass HilbertVertical
attribute [local instance] Classical.propDecidable

def VerticalUnitModel (m : AffineModel) : Prop :=
  m.gamma=0 ∧ (∑i : Fin 2,|m.alpha i|)+(∑i : Fin 2,|m.beta i|)=1

def ComponentCoherent (root m : AffineModel) : Prop :=
  ∀i : Fin 2,|m.alpha i-root.alpha i|≤1/128 ∧ |m.beta i-root.beta i|≤1/128

def RootX1Dominant (m : AffineModel) : Prop :=
  (1/4 : ℝ)≤|m.alpha 1| ∧
    ∀i : Fin 2,|m.alpha i|≤|m.alpha 1| ∧ |m.beta i|≤|m.alpha 1|

def RegionalModelData (A : Finset (Point 2)) (S : Finset CellTag)
    (top : CellTag) (W : ℕ) (epsilon : ℝ) (models : CellTag→AffineModel) : Prop :=
  ∀v∈S,VerticalUnitModel (models v) ∧
    modelError W A v.2 (innerRadius v.1) (models v)<epsilon*(innerRadius v.1 : ℝ)^6 ∧
      ComponentCoherent (models top) (models v)

theorem abs_le_abs_of_component_error (x y : ℝ) (h : |x-y|≤1/128) :
    |x|≤|y|+1/128 := by
  have ht := abs_add_le (x-y) y
  rw [sub_add_cancel] at ht
  linarith only [ht,h]

/-- Both signs of the root pivot are retained. -/
theorem coherent_model_dominance (root m : AffineModel)
    (hroot : RootX1Dominant root) (hcoherent : ComponentCoherent root m) :
    0 < |m.alpha 1| ∧ |m.alpha 0|≤2*|m.alpha 1| ∧
      |m.beta 0|≤2*|m.alpha 1| ∧ |m.beta 1|≤2*|m.alpha 1| := by
  have hpivot : |root.alpha 1|≤|m.alpha 1|+1/128 :=
    abs_le_abs_of_component_error (root.alpha 1) (m.alpha 1)
      (by rw [abs_sub_comm];exact (hcoherent 1).1)
  have hA := abs_le_abs_of_component_error (m.alpha 0) (root.alpha 0) (hcoherent 0).1
  have hB0 := abs_le_abs_of_component_error (m.beta 0) (root.beta 0) (hcoherent 0).2
  have hB1 := abs_le_abs_of_component_error (m.beta 1) (root.beta 1) (hcoherent 1).2
  have hroot0 := (hroot.2 0).1
  have hrootB0 := (hroot.2 0).2
  have hrootB1 := (hroot.2 1).2
  refine ⟨by linarith only [hroot.1,hpivot],?_,?_,?_⟩ <;>
    linarith only [hroot.1,hpivot,hA,hB0,hB1,hroot0,hrootB0,hrootB1]

/-- Actual node error is transferred to the smaller ACTUAL floor scale. -/
theorem model_error_at_floor_scale
    {A : Finset (Point 2)} {B D sigma W : ℕ} {epsilon : ℝ}
    (hD : 1≤D) (hactive : D≤sigma) (hepsilon : 0≤epsilon)
    (hsmall : (B : ℝ)^6*epsilon<(((2*(D : ℝ))^6)⁻¹))
    (a : Point 2) (m : AffineModel)
    (herr : modelError W A a sigma m<epsilon*(sigma : ℝ)^6) :
    B^6*(affineDisagreement A (modelRegion W a sigma) m.alpha m.beta m.gamma m.d).card<
      (sigma/D)^6 := by
  have hs1 : 1≤sigma/D := (Nat.le_div_iff_mul_le (by omega : 0<D)).mpr (by simpa using hactive)
  have hspos : (0 : ℝ)<((sigma/D : ℕ) : ℝ) := by exact_mod_cast (show 0<sigma/D by omega)
  have hDpos : (0 : ℝ)<(D : ℝ) := by exact_mod_cast (show 0<D by omega)
  have hfactorpos : (0 : ℝ)<(2*(D : ℝ))^6 := pow_pos (by linarith only [hDpos]) 6
  have hfactor : ((B : ℝ)^6*epsilon)*((2*(D : ℝ))^6)<1 :=
    (lt_div_iff₀ hfactorpos).mp (by simpa only [one_div] using hsmall)
  have hcapNat : sigma≤2*D*(sigma/D) := by
    simpa only [L1CoarseScaleChoice.coarseScale] using
      L1CoarseScaleChoice.radius_le_double_M_scale hD hactive
  have hcap : (sigma : ℝ)≤2*(D : ℝ)*((sigma/D : ℕ) : ℝ) := by exact_mod_cast hcapNat
  have hp : (sigma : ℝ)^6≤(2*(D : ℝ)*((sigma/D : ℕ) : ℝ))^6 :=
    pow_le_pow_left₀ (Nat.cast_nonneg sigma) hcap 6
  have herr' := herr
  rw [modelError_eq_affineDisagreement] at herr'
  have he : (B : ℝ)^6*
      ((affineDisagreement A (modelRegion W a sigma) m.alpha m.beta m.gamma m.d).card : ℝ)<
        (((sigma/D : ℕ) : ℝ)^6) := by
    calc
      _≤(B : ℝ)^6*(epsilon*(sigma : ℝ)^6) :=
        mul_le_mul_of_nonneg_left herr'.le (by positivity)
      _=((B : ℝ)^6*epsilon)*(sigma : ℝ)^6 := by ring
      _≤((B : ℝ)^6*epsilon)*(2*(D : ℝ)*((sigma/D : ℕ) : ℝ))^6 :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity) hepsilon)
      _=(((B : ℝ)^6*epsilon)*(2*(D : ℝ))^6)*(((sigma/D : ℕ) : ℝ)^6) := by ring
      _<1*(((sigma/D : ℕ) : ℝ)^6) := mul_lt_mul_of_pos_right hfactor (pow_pos hspos 6)
      _=_ := one_mul _
  exact_mod_cast he

theorem common_cell_of_gauge_bound
    (B : Finset (Point 2)) (T : ℕ) (Continue : ℕ→Point 2→CellTag→Prop)
    (top : CellTag)
    (htop : top∈(hierarchyNodes B T).image (nodeLabel B T Continue))
    (kappa : ℕ) (hkappa : 14336≤kappa) (p q : Point 2)
    (hroot : boundaryPairGauge p q≤64*(innerRadius top.1 : ℝ))
    (hres : ((64*(radiusKappa kappa (coherentRegion B T Continue top) p+
      radiusKappa kappa (coherentRegion B T Continue top) q+2) : ℕ) : ℝ)<
        boundaryPairGauge p q) :
    ∃v∈coherentRegion B T Continue top,v.1≤top.1 ∧ CellGeometry kappa p q v := by
  let S := coherentRegion B T Continue top
  let rho := boundaryPairGauge p q
  have hS : S.Nonempty := ⟨top,region_contains_root B T Continue top htop⟩
  have hlarge : 128<rho := resolved_gauge_large kappa S p q hres
  have hcost : (stoppingDistance S p : ℝ)<(kappa : ℝ)/64*rho :=
    resolved_cost_bound kappa (by omega) S p q hres
  obtain ⟨v,hv,he⟩ := stoppingDistance_attains S hS p
  have hvNode := (Finset.mem_filter.mp hv).1
  have hvLabel : nodeLabel B T Continue v=top := (Finset.mem_filter.mp hv).2
  have hjtop : v.1≤top.1 := by
    have h := (nodeLabel_bounds B T Continue v hvNode).1
    rwa [hvLabel] at h
  have hrvcost : innerRadius v.1≤stoppingDistance S p := by
    rw [he]
    unfold nodeCost
    omega
  have hrvcostR : (innerRadius v.1 : ℝ)≤(stoppingDistance S p : ℝ) := by exact_mod_cast hrvcost
  have hrsmall : (innerRadius v.1 : ℝ)<(kappa : ℝ)/64*rho := hrvcostR.trans_lt hcost
  obtain ⟨l,hvl,hltop,hspan,hscale⟩ :=
    exists_first_ancestor_scale (by omega : 16≤kappa) (by linarith only [hlarge] : 0<rho)
      hjtop hrsmall hroot
  obtain ⟨a,ha,hsub⟩ := region_cell_ancestor B T Continue top v hv l hvl hltop
  have hvNet := ((mem_hierarchyNodes B T v.1 v.2).mp hvNode).2
  have hcenter : v.2∈innerCluster B v.1 v.2 := innerCluster_center B v.1 ⟨v.2,hvNet⟩
  have hnear : v.2∈leftWordBall a.val (5*innerRadius l) :=
    innerCluster_outer B l a.val (hsub hcenter)
  have hvc : wordDistance v.2 a.val≤5*innerRadius l := by
    rw [wordDistance_symm v.2 a.val]
    exact (wordDistance_le_iff a.val v.2 _).mpr hnear
  have hpv : wordDistance p v.2≤stoppingDistance S p := by
    rw [he]
    unfold nodeCost
    omega
  have hpNat : wordDistance p a.val≤stoppingDistance S p+5*innerRadius l :=
    (wordDistance_triangle p v.2 a.val).trans (Nat.add_le_add hpv hvc)
  have hpReal : (wordDistance p a.val : ℝ)<(6*(kappa : ℝ)/64)*rho := by
    have hn : (wordDistance p a.val : ℝ)≤
        (stoppingDistance S p : ℝ)+5*(innerRadius l : ℝ) := by exact_mod_cast hpNat
    nlinarith only [hn,hcost,hscale]
  have hpair : (wordDistance q p : ℝ)≤56*rho := by
    rw [wordDistance_symm q p]
    exact wordDistance_le_fiftysix_gauge p q (by linarith only [hlarge])
  have hqReal : (wordDistance q a.val : ℝ)<(6*(kappa : ℝ)/64+56)*rho := by
    have ht : (wordDistance q a.val : ℝ)≤
        (wordDistance q p : ℝ)+(wordDistance p a.val : ℝ) := by
      exact_mod_cast wordDistance_triangle q p a.val
    nlinarith only [ht,hpair,hpReal]
  have hkReal : (3584 : ℝ)≤(kappa : ℝ) := by exact_mod_cast (show 3584≤kappa by omega)
  have hsnonneg : (0 : ℝ)≤(innerRadius l : ℝ) := Nat.cast_nonneg _
  have hcoef : (0 : ℝ)≤6*(kappa : ℝ)/64+56 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hspan hcoef
  have hmargin := mul_nonneg (sub_nonneg.mpr hkReal) hsnonneg
  have hpBound : (wordDistance p a.val : ℝ)≤7*(kappa : ℝ)*(innerRadius l : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hspan (by positivity : (0 : ℝ)≤6*(kappa : ℝ)/64)
    nlinarith only [hpReal,hm,hmargin,hsnonneg,hkReal]
  have hqBound : (wordDistance q a.val : ℝ)≤7*(kappa : ℝ)*(innerRadius l : ℝ) := by
    nlinarith only [hqReal,hmul,hmargin]
  have hpNat' : wordDistance p a.val≤7*kappa*innerRadius l := by exact_mod_cast hpBound
  have hqNat' : wordDistance q a.val≤7*kappa*innerRadius l := by exact_mod_cast hqBound
  have hpBall : p∈leftWordBall a.val (7*kappa*innerRadius l) := by
    apply (wordDistance_le_iff a.val p _).mp
    rw [wordDistance_symm a.val p]
    exact hpNat'
  have hqBall : q∈leftWordBall a.val (7*kappa*innerRadius l) := by
    apply (wordDistance_le_iff a.val q _).mp
    rw [wordDistance_symm a.val q]
    exact hqNat'
  exact ⟨(l,a.val),ha,hltop,hspan,hscale,hpReal,hqReal,hpBall,hqBall⟩

/-- Far resolved pairs use the actual ROOT model box. -/
theorem root_localization_ball_subset (center p : Point 2)
    {Ldom W R s : ℕ} (hW : Ldom+1≤W) (hR : 1≤R)
    (hs : s+1≤R) (hp : p∈leftWordBall center (Ldom*R)) :
    leftWordBall p (s+1)⊆modelRegion W center R := by
  have hWpos : 1≤W := by omega
  have hprod := Nat.mul_le_mul_right R hW
  have hguard : Ldom*R+(s+1)≤W*R := by nlinarith only [hprod,hs]
  have hpositive : 1≤W*R := by nlinarith only [hWpos,hR]
  intro x hx
  have hcp := (wordDistance_le_iff center p _).mpr hp
  have hpx := (wordDistance_le_iff p x _).mpr hx
  have hcx : wordDistance center x≤W*R := by
    have ht := wordDistance_triangle center p x
    omega
  exact (source_integer_box_geometry center hpositive).1
    ((wordDistance_le_iff center x _).mp hcx)

/-- Near and far resolved pairs have an ACTUAL common region-node model domain
on the full fixed root-ball domain. The cell is not supplied as a premise. -/
theorem common_region_domain
    (F : Finset (Point 2)) (T : ℕ) (Continue : ℕ→Point 2→CellTag→Prop)
    (top : CellTag)
    (htop : top∈(hierarchyNodes F T).image (nodeLabel F T Continue))
    (kappa D W Ldom : ℕ) (hkappa : 14336≤kappa) (hD : 4*kappa≤D)
    (hW : 8*kappa≤W) (hWdom : Ldom+1≤W)
    (hactive : ∀v∈coherentRegion F T Continue top,D≤ innerRadius v.1)
    (p q : Point 2)
    (hp : p∈leftWordBall top.2 (Ldom*innerRadius top.1))
    (hq : q∈leftWordBall top.2 (Ldom*innerRadius top.1))
    (hres : ((64*(radiusKappa kappa (coherentRegion F T Continue top) p+
      radiusKappa kappa (coherentRegion F T Continue top) q+2) : ℕ) : ℝ)<
        boundaryPairGauge p q) :
    ∃v∈coherentRegion F T Continue top,v.1≤top.1 ∧ D≤ innerRadius v.1 ∧
      1≤ innerRadius v.1/D ∧ innerRadius v.1/D≤ innerRadius top.1 ∧
      64*(((innerRadius v.1/D : ℕ) : ℝ)+1)≤boundaryPairGauge p q ∧
      leftWordBall p (innerRadius v.1/D+1)⊆modelRegion W v.2 (innerRadius v.1) ∧
      leftWordBall q (innerRadius v.1/D+1)⊆modelRegion W v.2 (innerRadius v.1) := by
  by_cases hnear : boundaryPairGauge p q≤64*(innerRadius top.1 : ℝ)
  · obtain ⟨v,hv,hvtop,hgeom⟩ := common_cell_of_gauge_bound F T Continue top htop
      kappa hkappa p q hnear hres
    have hact := hactive v hv
    have hrho := resolved_gauge_large kappa (coherentRegion F T Continue top) p q hres
    obtain ⟨hs1,hsle,hssucc,hresolution⟩ :=
      localization_scale_bounds hkappa hD hact hrho hgeom.2.1
    have hrTop := innerRadius_monotone hvtop
    have hpBox := localization_ball_subset_modelRegion (by omega : 1≤kappa)
      (Nat.succ_le_iff.mpr (innerRadius_pos v.1)) hW hssucc v.2 p hgeom.2.2.2.2.1
    have hqBox := localization_ball_subset_modelRegion (by omega : 1≤kappa)
      (Nat.succ_le_iff.mpr (innerRadius_pos v.1)) hW hssucc v.2 q hgeom.2.2.2.2.2
    refine ⟨v,hv,hvtop,hact,hs1,hsle.trans hrTop,?_,hpBox,hqBox⟩
    nlinarith only [hresolution]
  · have hroot := region_contains_root F T Continue top htop
    have hact := hactive top hroot
    have hDpos : 0<D := by omega
    have hs1 : 1≤ innerRadius top.1/D :=
      (Nat.le_div_iff_mul_le hDpos).mpr (by simpa using hact)
    have hsle : innerRadius top.1/D≤ innerRadius top.1 := Nat.div_le_self _ _
    have hslt : innerRadius top.1/D< innerRadius top.1 :=
      Nat.div_lt_self (innerRadius_pos top.1) (by omega)
    have hssucc : innerRadius top.1/D+1≤ innerRadius top.1 := by omega
    have hfar : 64*(innerRadius top.1 : ℝ)<boundaryPairGauge p q := lt_of_not_ge hnear
    have hresol : 64*(((innerRadius top.1/D : ℕ) : ℝ)+1)≤boundaryPairGauge p q := by
      have hsR : ((innerRadius top.1/D : ℕ) : ℝ)+1≤(innerRadius top.1 : ℝ) := by
        exact_mod_cast hssucc
      linarith only [hsR,hfar]
    exact ⟨top,hroot,le_rfl,hact,hs1,hsle,hresol,
      root_localization_ball_subset top.2 p hWdom (Nat.succ_le_iff.mpr (innerRadius_pos top.1)) hssucc hp,
      root_localization_ball_subset top.2 q hWdom (Nat.succ_le_iff.mpr (innerRadius_pos top.1)) hssucc hq⟩

def regionalBoundary (A : Finset (Point 2)) (top : CellTag) (Ldom : ℕ) :
    Finset (Point 2) :=
  actualBoundaryStarts A top.2 (Ldom*innerRadius top.1)

theorem mem_regionalBoundary (A : Finset (Point 2)) (top : CellTag)
    (Ldom : ℕ) (p : Point 2) :
    p∈regionalBoundary A top Ldom ↔
      p∈A ∧ p∈leftWordBall top.2 (Ldom*innerRadius top.1) ∧
        ∃step : Letter 2,p*step.value∉A :=
  mem_actualBoundaryStarts_iff A top.2 p (Ldom*innerRadius top.1)

/-- Every Source resolved-pair guard is DERIVED from regional model data. -/
theorem resolved_pair_of_regional_models
    (A F : Finset (Point 2)) (C N T : ℕ) (Continue : ℕ→Point 2→CellTag→Prop)
    (top : CellTag)
    (htop : top∈(hierarchyNodes F T).image (nodeLabel F T Continue))
    (kappa D W Ldom : ℕ) (hkappa : 14336≤kappa) (hD : 4*kappa≤D)
    (hW : 8*kappa≤W) (hWdom : Ldom+1≤W)
    (hactive : ∀v∈coherentRegion F T Continue top,D≤ innerRadius v.1)
    (horizon : innerRadius top.1≤N) (epsilon : ℝ) (hepsilon : 0≤epsilon)
    (hsmall : (C : ℝ)^6*epsilon<(((2*(D : ℝ))^6)⁻¹))
    (models : CellTag→AffineModel)
    (hmodels : RegionalModelData A (coherentRegion F T Continue top) top W epsilon models)
    (hroot : RootX1Dominant (models top))
    (p q : Point 2)
    (hp : p∈leftWordBall top.2 (Ldom*innerRadius top.1))
    (hq : q∈leftWordBall top.2 (Ldom*innerRadius top.1))
    (hres : ((64*(radiusKappa kappa (coherentRegion F T Continue top) p+
      radiusKappa kappa (coherentRegion F T Continue top) q+2) : ℕ) : ℝ)<
        boundaryPairGauge p q) :
    ResolvedPairModel A C N p q := by
  obtain ⟨v,hv,_hvtop,hact,hs1,hsTop,hresol,hpBox,hqBox⟩ :=
    common_region_domain F T Continue top htop kappa D W Ldom
      hkappa hD hW hWdom hactive p q hp hq hres
  have hdata := hmodels v hv
  have hgamma : (models v).gamma=0 := hdata.1.1
  have hcoeff := coherent_model_dominance (models top) (models v) hroot hdata.2.2
  have herr := model_error_at_floor_scale (by omega : 1≤D) hact hepsilon hsmall
    v.2 (models v) hdata.2.1
  refine ⟨modelRegion W v.2 (innerRadius v.1),innerRadius v.1/D,
    (models v).alpha,(models v).beta,(models v).gamma,(models v).d,
    hs1,hsTop.trans horizon,hpBox,hqBox,herr,?_,?_,?_,?_,?_,hresol⟩
  · simpa only [leftXCoefficient,hgamma,zero_mul,zero_div,sub_zero] using hcoeff.1
  · simpa only [leftXCoefficient,hgamma,zero_mul,zero_div,sub_zero] using hcoeff.2.1
  · simpa only [leftXCoefficient,leftYCoefficient,hgamma,zero_mul,zero_div,sub_zero,add_zero]
      using hcoeff.2.2.1
  · simpa only [leftXCoefficient,leftYCoefficient,hgamma,zero_mul,zero_div,sub_zero,add_zero]
      using hcoeff.2.2.2
  · simp only [hgamma,abs_zero,zero_mul,leftXCoefficient,zero_div,sub_zero]
    positivity

theorem regional_resolvedModelAvailability
    (A F : Finset (Point 2)) (C N T : ℕ) (Continue : ℕ→Point 2→CellTag→Prop)
    (top : CellTag)
    (htop : top∈(hierarchyNodes F T).image (nodeLabel F T Continue))
    (kappa D W Ldom : ℕ) (hkappa : 14336≤kappa) (hD : 4*kappa≤D)
    (hW : 8*kappa≤W) (hWdom : Ldom+1≤W)
    (hactive : ∀v∈coherentRegion F T Continue top,D≤ innerRadius v.1)
    (horizon : innerRadius top.1≤N) (epsilon : ℝ) (hepsilon : 0≤epsilon)
    (hsmall : (C : ℝ)^6*epsilon<(((2*(D : ℝ))^6)⁻¹))
    (models : CellTag→AffineModel)
    (hmodels : RegionalModelData A (coherentRegion F T Continue top) top W epsilon models)
    (hroot : RootX1Dominant (models top)) :
    ResolvedModelAvailability A (regionalBoundary A top Ldom) C N
      (radiusKappa kappa (coherentRegion F T Continue top)) := by
  intro p hp q hq hres
  have hp' := (mem_regionalBoundary A top Ldom p).mp hp
  have hq' := (mem_regionalBoundary A top Ldom q).mp hq
  exact resolved_pair_of_regional_models A F C N T Continue top htop
    kappa D W Ldom hkappa hD hW hWdom hactive horizon epsilon hepsilon hsmall
    models hmodels hroot p q hp'.2.1 hq'.2.1 hres

/-- An actual nonempty regional boundary now has a constructed graph. Neither
common-model availability nor ConeFree is a conclusion-shaped premise. -/
theorem exists_regional_graph
    (A F : Finset (Point 2)) (C N T : ℕ) (Continue : ℕ→Point 2→CellTag→Prop)
    (top : CellTag)
    (htop : top∈(hierarchyNodes F T).image (nodeLabel F T Continue))
    (kappa D W Ldom : ℕ) (hkappa : 14336≤kappa) (hD : 4*kappa≤D)
    (hW : 8*kappa≤W) (hWdom : Ldom+1≤W) (hLdom : 32≤Ldom)
    (hactive : ∀v∈coherentRegion F T Continue top,D≤ innerRadius v.1)
    (hreg : SourceRegularThrough A C N) (horizon : innerRadius top.1≤N)
    (epsilon : ℝ) (hepsilon : 0≤epsilon)
    (hsmall : (C : ℝ)^6*epsilon<(((2*(D : ℝ))^6)⁻¹))
    (models : CellTag→AffineModel)
    (hmodels : RegionalModelData A (coherentRegion F T Continue top) top W epsilon models)
    (hroot : RootX1Dominant (models top))
    (hne : (regionalBoundary A top Ldom).Nonempty) :
    let V := regionalBoundary A top Ldom
    let radius := radiusKappa kappa (coherentRegion F T Continue top)
    ∃(S : Finset (Point 2))(f : HeisenbergPoint 1→ℝ→ℝ),
      S⊆V ∧ S.Nonempty ∧
      (∀p∈S,∀q∈S,p≠q →
        ((64*(radius p+radius q+2) : ℕ) : ℝ)<boundaryPairGauge p q) ∧
      ConeFree (3/4 : ℝ) (realify '' (S : Set (Point 2))) ∧
      (∀q∈S,f (sliceBasePoint (realify q)) (q.y (1 : Fin 2) : ℝ)=
        (q.x (1 : Fin 2) : ℝ)) ∧
      FullPolygonSlope (3/4 : ℝ) f ∧
      HasRealPolygonSlope (3/4 : ℝ) (fun h y => f (realify h) (y : ℝ)) ∧
      (∀R : ℕ,1≤R →
        ‖graphVerticalVector (roundedGraph (fun h y => f (realify h) (y : ℝ)))
          ((ballFinset 1 R).product (Finset.Icc (-(R : ℤ)) (R : ℤ))) (R^2)‖≤
            4*graphPerimeterConstant*(R : ℝ)^5) ∧
      ∀b∈V,∃q∈S,radius b≤radius q ∧
        b∈leftWordBall q (3584*(radius q+1)) ∧
        graphHeightGap f (realify b)≤25088*((radius q : ℝ)+1) := by
  have havail := regional_resolvedModelAvailability A F C N T Continue top htop
    kappa D W Ldom hkappa hD hW hWdom hactive horizon epsilon hepsilon hsmall
    models hmodels hroot
  have hboundary : ∀p∈regionalBoundary A top Ldom,p∈A ∧ ∃step : Letter 2,p*step.value∉A := by
    intro p hp
    have h := (mem_regionalBoundary A top Ldom p).mp hp
    exact ⟨h.1,h.2.2⟩
  exact exists_resolved_boundary_graph A (regionalBoundary A top Ldom) C N
    (radiusKappa kappa (coherentRegion F T Continue top)) hreg hne hboundary havail

end
end RicciVerification.L1RegionalGraph
end

#print axioms RicciVerification.L1RegionalGraph.VerticalUnitModel
#print axioms RicciVerification.L1RegionalGraph.ComponentCoherent
#print axioms RicciVerification.L1RegionalGraph.RootX1Dominant
#print axioms RicciVerification.L1RegionalGraph.RegionalModelData
#print axioms RicciVerification.L1RegionalGraph.abs_le_abs_of_component_error
#print axioms RicciVerification.L1RegionalGraph.coherent_model_dominance
#print axioms RicciVerification.L1RegionalGraph.model_error_at_floor_scale
#print axioms RicciVerification.L1RegionalGraph.common_cell_of_gauge_bound
#print axioms RicciVerification.L1RegionalGraph.root_localization_ball_subset
#print axioms RicciVerification.L1RegionalGraph.common_region_domain
#print axioms RicciVerification.L1RegionalGraph.regionalBoundary
#print axioms RicciVerification.L1RegionalGraph.mem_regionalBoundary
#print axioms RicciVerification.L1RegionalGraph.resolved_pair_of_regional_models
#print axioms RicciVerification.L1RegionalGraph.regional_resolvedModelAvailability
#print axioms RicciVerification.L1RegionalGraph.exists_regional_graph
