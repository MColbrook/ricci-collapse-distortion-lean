module

public import RicciVerification.L1CoherentStoppingDistance
public import RicciVerification.L1CoherentRegionAncestors
public import RicciVerification.HeisenbergWideModelFamily
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual common-region model domains from the stopping-distance field.

Author: source_inventory Codex AI, exclusively authorized to author this new
leaf and excluded from independent body review. Earlier stopping distance,
ancestor/inner-cell, affine/phase/model and NY/CK strategy participation is
disclosed. Initial drafting is source-only; any authorized focused check of
THIS changed leaf with cached imports is separately receipted. No ancestor
rebuild, successful-source replay, full audit or Comparator claim is made.

The divisor kappa is PARAMETRIC, kappa>=14336. No accepted stopping-distance
definition is edited. The actual endpoints may lie anywhere in the root's
word ball of radius 32*Rtop, not only in the root cluster. The actual polygon
gauge is at most word distance, so their separation rho is at most 64*Rtop.
Resolution gives rho>128 and an actual minimum-cost region node with cost
strictly below (kappa/64)*rho.

The FIRST actual ancestor scale satisfying rho<=64*sigma remains in the
SAME constructed region. If a level is gained, minimality and the factor16
between actual radii imply sigma<rho/4. Otherwise its original minimum-cost
radius supplies sigma<(kappa/64)*rho. The actual ancestor theorem bounds the
initial center's displacement by 5*sigma. Hence endpoint word distances to
the new actual center are bounded by (6*kappa/64)*rho and
((6*kappa/64)+56)*rho, and both are at most 7*kappa*sigma.

There is NO assertion that either endpoint belongs to this chosen cluster.
Instead, the ACTUAL model domain is proved: with localization divisor
D>=4*kappa, literal regional minimum radius at least D, and fixed W>=8*kappa,
s=floor(sigma/D) is positive and at most Rtop; both endpoint word balls of
radius s+1 lie inside center*integerBox(W*sigma), and
64*(s+1)<=rho is derived. The minimum-radius guard is a literal eligibility
condition to be paid by the later active criterion; no model availability,
cone-free conclusion, angle charge or cell-choice premise is assumed.

All word distances and nonsymmetric source products are actual. No CC
isometry, X1-convexity of root cells, horizon enlargement or completed corona/
NY result is claimed. The core geometry does not require the minimum-radius
guard; it is introduced only by the localization specialization.

Owned source words/polygon costs, Root's actual coherent labels, and the
separately attributed actual model/ancestor suppliers are reused unchanged.
Canonical natural floor/ceiling APIs retain Mario Carneiro and Kevin
Kappelmann's 2018 Apache 2.0 notice in Mathlib/Algebra/Order/Floor/Semiring.
Natural minimum search retains Leonardo de Moura, Johannes Hoelzl and Mario
Carneiro's 2015 Apache 2.0 notice in Mathlib/Data/Nat/Find. Finite sets,
group products, casts and ordered algebra retain their original pinned
Lean/Mathlib notices. No canonical implementation or global instance is added.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option Elab.async false
open scoped Pointwise BigOperators
namespace RicciVerification.L1CommonRegionCellGeometry
noncomputable section
open RicciVerification.Lattice L1Perimeter L1NestedInnerCells
open L1CoherentStoppingHierarchy L1CoherentRegionAncestors L1CoherentStoppingDistance
open L1ResolvedBoundaryConeFree L1ResolvedBoundaryGraph L1VariableRadiusSkeleton
open HeisenbergWideModelFamily L1PolygonCones L1PolygonConeGraphExtension
attribute [local instance] Classical.propDecidable

def radiusKappa (kappa : ℕ) (S : Finset CellTag) (x : Point 2) : ℕ :=
  stoppingDistance S x/kappa

theorem gauge_le_wordDistance (p q : Point 2) :
    boundaryPairGauge p q≤(wordDistance p q : ℝ) := by
  have hb : q∈leftWordBall p (wordDistance p q) :=
    (wordDistance_le_iff p q _).mp le_rfl
  obtain ⟨w,he,hcost⟩ := exists_polygon_of_mem_leftWordBall hb
  have he' : realHorizontalEvaluate w=realify (p⁻¹*q) := by
    change realHorizontalEvaluate w=
      heisenbergMul (heisenbergInv (realify p)) (realify q) at he
    rw [←realify_inv,←realify_mul] at he
    exact he
  change polygonGauge (realify (p⁻¹*q))≤(wordDistance p q : ℝ)
  rw [←he']
  exact (polygonGauge_le_word_cost w).trans hcost

theorem wordDistance_le_fiftysix_gauge (p q : Point 2)
    (hlarge : 1≤boundaryPairGauge p q) :
    (wordDistance p q : ℝ)≤56*boundaryPairGauge p q := by
  let rho := boundaryPairGauge p q
  let n : ℕ := ⌈rho⌉₊
  have hlo : rho≤(n : ℝ) := Nat.le_ceil rho
  have hnonneg : 0≤rho := (by norm_num : (0 : ℝ)≤1).trans hlarge
  have hhi : (n : ℝ)<rho+1 := Nat.ceil_lt_add_one hnonneg
  have hn : 1≤n := by
    by_contra h
    have hz : n=0 := by omega
    rw [hz,Nat.cast_zero] at hlo
    linarith only [hlo,hlarge]
  have hw := (wordDistance_le_iff p q (28*n)).mpr
    (gauge_mem_leftWordBall p q hn hlo)
  have hwR : (wordDistance p q : ℝ)≤28*(n : ℝ) := by exact_mod_cast hw
  change (wordDistance p q : ℝ)≤56*rho
  nlinarith only [hwR,hhi,hlarge]

theorem root_ball_gauge_bound (center p q : Point 2) (R : ℕ)
    (hp : p∈leftWordBall center (32*R)) (hq : q∈leftWordBall center (32*R)) :
    boundaryPairGauge p q≤64*(R : ℝ) := by
  have hcp := (wordDistance_le_iff center p (32*R)).mpr hp
  have hcq := (wordDistance_le_iff center q (32*R)).mpr hq
  have hpc : wordDistance p center≤32*R := by
    rw [wordDistance_symm p center]
    exact hcp
  have hdist : wordDistance p q≤64*R := by
    have h := wordDistance_triangle p center q
    omega
  exact (gauge_le_wordDistance p q).trans (by exact_mod_cast hdist)

theorem resolved_gauge_large (kappa : ℕ) (S : Finset CellTag) (p q : Point 2)
    (hres : ((64*(radiusKappa kappa S p+radiusKappa kappa S q+2) : ℕ) : ℝ)<
      boundaryPairGauge p q) :
    128<boundaryPairGauge p q := by
  have hNat : 128≤64*(radiusKappa kappa S p+radiusKappa kappa S q+2) := by omega
  have hReal : (128 : ℝ)≤((64*(radiusKappa kappa S p+radiusKappa kappa S q+2) : ℕ) : ℝ) := by
    exact_mod_cast hNat
  exact hReal.trans_lt hres

theorem resolved_cost_bound (kappa : ℕ) (hkappa : 1≤kappa)
    (S : Finset CellTag) (p q : Point 2)
    (hres : ((64*(radiusKappa kappa S p+radiusKappa kappa S q+2) : ℕ) : ℝ)<
      boundaryPairGauge p q) :
    (stoppingDistance S p : ℝ)<(kappa : ℝ)/64*boundaryPairGauge p q := by
  have hkpos : 0<kappa := by omega
  have hmod := Nat.mod_lt (stoppingDistance S p) hkpos
  have hid := Nat.mod_add_div (stoppingDistance S p) kappa
  have hNat : stoppingDistance S p<kappa*(radiusKappa kappa S p+1) := by
    unfold radiusKappa
    nlinarith only [hmod,hid]
  have hCost : (stoppingDistance S p : ℝ)<
      (kappa : ℝ)*((radiusKappa kappa S p : ℝ)+1) := by exact_mod_cast hNat
  have hrNat : 64*(radiusKappa kappa S p+1)≤
      64*(radiusKappa kappa S p+radiusKappa kappa S q+2) := by omega
  have hrReal : 64*((radiusKappa kappa S p : ℝ)+1)<
      boundaryPairGauge p q := by
    have h := (show ((64*(radiusKappa kappa S p+1) : ℕ) : ℝ)≤
        ((64*(radiusKappa kappa S p+radiusKappa kappa S q+2) : ℕ) : ℝ) by exact_mod_cast hrNat).trans_lt hres
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using h
  have hsmall : (radiusKappa kappa S p : ℝ)+1<boundaryPairGauge p q/64 := by
    linarith only [hrReal]
  have hkReal : (0 : ℝ)<(kappa : ℝ) := by exact_mod_cast hkpos
  calc
    _<(kappa : ℝ)*((radiusKappa kappa S p : ℝ)+1) := hCost
    _<(kappa : ℝ)*(boundaryPairGauge p q/64) :=
      mul_lt_mul_of_pos_left hsmall hkReal
    _=_ := by ring

theorem innerRadius_monotone {j l : ℕ} (hjl : j≤l) :
    innerRadius j≤ innerRadius l := by
  induction l,hjl using Nat.le_induction with
  | base => exact le_rfl
  | succ l _h ih =>
      rw [innerRadius_succ]
      omega

/-- First eligible scale, with the previous level proving its upper bound. -/
theorem exists_first_ancestor_scale {j J kappa : ℕ} {rho : ℝ}
    (hkappa : 16≤kappa) (hrho : 0<rho) (hjJ : j≤J)
    (hsmall : (innerRadius j : ℝ)<(kappa : ℝ)/64*rho)
    (htop : rho≤64*(innerRadius J : ℝ)) :
    ∃l : ℕ,j≤l ∧ l≤J ∧ rho≤64*(innerRadius l : ℝ) ∧
      (innerRadius l : ℝ)<(kappa : ℝ)/64*rho := by
  let P : ℕ→Prop := fun l => j≤l ∧ l≤J ∧ rho≤64*(innerRadius l : ℝ)
  have hex : ∃l : ℕ,P l := ⟨J,hjJ,le_rfl,htop⟩
  let l := Nat.find hex
  have hs : P l := Nat.find_spec hex
  have hjl : j≤l := hs.1
  have hlJ : l≤J := hs.2.1
  refine ⟨l,hs.1,hs.2.1,hs.2.2,?_⟩
  by_cases he : j=l
  · rw [←he]
    exact hsmall
  · have hjprev : j≤l-1 := by omega
    have hprev : 64*(innerRadius (l-1) : ℝ)<rho := by
      by_contra h
      have hm : P (l-1) := ⟨hjprev,by omega,le_of_not_gt h⟩
      have hmin : l≤l-1 := Nat.find_min' hex hm
      omega
    have hl : l-1+1=l := by omega
    have hstep := innerRadius_succ (l-1)
    rw [hl] at hstep
    have hstepR : (innerRadius l : ℝ)=16*(innerRadius (l-1) : ℝ) := by exact_mod_cast hstep
    have hscale : (innerRadius l : ℝ)<rho/4 := by nlinarith only [hprev,hstepR]
    have hkReal : (16 : ℝ)≤(kappa : ℝ) := by exact_mod_cast hkappa
    have hm := mul_le_mul_of_nonneg_right hkReal hrho.le
    nlinarith only [hscale,hm]

/-- Actual near-center bounds, not membership of either endpoint in the cluster. -/
def CellGeometry (kappa : ℕ) (p q : Point 2) (v : CellTag) : Prop :=
  boundaryPairGauge p q≤64*(innerRadius v.1 : ℝ) ∧
    (innerRadius v.1 : ℝ)<(kappa : ℝ)/64*boundaryPairGauge p q ∧
    (wordDistance p v.2 : ℝ)<(6*(kappa : ℝ)/64)*boundaryPairGauge p q ∧
    (wordDistance q v.2 : ℝ)<(6*(kappa : ℝ)/64+56)*boundaryPairGauge p q ∧
    p∈leftWordBall v.2 (7*kappa*innerRadius v.1) ∧
    q∈leftWordBall v.2 (7*kappa*innerRadius v.1)

theorem exists_common_region_cell
    (B : Finset (Point 2)) (T : ℕ) (Continue : ℕ→Point 2→CellTag→Prop)
    (top : CellTag)
    (htop : top∈(hierarchyNodes B T).image (nodeLabel B T Continue))
    (kappa : ℕ) (hkappa : 14336≤kappa) (p q : Point 2)
    (hp : p∈leftWordBall top.2 (32*innerRadius top.1))
    (hq : q∈leftWordBall top.2 (32*innerRadius top.1))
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
  have hroot : rho≤64*(innerRadius top.1 : ℝ) :=
    root_ball_gauge_bound top.2 p q (innerRadius top.1) hp hq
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

theorem localization_scale_bounds {kappa D sigma : ℕ} {rho : ℝ}
    (hkappa : 14336≤kappa) (hD : 4*kappa≤D) (hactive : D≤sigma)
    (hrho : 128<rho) (hscale : (sigma : ℝ)<(kappa : ℝ)/64*rho) :
    1≤sigma/D ∧ sigma/D≤sigma ∧ sigma/D+1≤sigma ∧
      64*((sigma/D : ℕ) : ℝ)+64≤rho := by
  have hDpos : 0<D := by omega
  have hs1 : 1≤sigma/D := (Nat.le_div_iff_mul_le hDpos).mpr (by simpa using hactive)
  have hsle : sigma/D≤sigma := Nat.div_le_self _ _
  have hslt : sigma/D<sigma := Nat.div_lt_self (by omega) (by omega)
  have hprod : (4*kappa)*(sigma/D)≤sigma :=
    (Nat.mul_le_mul_right (sigma/D) hD).trans
      (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self sigma D)
  have hprodR : 4*(kappa : ℝ)*((sigma/D : ℕ) : ℝ)≤(sigma : ℝ) := by exact_mod_cast hprod
  have hcan : (kappa : ℝ)*(256*((sigma/D : ℕ) : ℝ))<(kappa : ℝ)*rho := by
    nlinarith only [hprodR,hscale]
  have hkpos : (0 : ℝ)<(kappa : ℝ) := by exact_mod_cast (show 0<kappa by omega)
  have hbound : 256*((sigma/D : ℕ) : ℝ)<rho := (mul_lt_mul_iff_right₀ hkpos).mp hcan
  exact ⟨hs1,hsle,by omega,by nlinarith only [hbound,hrho]⟩

theorem localization_ball_subset_modelRegion {kappa sigma s W : ℕ}
    (hkappa : 1≤kappa) (hsigma : 1≤sigma) (hW : 8*kappa≤W)
    (hs : s+1≤sigma) (center p : Point 2)
    (hp : p∈leftWordBall center (7*kappa*sigma)) :
    leftWordBall p (s+1)⊆modelRegion W center sigma := by
  have hWpos : 1≤W := by omega
  have hRadiusPos : 1≤W*sigma :=
    (by simpa using Nat.mul_le_mul hWpos hsigma)
  have hprod := Nat.mul_le_mul_right sigma hW
  have hsmall : sigma≤kappa*sigma := by
    simpa only [one_mul] using Nat.mul_le_mul_right sigma hkappa
  have hguard : 7*kappa*sigma+(s+1)≤W*sigma := by nlinarith only [hprod,hsmall,hs]
  intro x hx
  have hcp := (wordDistance_le_iff center p _).mpr hp
  have hpx := (wordDistance_le_iff p x _).mpr hx
  have hcx : wordDistance center x≤W*sigma := by
    have ht := wordDistance_triangle center p x
    omega
  exact (source_integer_box_geometry center hRadiusPos).1
    ((wordDistance_le_iff center x _).mp hcx)

/-- Literal active-cutoff specialization. The chosen cell and both model-domain
containments are conclusions, and no source regularity horizon is enlarged. -/
theorem exists_common_region_model_domain
    (B : Finset (Point 2)) (T : ℕ) (Continue : ℕ→Point 2→CellTag→Prop)
    (top : CellTag)
    (htop : top∈(hierarchyNodes B T).image (nodeLabel B T Continue))
    (kappa D W : ℕ) (hkappa : 14336≤kappa) (hD : 4*kappa≤D) (hW : 8*kappa≤W)
    (hactive : ∀v∈coherentRegion B T Continue top,D≤ innerRadius v.1)
    (p q : Point 2)
    (hp : p∈leftWordBall top.2 (32*innerRadius top.1))
    (hq : q∈leftWordBall top.2 (32*innerRadius top.1))
    (hres : ((64*(radiusKappa kappa (coherentRegion B T Continue top) p+
      radiusKappa kappa (coherentRegion B T Continue top) q+2) : ℕ) : ℝ)<
        boundaryPairGauge p q) :
    ∃v∈coherentRegion B T Continue top,v.1≤top.1 ∧ CellGeometry kappa p q v ∧
      D≤ innerRadius v.1 ∧ 1≤ innerRadius v.1/D ∧ innerRadius v.1/D≤ innerRadius top.1 ∧
      64*(((innerRadius v.1/D : ℕ) : ℝ)+1)≤boundaryPairGauge p q ∧
      leftWordBall p (innerRadius v.1/D+1)⊆modelRegion W v.2 (innerRadius v.1) ∧
      leftWordBall q (innerRadius v.1/D+1)⊆modelRegion W v.2 (innerRadius v.1) := by
  obtain ⟨v,hv,hvtop,hgeom⟩ := exists_common_region_cell B T Continue top htop
    kappa hkappa p q hp hq hres
  have hact := hactive v hv
  have hrho := resolved_gauge_large kappa (coherentRegion B T Continue top) p q hres
  obtain ⟨hs1,hsle,hssucc,hresolution⟩ :=
    localization_scale_bounds hkappa hD hact hrho hgeom.2.1
  have htopradius := innerRadius_monotone hvtop
  have hpBox := localization_ball_subset_modelRegion (by omega : 1≤kappa)
    (Nat.succ_le_iff.mpr (innerRadius_pos v.1)) hW hssucc v.2 p hgeom.2.2.2.2.1
  have hqBox := localization_ball_subset_modelRegion (by omega : 1≤kappa)
    (Nat.succ_le_iff.mpr (innerRadius_pos v.1)) hW hssucc v.2 q hgeom.2.2.2.2.2
  refine ⟨v,hv,hvtop,hgeom,hact,hs1,hsle.trans htopradius,?_,hpBox,hqBox⟩
  nlinarith only [hresolution]

/-- Original cluster points satisfy the enlarged-root-ball hypotheses. -/
theorem top_cell_subset_root_ball (B : Finset (Point 2)) (top : CellTag) :
    innerCluster B top.1 top.2⊆leftWordBall top.2 (32*innerRadius top.1) := by
  intro p hp
  have h := innerCluster_outer B top.1 top.2 hp
  apply (mem_leftWordBall top.2 p).mpr
  exact wordBall_mono (by omega) ((mem_leftWordBall top.2 p).mp h)

theorem exists_common_cell_from_top_cluster
    (B : Finset (Point 2)) (T : ℕ) (Continue : ℕ→Point 2→CellTag→Prop)
    (top : CellTag)
    (htop : top∈(hierarchyNodes B T).image (nodeLabel B T Continue))
    (kappa : ℕ) (hkappa : 14336≤kappa) (p q : Point 2)
    (hp : p∈innerCluster B top.1 top.2) (hq : q∈innerCluster B top.1 top.2)
    (hres : ((64*(radiusKappa kappa (coherentRegion B T Continue top) p+
      radiusKappa kappa (coherentRegion B T Continue top) q+2) : ℕ) : ℝ)<
        boundaryPairGauge p q) :
    ∃v∈coherentRegion B T Continue top,v.1≤top.1 ∧ CellGeometry kappa p q v :=
  exists_common_region_cell B T Continue top htop kappa hkappa p q
    (top_cell_subset_root_ball B top hp) (top_cell_subset_root_ball B top hq) hres

end
end RicciVerification.L1CommonRegionCellGeometry
end

#print axioms RicciVerification.L1CommonRegionCellGeometry.radiusKappa
#print axioms RicciVerification.L1CommonRegionCellGeometry.gauge_le_wordDistance
#print axioms RicciVerification.L1CommonRegionCellGeometry.wordDistance_le_fiftysix_gauge
#print axioms RicciVerification.L1CommonRegionCellGeometry.root_ball_gauge_bound
#print axioms RicciVerification.L1CommonRegionCellGeometry.resolved_gauge_large
#print axioms RicciVerification.L1CommonRegionCellGeometry.resolved_cost_bound
#print axioms RicciVerification.L1CommonRegionCellGeometry.innerRadius_monotone
#print axioms RicciVerification.L1CommonRegionCellGeometry.exists_first_ancestor_scale
#print axioms RicciVerification.L1CommonRegionCellGeometry.CellGeometry
#print axioms RicciVerification.L1CommonRegionCellGeometry.exists_common_region_cell
#print axioms RicciVerification.L1CommonRegionCellGeometry.localization_scale_bounds
#print axioms RicciVerification.L1CommonRegionCellGeometry.localization_ball_subset_modelRegion
#print axioms RicciVerification.L1CommonRegionCellGeometry.exists_common_region_model_domain
#print axioms RicciVerification.L1CommonRegionCellGeometry.top_cell_subset_root_ball
#print axioms RicciVerification.L1CommonRegionCellGeometry.exists_common_cell_from_top_cluster
