module

public import RicciVerification.L1RegionalGraph
public import RicciVerification.L1AxisRegularity
public import RicciVerification.L1RealPolygonAxisSymmetries
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual selected-pivot regional graph and exact vertical-profile transport.

Author: source_inventory Codex AI, exclusively authorized to author this new
leaf and excluded from independent body review. Prior regional graph,
common-cell/ancestor/inner-cell, affine phase, source regularity translation
and shared NY/CK strategy participation is disclosed. Initial drafting is
source-only; any authorized focused check of THIS changed leaf with cached
imports is separately receipted. No ancestor rebuild, successful replay,
full audit or Comparator acceptance is claimed.

The root's actual four horizontal coefficients have L1 mass one. A finite
maximum selects a coordinate with absolute coefficient at least 1/4. The
actual integral axis map sends that chosen coordinate to X1: for a selected
Y coordinate Qback is applied BEFORE the index swap. Both coefficient signs
are retained. Vertical affine coefficients undergo the corresponding signed
permutation, with the actual additive constant unchanged.

CRITICAL DOMAIN DISTINCTION: common cells are chosen in the ORIGINAL actual
coherent region. Their actual finite model regions, localization balls,
disagreement sets and cut are then transported by the genuine group
equivalence. The image of a model box is NOT asserted to be another canonical
model box; no chosen net, cell or stopping-label equivariance is asserted.
The target graph theorem is applied to the mapped ORIGINAL boundary set,
using a radius pulled back through the actual axis inverse.

All four original regularity clauses, actual signed crossings, word domains,
finite errors and the polygon gauge are transported exactly. Component
coherence gives the target X1 dominant coefficient. This derives actual
resolved-pair availability in the selected frame, rather than assuming that
conclusion or a ConeFree/graph premise.

The actual central element is FIXED, including the nontrivial raw-coordinate
central correction in Qback. Therefore global cutVerticalVector and local
localCutVerticalVector on EVERY mapped finite start region are exactly equal
to their original-frame values for every finite K. There is no vertical
scale loss, CC-distance identity or arbitrary real rotation assertion.

This still retains literal successful vertical regional models, coefficient
coherence, minimum radius, scalar error and horizon guards. It does not prove
those data for every region, angular charge ownership, adjacent coherence,
cut/graph equality, a corona or the NY endpoint.

Reuse retains lean_reuse_review's actual AxisRegularity37 and real polygon
axis-symmetry75 provenance, Root's lattice symmetries/coherent labels and
skeleton, and the separately credited original model/graph suppliers.
Canonical finite image/maximum/cardinality/sum and group equivalence APIs
retain Leonardo de Moura, Jeremy Avigad, Minchao Wu, Mario Carneiro,
Johannes Hoelzl, Callum Sutton, Yury Kudryashov and the pinned Mathlib
contributors' Apache 2.0 notices. No canonical implementation is copied or
modified, no new global metric/measure instance or custom axiom is added.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false
open scoped Pointwise BigOperators symmDiff
namespace RicciVerification.L1SelectedPivotGraph
noncomputable section
open RicciVerification.Lattice L1Perimeter L1NestedInnerCells
open L1CoherentStoppingHierarchy L1CoherentStoppingDistance L1CommonRegionCellGeometry
open L1RegionalGraph HeisenbergWideModelFamily L1ResolvedBoundaryGraph
open L1ResolvedBoundaryConeFree L1VariableRadiusSkeleton L1PolygonConeGraphExtension
open L1AxisRegularity HilbertVertical
attribute [local instance] Classical.propDecidable

def pivotCoefficient (m : AffineModel) (side : Bool) (j : Fin 2) : ℝ :=
  if side then m.beta j else m.alpha j

def DominantPivot (m : AffineModel) (side : Bool) (j : Fin 2) : Prop :=
  (1/4 : ℝ)≤|pivotCoefficient m side j| ∧
    ∀i : Fin 2,|m.alpha i|≤|pivotCoefficient m side j| ∧
      |m.beta i|≤|pivotCoefficient m side j|

theorem exists_dominant_pivot (m : AffineModel) (hm : VerticalUnitModel m) :
    ∃side : Bool,∃j : Fin 2,DominantPivot m side j := by
  let c : Fin 4→ℝ := ![m.alpha 0,m.alpha 1,m.beta 0,m.beta 1]
  obtain ⟨j,_hj,hmax⟩ := (Finset.univ : Finset (Fin 4)).exists_max_image
    (fun j => |c j|) Finset.univ_nonempty
  have h0 := hmax 0 (Finset.mem_univ 0)
  have h1 := hmax 1 (Finset.mem_univ 1)
  have h2 := hmax 2 (Finset.mem_univ 2)
  have h3 := hmax 3 (Finset.mem_univ 3)
  have hmass : |m.alpha 0|+|m.alpha 1|+|m.beta 0|+|m.beta 1|=1 := by
    simpa only [Fin.sum_univ_two,add_assoc] using hm.2
  have hlarge : (1/4 : ℝ)≤|c j| := by
    change |m.alpha 0|≤|c j| at h0
    change |m.alpha 1|≤|c j| at h1
    change |m.beta 0|≤|c j| at h2
    change |m.beta 1|≤|c j| at h3
    linarith only [h0,h1,h2,h3,hmass]
  change |m.alpha 0|≤|c j| at h0
  change |m.alpha 1|≤|c j| at h1
  change |m.beta 0|≤|c j| at h2
  change |m.beta 1|≤|c j| at h3
  have hall : ∀i : Fin 2,|m.alpha i|≤|c j| ∧ |m.beta i|≤|c j| := by
    intro i
    fin_cases i
    · exact ⟨h0,h2⟩
    · exact ⟨h1,h3⟩
  fin_cases j
  · exact ⟨false,0,hlarge,hall⟩
  · exact ⟨false,1,hlarge,hall⟩
  · exact ⟨true,0,hlarge,hall⟩
  · exact ⟨true,1,hlarge,hall⟩

def axisModel (side : Bool) (e : Equiv.Perm (Fin 2)) (m : AffineModel) : AffineModel where
  alpha i := if side then m.beta (e i) else m.alpha (e i)
  beta i := if side then -m.alpha (e i) else m.beta (e i)
  gamma := m.gamma
  d := m.d

theorem axis_x (side : Bool) (e : Equiv.Perm (Fin 2)) (p : Point 2) (i : Fin 2) :
    (axisEquiv side e p).x i=if side then p.y (e i) else p.x (e i) := by
  cases side <;> rfl

theorem axis_y (side : Bool) (e : Equiv.Perm (Fin 2)) (p : Point 2) (i : Fin 2) :
    (axisEquiv side e p).y i=if side then -p.x (e i) else p.y (e i) := by
  cases side <;> rfl

theorem permute_doubled_height (e : Equiv.Perm (Fin 2)) (p : Point 2) :
    doubledSymmetricZ (L1LatticeAxisSymmetries.permute e p)=doubledSymmetricZ p := by
  unfold doubledSymmetricZ L1LatticeAxisSymmetries.permute
  rw [_root_.Equiv.sum_comp e (fun i => p.x i*p.y i)]

theorem axis_doubled_height (side : Bool) (e : Equiv.Perm (Fin 2)) (p : Point 2) :
    doubledSymmetricZ (axisEquiv side e p)=doubledSymmetricZ p := by
  cases side
  · exact permute_doubled_height e p
  · change doubledSymmetricZ (L1LatticeAxisSymmetries.permute e
      (L1LatticeAxisSymmetries.quarterBack p))=doubledSymmetricZ p
    rw [permute_doubled_height,L1LatticeAxisSymmetries.quarterBack_doubled_height]

theorem axis_central (side : Bool) (e : Equiv.Perm (Fin 2)) (t : ℤ) :
    axisEquiv side e (central 2 t)=central 2 t := by
  apply Point.ext
  · funext i
    rw [axis_x]
    cases side <;> rfl
  · funext i
    rw [axis_y]
    cases side <;> simp only [central,Pi.zero_apply,neg_zero,Bool.false_eq_true,ite_true,ite_false]
  · cases side <;>
      simp [axisEquiv,L1LatticeAxisSymmetries.permuteEquiv,
        L1LatticeAxisSymmetries.quarterEquiv,L1LatticeAxisSymmetries.permute,
        L1LatticeAxisSymmetries.quarterBack,central]

theorem axisModel_value (side : Bool) (e : Equiv.Perm (Fin 2))
    (m : AffineModel) (p : Point 2) (hgamma : m.gamma=0) :
    symmetricAffineValue (axisModel side e m).alpha (axisModel side e m).beta
      (axisModel side e m).gamma (axisModel side e m).d (axisEquiv side e p)=
        symmetricAffineValue m.alpha m.beta m.gamma m.d p := by
  simp only [symmetricAffineValue,axisModel,hgamma,zero_mul,add_zero,axis_x,axis_y]
  cases side
  · simp only [Bool.false_eq_true,ite_false]
    rw [_root_.Equiv.sum_comp e (fun i => m.alpha i*(p.x i : ℝ)),
      _root_.Equiv.sum_comp e (fun i => m.beta i*(p.y i : ℝ))]
  · simp only [ite_true,Int.cast_neg,neg_mul_neg]
    rw [_root_.Equiv.sum_comp e (fun i => m.beta i*(p.y i : ℝ)),
      _root_.Equiv.sum_comp e (fun i => m.alpha i*(p.x i : ℝ))]
    ring

theorem axisModel_coherent (side : Bool) (e : Equiv.Perm (Fin 2))
    (root m : AffineModel) (h : ComponentCoherent root m) :
    ComponentCoherent (axisModel side e root) (axisModel side e m) := by
  intro i
  cases side
  · exact h (e i)
  · refine ⟨(h (e i)).2,?_⟩
    change |(-m.alpha (e i))-(-root.alpha (e i))|≤1/128
    have he : (-m.alpha (e i))-(-root.alpha (e i))=-(m.alpha (e i)-root.alpha (e i)) := by ring
    rw [he,abs_neg]
    exact (h (e i)).1

theorem axisModel_root_dominant (root : AffineModel) (side : Bool) (j : Fin 2)
    (hpivot : DominantPivot root side j) :
    RootX1Dominant (axisModel side (Equiv.swap (1 : Fin 2) j) root) := by
  cases side
  · refine ⟨?_,?_⟩
    · simpa only [axisModel,pivotCoefficient,Bool.false_eq_true,ite_false,Equiv.swap_apply_left] using hpivot.1
    · intro i
      simpa only [axisModel,pivotCoefficient,Bool.false_eq_true,ite_false,Equiv.swap_apply_left] using
        hpivot.2 ((Equiv.swap (1 : Fin 2) j) i)
  · refine ⟨?_,?_⟩
    · simpa only [axisModel,pivotCoefficient,ite_true,Equiv.swap_apply_left] using hpivot.1
    · intro i
      have h := hpivot.2 ((Equiv.swap (1 : Fin 2) j) i)
      exact ⟨by simpa only [axisModel,pivotCoefficient,ite_true,Equiv.swap_apply_left] using h.2,
        by simpa only [axisModel,pivotCoefficient,ite_true,Equiv.swap_apply_left,abs_neg] using h.1⟩

theorem axis_horizontalL1 (side : Bool) (e : Equiv.Perm (Fin 2)) (p : Point 2) :
    horizontalL1 (realify (axisEquiv side e p))=horizontalL1 (realify p) := by
  have hx := _root_.Equiv.sum_comp e (fun i => |(p.x i : ℝ)|)
  have hy := _root_.Equiv.sum_comp e (fun i => |(p.y i : ℝ)|)
  change |((axisEquiv side e p).x 0 : ℝ)|+|((axisEquiv side e p).x 1 : ℝ)|+
      |((axisEquiv side e p).y 0 : ℝ)|+|((axisEquiv side e p).y 1 : ℝ)|=_
  simp only [axis_x,axis_y]
  cases side <;> simp only [ite_true,ite_false,Bool.false_eq_true,Int.cast_neg,abs_neg]
  · simpa only [Fin.sum_univ_two,horizontalL1,realify,add_assoc] using congrArg₂ (fun a b : ℝ => a+b) hx hy
  · have h := congrArg₂ (fun a b : ℝ => a+b) hy hx
    simp only [Fin.sum_univ_two] at h
    change |(p.y (e 0) : ℝ)|+|(p.y (e 1) : ℝ)|+|(p.x (e 0) : ℝ)|+|(p.x (e 1) : ℝ)|=_
    dsimp only [horizontalL1,realify]
    linarith only [h]

theorem axis_polygonGauge (side : Bool) (e : Equiv.Perm (Fin 2)) (p : Point 2) :
    polygonGauge (realify (axisEquiv side e p))=polygonGauge (realify p) := by
  unfold polygonGauge
  rw [axis_horizontalL1,symmetricZ_realify,symmetricZ_realify,axis_doubled_height]

theorem axis_pairGauge (side : Bool) (e : Equiv.Perm (Fin 2)) (p q : Point 2) :
    boundaryPairGauge (axisEquiv side e p) (axisEquiv side e q)=boundaryPairGauge p q := by
  unfold boundaryPairGauge
  have hrel : (axisEquiv side e p)⁻¹*axisEquiv side e q=axisEquiv side e (p⁻¹*q) := by
    simp only [map_mul,map_inv]
  rw [hrel,axis_polygonGauge]

theorem axis_ball_mem (side : Bool) (e : Equiv.Perm (Fin 2)) (a p : Point 2) (R : ℕ) :
    axisEquiv side e p∈leftWordBall (axisEquiv side e a) R ↔ p∈leftWordBall a R := by
  rw [leftWordBall_transformCut (axisEquiv side e) (axisEquiv_wordBall_iff side e),
    mem_transformCut]

theorem axis_ball_subset (side : Bool) (e : Equiv.Perm (Fin 2))
    (a : Point 2) (R : ℕ) (U : Finset (Point 2)) (hU : leftWordBall a R⊆U) :
    leftWordBall (axisEquiv side e a) R⊆transformCut (axisEquiv side e) U := by
  intro y hy
  obtain ⟨p,rfl⟩ := (axisEquiv side e).surjective y
  exact (mem_transformCut _ U p).mpr (hU ((axis_ball_mem side e a p R).mp hy))

theorem axis_affineDisagreement (side : Bool) (e : Equiv.Perm (Fin 2))
    (A U : Finset (Point 2)) (m : AffineModel) (hgamma : m.gamma=0) :
    affineDisagreement (axisCut side e A) (transformCut (axisEquiv side e) U)
      (axisModel side e m).alpha (axisModel side e m).beta
      (axisModel side e m).gamma (axisModel side e m).d=
        transformCut (axisEquiv side e) (affineDisagreement A U m.alpha m.beta m.gamma m.d) := by
  ext y
  obtain ⟨p,rfl⟩ := (axisEquiv side e).surjective y
  simp only [mem_affineDisagreement,mem_transformCut,axisCut,axisModel_value side e m p hgamma]

theorem axis_affineDisagreement_card (side : Bool) (e : Equiv.Perm (Fin 2))
    (A U : Finset (Point 2)) (m : AffineModel) (hgamma : m.gamma=0) :
    (affineDisagreement (axisCut side e A) (transformCut (axisEquiv side e) U)
      (axisModel side e m).alpha (axisModel side e m).beta
      (axisModel side e m).gamma (axisModel side e m).d).card=
        (affineDisagreement A U m.alpha m.beta m.gamma m.d).card := by
  rw [axis_affineDisagreement side e A U m hgamma,card_transformCut]

/-- Actual RIGHT action commutes with the actual group equivalence. -/
theorem transformCut_right_translate (F : Point 2≃*Point 2)
    (A : Finset (Point 2)) (g : Point 2) :
    transformCut F (MulOpposite.op g • A)=MulOpposite.op (F g) • transformCut F A := by
  ext y
  obtain ⟨p,rfl⟩ := F.surjective y
  rw [mem_transformCut]
  simp only [Finset.mem_smul_finset,op_smul_eq_mul]
  constructor
  · rintro ⟨x,hx,hxp⟩
    exact ⟨F x,(mem_transformCut F A x).mpr hx,by rw [←map_mul,hxp]⟩
  · rintro ⟨x,hx,hxp⟩
    obtain ⟨z,rfl⟩ := F.surjective x
    have hz := (mem_transformCut F A z).mp hx
    exact ⟨z,hz,F.injective (by rw [map_mul];exact hxp)⟩

theorem rightBoundaryCard_transformCut (F : Point 2≃*Point 2)
    (A : Finset (Point 2)) (g : Point 2) :
    rightBoundaryCard (transformCut F A) (F g)=rightBoundaryCard A g := by
  unfold rightBoundaryCard
  rw [←transformCut_right_translate F A g]
  have he : transformCut F ((MulOpposite.op g • A)∆A)=
      transformCut F (MulOpposite.op g • A)∆transformCut F A := by
    ext y
    obtain ⟨p,rfl⟩ := F.surjective y
    simp only [Finset.mem_symmDiff,mem_transformCut]
  rw [←he,card_transformCut]

theorem rightLocalCutPerimeter_axis (side : Bool) (e : Equiv.Perm (Fin 2))
    (A U : Finset (Point 2)) (t : ℤ) :
    rightLocalCutPerimeter (axisCut side e A) (transformCut (axisEquiv side e) U)
      (central 2 t)=rightLocalCutPerimeter A U (central 2 t) := by
  unfold rightLocalCutPerimeter transformCut
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p _hp
  change |cutIndicator (axisCut side e A) (axisEquiv side e p*central 2 t)-
    cutIndicator (axisCut side e A) (axisEquiv side e p)|=_
  have hprod : axisEquiv side e p*central 2 t=axisEquiv side e (p*central 2 t) := by
    rw [map_mul,axis_central]
  rw [hprod]
  change |cutIndicator (transformCut (axisEquiv side e) A) (axisEquiv side e (p*central 2 t))-
    cutIndicator (transformCut (axisEquiv side e) A) (axisEquiv side e p)|=
      |cutIndicator A (p*central 2 t)-cutIndicator A p|
  rw [cutIndicator_transformCut,cutIndicator_transformCut]

theorem localCutVerticalVector_axis (side : Bool) (e : Equiv.Perm (Fin 2))
    (A U : Finset (Point 2)) (K : ℕ) :
    localCutVerticalVector (axisCut side e A) (transformCut (axisEquiv side e) U) K=
      localCutVerticalVector A U K := by
  ext k
  change rightLocalCutPerimeter (axisCut side e A) (transformCut (axisEquiv side e) U)
    (central 2 ((k.val+1 : ℕ) : ℤ))/((k.val+1 : ℕ) : ℝ)=
      rightLocalCutPerimeter A U (central 2 ((k.val+1 : ℕ) : ℤ))/((k.val+1 : ℕ) : ℝ)
  rw [rightLocalCutPerimeter_axis]

theorem cutVerticalVector_axis (side : Bool) (e : Equiv.Perm (Fin 2))
    (A : Finset (Point 2)) (K : ℕ) :
    cutVerticalVector (axisCut side e A) K=cutVerticalVector A K := by
  ext k
  change ((rightBoundaryCard (axisCut side e A) (central 2 ((k.val+1 : ℕ) : ℤ)) : ℕ) : ℝ)/
    ((k.val+1 : ℕ) : ℝ)=
      ((rightBoundaryCard A (central 2 ((k.val+1 : ℕ) : ℤ)) : ℕ) : ℝ)/((k.val+1 : ℕ) : ℝ)
  have h := rightBoundaryCard_transformCut (axisEquiv side e) A (central 2 ((k.val+1 : ℕ) : ℤ))
  rw [axis_central] at h
  change rightBoundaryCard (axisCut side e A) (central 2 ((k.val+1 : ℕ) : ℤ))=
    rightBoundaryCard A (central 2 ((k.val+1 : ℕ) : ℤ)) at h
  rw [h]

def transportedRadius (side : Bool) (e : Equiv.Perm (Fin 2))
    (kappa : ℕ) (S : Finset CellTag) (p : Point 2) : ℕ :=
  radiusKappa kappa S ((axisEquiv side e).symm p)


/-- Cell choice remains in the original region; only its actual finite domain
and pair data are mapped into the selected frame. -/
theorem selected_resolved_pair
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
    (side : Bool) (j : Fin 2) (hpivot : DominantPivot (models top) side j)
    (p q : Point 2)
    (hp : p∈leftWordBall top.2 (Ldom*innerRadius top.1))
    (hq : q∈leftWordBall top.2 (Ldom*innerRadius top.1))
    (hres : ((64*(radiusKappa kappa (coherentRegion F T Continue top) p+
      radiusKappa kappa (coherentRegion F T Continue top) q+2) : ℕ) : ℝ)<
        boundaryPairGauge p q) :
    ResolvedPairModel (axisCut side (Equiv.swap (1 : Fin 2) j) A) C N
      (axisEquiv side (Equiv.swap (1 : Fin 2) j) p)
      (axisEquiv side (Equiv.swap (1 : Fin 2) j) q) := by
  let e := Equiv.swap (1 : Fin 2) j
  obtain ⟨v,hv,_hvtop,hact,hs1,hsTop,hresol,hpBox,hqBox⟩ :=
    common_region_domain F T Continue top htop kappa D W Ldom
      hkappa hD hW hWdom hactive p q hp hq hres
  let m := models v
  let m' := axisModel side e m
  let U := modelRegion W v.2 (innerRadius v.1)
  have hdata := hmodels v hv
  have hgamma : m.gamma=0 := hdata.1.1
  have hgamma' : m'.gamma=0 := hgamma
  have hcoeff := coherent_model_dominance (axisModel side e (models top)) m'
    (axisModel_root_dominant (models top) side j hpivot)
    (axisModel_coherent side e (models top) m hdata.2.2)
  have herr := model_error_at_floor_scale (by omega : 1≤D) hact hepsilon hsmall
    v.2 m hdata.2.1
  have herr' : C^6*(affineDisagreement (axisCut side e A)
      (transformCut (axisEquiv side e) U) m'.alpha m'.beta m'.gamma m'.d).card<
        (innerRadius v.1/D)^6 := by
    rw [axis_affineDisagreement_card side e A U m hgamma]
    exact herr
  refine ⟨transformCut (axisEquiv side e) U,innerRadius v.1/D,
    m'.alpha,m'.beta,m'.gamma,m'.d,hs1,hsTop.trans horizon,
    axis_ball_subset side e p _ U hpBox,axis_ball_subset side e q _ U hqBox,
    herr',?_,?_,?_,?_,?_,?_⟩
  · simpa only [leftXCoefficient,hgamma',zero_mul,zero_div,sub_zero] using hcoeff.1
  · simpa only [leftXCoefficient,hgamma',zero_mul,zero_div,sub_zero] using hcoeff.2.1
  · simpa only [leftXCoefficient,leftYCoefficient,hgamma',zero_mul,zero_div,sub_zero,add_zero]
      using hcoeff.2.2.1
  · simpa only [leftXCoefficient,leftYCoefficient,hgamma',zero_mul,zero_div,sub_zero,add_zero]
      using hcoeff.2.2.2
  · simp only [hgamma',abs_zero,zero_mul,leftXCoefficient,zero_div,sub_zero]
    positivity
  · rw [axis_pairGauge]
    exact hresol

theorem selected_resolvedModelAvailability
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
    (side : Bool) (j : Fin 2) (hpivot : DominantPivot (models top) side j) :
    ResolvedModelAvailability (axisCut side (Equiv.swap (1 : Fin 2) j) A)
      (transformCut (axisEquiv side (Equiv.swap (1 : Fin 2) j)) (regionalBoundary A top Ldom))
      C N (transportedRadius side (Equiv.swap (1 : Fin 2) j)
        kappa (coherentRegion F T Continue top)) := by
  intro x hx y hy hres
  obtain ⟨p,rfl⟩ := (axisEquiv side (Equiv.swap (1 : Fin 2) j)).surjective x
  obtain ⟨q,rfl⟩ := (axisEquiv side (Equiv.swap (1 : Fin 2) j)).surjective y
  have hp := (mem_regionalBoundary A top Ldom p).mp ((mem_transformCut _ _ p).mp hx)
  have hq := (mem_regionalBoundary A top Ldom q).mp ((mem_transformCut _ _ q).mp hy)
  have hres' : ((64*(radiusKappa kappa (coherentRegion F T Continue top) p+
      radiusKappa kappa (coherentRegion F T Continue top) q+2) : ℕ) : ℝ)<
        boundaryPairGauge p q := by
    simpa only [transportedRadius,MulEquiv.symm_apply_apply,axis_pairGauge] using hres
  exact selected_resolved_pair A F C N T Continue top htop
    kappa D W Ldom hkappa hD hW hWdom hactive horizon epsilon hepsilon hsmall
    models hmodels side j hpivot p q hp.2.1 hq.2.1 hres'

theorem transformed_boundary_crossings (A V : Finset (Point 2))
    (side : Bool) (e : Equiv.Perm (Fin 2))
    (hV : ∀p∈V,p∈A ∧ ∃s : Letter 2,p*s.value∉A) :
    ∀p∈transformCut (axisEquiv side e) V,
      p∈axisCut side e A ∧ ∃s : Letter 2,p*s.value∉axisCut side e A := by
  intro y hy
  obtain ⟨p,rfl⟩ := (axisEquiv side e).surjective y
  obtain ⟨hp,s,hs⟩ := hV p ((mem_transformCut _ V p).mp hy)
  have h := (axisCut_inside_crossing_iff side e A p s).mpr ⟨hp,hs⟩
  exact ⟨h.1,axisLetterEquiv side e s,h.2⟩

/-- A pivot is selected from actual unit-mass root coefficients. The original
region is never replaced by a purported canonically mapped hierarchy. -/
theorem exists_selected_pivot_regional_graph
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
    (hne : (regionalBoundary A top Ldom).Nonempty) :
    ∃side : Bool,∃j : Fin 2,DominantPivot (models top) side j ∧
      let e := Equiv.swap (1 : Fin 2) j
      let A' := axisCut side e A
      let V' := transformCut (axisEquiv side e) (regionalBoundary A top Ldom)
      let radius := transportedRadius side e kappa (coherentRegion F T Continue top)
      SourceRegularThrough A' C N ∧
      (∀K : ℕ,cutVerticalVector A' K=cutVerticalVector A K) ∧
      (∀(U : Finset (Point 2))(K : ℕ),
        localCutVerticalVector A' (transformCut (axisEquiv side e) U) K=
          localCutVerticalVector A U K) ∧
      ∃(S : Finset (Point 2))(f : HeisenbergPoint 1→ℝ→ℝ),
        S⊆V' ∧ S.Nonempty ∧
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
        ∀b∈V',∃q∈S,radius b≤radius q ∧
          b∈leftWordBall q (3584*(radius q+1)) ∧
          graphHeightGap f (realify b)≤25088*((radius q : ℝ)+1) := by
  have hroot := hmodels top (region_contains_root F T Continue top htop)
  obtain ⟨side,j,hpivot⟩ := exists_dominant_pivot (models top) hroot.1
  let e := Equiv.swap (1 : Fin 2) j
  let V := regionalBoundary A top Ldom
  let V' := transformCut (axisEquiv side e) V
  have hreg' := sourceRegularThrough_axisCut side e A C N hreg
  have hne' : V'.Nonempty := by
    obtain ⟨p,hp⟩ := hne
    exact ⟨axisEquiv side e p,(mem_transformCut _ V p).mpr hp⟩
  have hV : ∀p∈V,p∈A ∧ ∃s : Letter 2,p*s.value∉A := by
    intro p hp
    have h := (mem_regionalBoundary A top Ldom p).mp hp
    exact ⟨h.1,h.2.2⟩
  have hcross := transformed_boundary_crossings A V side e hV
  have havail := selected_resolvedModelAvailability A F C N T Continue top htop
    kappa D W Ldom hkappa hD hW hWdom hactive horizon epsilon hepsilon hsmall
    models hmodels side j hpivot
  have hgraph := exists_resolved_boundary_graph (axisCut side e A) V' C N
    (transportedRadius side e kappa (coherentRegion F T Continue top))
      hreg' hne' hcross havail
  exact ⟨side,j,hpivot,hreg',cutVerticalVector_axis side e A,
    localCutVerticalVector_axis side e A,hgraph⟩

end
end RicciVerification.L1SelectedPivotGraph
end

#print axioms RicciVerification.L1SelectedPivotGraph.pivotCoefficient
#print axioms RicciVerification.L1SelectedPivotGraph.DominantPivot
#print axioms RicciVerification.L1SelectedPivotGraph.exists_dominant_pivot
#print axioms RicciVerification.L1SelectedPivotGraph.axisModel
#print axioms RicciVerification.L1SelectedPivotGraph.axis_x
#print axioms RicciVerification.L1SelectedPivotGraph.axis_y
#print axioms RicciVerification.L1SelectedPivotGraph.permute_doubled_height
#print axioms RicciVerification.L1SelectedPivotGraph.axis_doubled_height
#print axioms RicciVerification.L1SelectedPivotGraph.axis_central
#print axioms RicciVerification.L1SelectedPivotGraph.axisModel_value
#print axioms RicciVerification.L1SelectedPivotGraph.axisModel_coherent
#print axioms RicciVerification.L1SelectedPivotGraph.axisModel_root_dominant
#print axioms RicciVerification.L1SelectedPivotGraph.axis_horizontalL1
#print axioms RicciVerification.L1SelectedPivotGraph.axis_polygonGauge
#print axioms RicciVerification.L1SelectedPivotGraph.axis_pairGauge
#print axioms RicciVerification.L1SelectedPivotGraph.axis_ball_mem
#print axioms RicciVerification.L1SelectedPivotGraph.axis_ball_subset
#print axioms RicciVerification.L1SelectedPivotGraph.axis_affineDisagreement
#print axioms RicciVerification.L1SelectedPivotGraph.axis_affineDisagreement_card
#print axioms RicciVerification.L1SelectedPivotGraph.transformCut_right_translate
#print axioms RicciVerification.L1SelectedPivotGraph.rightBoundaryCard_transformCut
#print axioms RicciVerification.L1SelectedPivotGraph.rightLocalCutPerimeter_axis
#print axioms RicciVerification.L1SelectedPivotGraph.localCutVerticalVector_axis
#print axioms RicciVerification.L1SelectedPivotGraph.cutVerticalVector_axis
#print axioms RicciVerification.L1SelectedPivotGraph.transportedRadius
#print axioms RicciVerification.L1SelectedPivotGraph.selected_resolved_pair
#print axioms RicciVerification.L1SelectedPivotGraph.selected_resolvedModelAvailability
#print axioms RicciVerification.L1SelectedPivotGraph.transformed_boundary_crossings
#print axioms RicciVerification.L1SelectedPivotGraph.exists_selected_pivot_regional_graph
