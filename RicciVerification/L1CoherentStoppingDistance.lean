module

public import RicciVerification.L1LatticeWordMetric
public import RicciVerification.L1CoherentStoppingHierarchy
public import RicciVerification.L1ResolvedBoundaryGraph
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! Actual finite-region stopping distance in the source word metric.

Author: source_inventory Codex AI, exclusively authorized to author this leaf
and excluded from independent body review. Earlier hierarchy, phase/model,
classification, source-review and NY-planning participation is disclosed.
The initial draft is source-only; any focused check of THIS changed leaf
with cached imports is separately receipted. No ancestor rebuild, successful
source replay, full-closure audit or Comparator claim is made.

REUSE, not a second word-length construction: L1LatticeWordMetric already
proves actual source reachability and exact source_wordLength_le_iff, including
radius zero. The canonical Group.Generators.wordLength and its zero, inverse
and product inequalities retain Hang Lu Su's 2026 Apache 2.0 attribution in
Mathlib/Geometry/Group/WordMetric.lean. No global metric instance is installed.

For a finite set of actual region node tags, the cost at x is
wordDistance(x,node.center)+16^node.level. stoppingDistance is the minimum
of the actual finite cost image. Its sole fallback is zero for the EMPTY
node set. Nonempty regions have an attaining node and positive distance;
the actual finite minimum and word triangle inequality derive one-Lipschitz
continuity, rather than assuming it. On an actual region cell of radius r,
the existing outer 5r word bound gives stoppingDistance<=6r.

The assigned natural radius is floor(stoppingDistance/14336), where
14336=4*3584. The actual skeleton cover at q, together with the DERIVED
distance-field Lipschitz inequality, gives radius(q)+1<=3*(radius(x)+1).
Consequently the same cover has radius at most 10752*(radius(x)+1), and
the actual three-quarter polygon-graph tracking bound becomes
75264*(radius(x)+1). The skeleton is constructed by the existing finite
selection, not supplied as a covering conclusion.

The coherent-region wrapper uses the literal Root-authored node-label
fiber. Continue remains an arbitrary explicit criterion. The graph tracking
corollary retains its actual FullPolygonSlope and interpolation premises;
it does not construct those model/geometric conditions. There is no CC
isometry, smoothness of finest level, charge ownership, angle cost, corona
or NY endpoint assertion. Empty regions/finite interest sets and assigned
radius zero have exactly the stated total definitions and guards.

Canonical finite minimum/image and natural arithmetic retain Mario Carneiro's
2018 Apache 2.0 notice in Mathlib/Data/Finset/Max.lean and the original pinned
Lean/Mathlib contributors. Canonical Lipschitz APIs retain their original
Mathlib notices. Owned actual nets, coherent labels, skeleton, polygon graph
and word-ball suppliers retain their separately recorded authorship.
No canonical implementation is copied or modified; no custom axiom is added.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
open scoped Pointwise BigOperators
namespace RicciVerification.L1CoherentStoppingDistance
noncomputable section
open RicciVerification.Lattice L1Perimeter L1NestedInnerCells
open L1CoherentStoppingHierarchy L1VariableRadiusSkeleton L1ResolvedBoundaryGraph
open L1PolygonConeGraphExtension L1ResolvedBoundaryConeFree
attribute [local instance] Classical.propDecidable

def wordDistance (x y : Point 2) : ℕ :=
  (sourceGenerators (by decide : 0 < (2 : ℕ))).wordLength (x⁻¹*y)

theorem wordDistance_self (x : Point 2) : wordDistance x x=0 := by
  simp [wordDistance]

theorem wordDistance_eq_zero_iff (x y : Point 2) :
    wordDistance x y=0 ↔ x=y := by
  simp [wordDistance,inv_mul_eq_one]

theorem wordDistance_symm (x y : Point 2) : wordDistance x y=wordDistance y x := by
  simpa only [wordDistance,mul_inv_rev,inv_inv] using
    (sourceGenerators (by decide : 0 < (2 : ℕ))).wordLength_inv (y⁻¹*x)

theorem wordDistance_triangle (x y z : Point 2) :
    wordDistance x z≤wordDistance x y+wordDistance y z := by
  simpa only [wordDistance,mul_assoc,mul_inv_cancel_left] using
    (sourceGenerators (by decide : 0 < (2 : ℕ))).wordLength_mul_le (x⁻¹*y) (y⁻¹*z)

theorem wordDistance_le_iff (x y : Point 2) (R : ℕ) :
    wordDistance x y≤R ↔ y∈leftWordBall x R :=
  (source_wordLength_le_iff (by decide : 0 < (2 : ℕ)) (x⁻¹*y)).trans
    (mem_leftWordBall x y).symm

theorem wordDistance_dist (x y : Point 2) :
    @dist (Point 2) (latticeWordMetric (by decide : 0 < (2 : ℕ))).toDist x y =
      (wordDistance x y : ℝ) :=
  latticeWordMetric_dist (by decide : 0 < (2 : ℕ)) x y

def nodeCost (x : Point 2) (v : CellTag) : ℕ :=
  wordDistance x v.2+innerRadius v.1

def stoppingDistance (S : Finset CellTag) (x : Point 2) : ℕ :=
  if h : S.Nonempty then (S.image (nodeCost x)).min' (h.image (nodeCost x)) else 0

theorem stoppingDistance_empty (x : Point 2) :
    stoppingDistance ∅ x=0 := by
  unfold stoppingDistance
  rw [dite_eq_right Finset.not_nonempty_empty]

theorem stoppingDistance_attains (S : Finset CellTag) (hS : S.Nonempty)
    (x : Point 2) :
    ∃v∈S,stoppingDistance S x=nodeCost x v := by
  have hm : stoppingDistance S x∈S.image (nodeCost x) := by
    unfold stoppingDistance
    rw [dite_eq_left hS]
    exact Finset.min'_mem _ _
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hm
  exact ⟨v,hv,he.symm⟩

theorem stoppingDistance_le_cost (S : Finset CellTag) (x : Point 2)
    (v : CellTag) (hv : v∈S) :
    stoppingDistance S x≤nodeCost x v := by
  have hS : S.Nonempty := ⟨v,hv⟩
  unfold stoppingDistance
  rw [dite_eq_left hS]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv)

theorem stoppingDistance_pos (S : Finset CellTag) (hS : S.Nonempty)
    (x : Point 2) :
    0 < stoppingDistance S x := by
  obtain ⟨v,_hv,he⟩ := stoppingDistance_attains S hS x
  rw [he]
  have hr := innerRadius_pos v.1
  unfold nodeCost
  omega

theorem stoppingDistance_le_word_add (S : Finset CellTag) (x y : Point 2) :
    stoppingDistance S x≤wordDistance x y+stoppingDistance S y := by
  by_cases hS : S.Nonempty
  · obtain ⟨v,hv,he⟩ := stoppingDistance_attains S hS y
    calc
      _ ≤ nodeCost x v := stoppingDistance_le_cost S x v hv
      _ = wordDistance x v.2+innerRadius v.1 := rfl
      _ ≤ (wordDistance x y+wordDistance y v.2)+innerRadius v.1 :=
        Nat.add_le_add_right (wordDistance_triangle x y v.2) _
      _ = wordDistance x y+stoppingDistance S y := by
        rw [he]
        exact Nat.add_assoc _ _ _
  · simp only [stoppingDistance,dite_eq_right hS]
    omega

theorem stoppingDistance_abs_le (S : Finset CellTag) (x y : Point 2) :
    |(stoppingDistance S x : ℝ)-(stoppingDistance S y : ℝ)|≤
      (wordDistance x y : ℝ) := by
  have hxy := stoppingDistance_le_word_add S x y
  have hyx := stoppingDistance_le_word_add S y x
  rw [wordDistance_symm y x] at hyx
  have h1 : (stoppingDistance S x : ℝ)≤
      (wordDistance x y : ℝ)+(stoppingDistance S y : ℝ) := by exact_mod_cast hxy
  have h2 : (stoppingDistance S y : ℝ)≤
      (wordDistance x y : ℝ)+(stoppingDistance S x : ℝ) := by exact_mod_cast hyx
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

/-- A formal Lipschitz statement with the genuine metric installed only locally. -/
theorem stoppingDistance_lipschitz (S : Finset CellTag) :
    letI : MetricSpace (Point 2) := latticeWordMetric (by decide : 0 < (2 : ℕ))
    LipschitzWith 1 (fun x : Point 2 => (stoppingDistance S x : ℝ)) := by
  letI : MetricSpace (Point 2) := latticeWordMetric (by decide : 0 < (2 : ℕ))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,wordDistance_dist]
  simpa only [NNReal.coe_one,one_mul] using stoppingDistance_abs_le S x y

def regionDistance (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag) (x : Point 2) : ℕ :=
  stoppingDistance (coherentRegion B T Continue top) x

theorem regionDistance_attains (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (htop : top∈(hierarchyNodes B T).image (nodeLabel B T Continue)) (x : Point 2) :
    ∃v∈coherentRegion B T Continue top,regionDistance B T Continue top x=nodeCost x v :=
  stoppingDistance_attains _ ⟨top,region_contains_root B T Continue top htop⟩ x

theorem regionDistance_pos (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag)
    (htop : top∈(hierarchyNodes B T).image (nodeLabel B T Continue)) (x : Point 2) :
    0 < regionDistance B T Continue top x :=
  stoppingDistance_pos _ ⟨top,region_contains_root B T Continue top htop⟩ x

theorem regionDistance_cell_bound (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top v : CellTag)
    (hv : v∈coherentRegion B T Continue top) (x : Point 2)
    (hx : x∈innerCluster B v.1 v.2) :
    regionDistance B T Continue top x≤6*innerRadius v.1 := by
  have hd : wordDistance v.2 x≤5*innerRadius v.1 :=
    (wordDistance_le_iff v.2 x _).mpr (innerCluster_outer B v.1 v.2 hx)
  have hd' : wordDistance x v.2≤5*innerRadius v.1 := by
    rw [wordDistance_symm x v.2]
    exact hd
  have h := stoppingDistance_le_cost (coherentRegion B T Continue top) x v hv
  unfold regionDistance
  unfold nodeCost at h
  omega

theorem regionDistance_abs_le (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag) (x y : Point 2) :
    |(regionDistance B T Continue top x : ℝ)-(regionDistance B T Continue top y : ℝ)|≤
      (wordDistance x y : ℝ) :=
  stoppingDistance_abs_le _ x y

def resolutionDivisor : ℕ := 14336

theorem resolutionDivisor_eq : resolutionDivisor=4*3584 := by decide

def resolutionRadius (S : Finset CellTag) (x : Point 2) : ℕ :=
  stoppingDistance S x/resolutionDivisor

/-- Exact floor arithmetic; no lower radius or nonempty-set premise is needed. -/
theorem divide_radius_comparison {dx dq D : ℕ}
    (hLip : dq≤D+dx) (hcover : D≤3584*(dq/14336+1)) :
    dq/14336+1≤3*(dx/14336+1) := by
  omega

theorem resolutionRadius_comparison (S : Finset CellTag) (x q : Point 2)
    (hcover : x∈leftWordBall q (3584*(resolutionRadius S q+1))) :
    resolutionRadius S q+1≤3*(resolutionRadius S x+1) := by
  have hd := (wordDistance_le_iff q x _).mpr hcover
  have hLip := stoppingDistance_le_word_add S q x
  exact divide_radius_comparison hLip hd

theorem resolutionRadius_cover (S : Finset CellTag) (x q : Point 2)
    (hcover : x∈leftWordBall q (3584*(resolutionRadius S q+1))) :
    x∈leftWordBall q (10752*(resolutionRadius S x+1)) := by
  have hc := resolutionRadius_comparison S x q hcover
  have hrad : 3584*(resolutionRadius S q+1)≤10752*(resolutionRadius S x+1) := by omega
  apply (mem_leftWordBall q x).mpr
  exact wordBall_mono hrad ((mem_leftWordBall q x).mp hcover)

theorem tracking_radius_bound (S : Finset CellTag) (x q : Point 2)
    (hcover : x∈leftWordBall q (3584*(resolutionRadius S q+1))) :
    7*((3584*(resolutionRadius S q+1) : ℕ) : ℝ)≤
      75264*((resolutionRadius S x : ℝ)+1) := by
  have hc := resolutionRadius_comparison S x q hcover
  have hn : 7*(3584*(resolutionRadius S q+1))≤75264*(resolutionRadius S x+1) := by omega
  exact_mod_cast hn

/-- The original skeleton is actually constructed with this derived radius field. -/
theorem exists_stopping_resolution_skeleton (S : Finset CellTag) (V : Finset (Point 2)) :
    ∃Q : Finset (Point 2),Q⊆V ∧ (V.Nonempty ↔ Q.Nonempty) ∧
      (∀p∈Q,∀q∈Q,p≠q →
        ((64*(resolutionRadius S p+resolutionRadius S q+2) : ℕ) : ℝ)<
          boundaryPairGauge p q) ∧
      ∀x∈V,∃q∈Q,resolutionRadius S x≤resolutionRadius S q ∧
        x∈leftWordBall q (3584*(resolutionRadius S q+1)) ∧
        resolutionRadius S q+1≤3*(resolutionRadius S x+1) ∧
        x∈leftWordBall q (10752*(resolutionRadius S x+1)) := by
  obtain ⟨Q,hQV,hne,hsep,hcover⟩ := exists_resolved_skeleton V (resolutionRadius S)
  refine ⟨Q,hQV,hne,hsep,?_⟩
  intro x hx
  obtain ⟨q,hq,hrad,hball⟩ := hcover x hx
  exact ⟨q,hq,hrad,hball,resolutionRadius_comparison S x q hball,
    resolutionRadius_cover S x q hball⟩

theorem exists_region_resolution_skeleton (B : Finset (Point 2)) (T : ℕ)
    (Continue : ℕ → Point 2 → CellTag → Prop) (top : CellTag) (V : Finset (Point 2)) :
    let S := coherentRegion B T Continue top
    ∃Q : Finset (Point 2),Q⊆V ∧ (V.Nonempty ↔ Q.Nonempty) ∧
      (∀p∈Q,∀q∈Q,p≠q →
        ((64*(resolutionRadius S p+resolutionRadius S q+2) : ℕ) : ℝ)<
          boundaryPairGauge p q) ∧
      ∀x∈V,∃q∈Q,resolutionRadius S x≤resolutionRadius S q ∧
        x∈leftWordBall q (3584*(resolutionRadius S q+1)) ∧
        resolutionRadius S q+1≤3*(resolutionRadius S x+1) ∧
        x∈leftWordBall q (10752*(resolutionRadius S x+1)) :=
  exists_stopping_resolution_skeleton _ V

/-- Projection tracking at the SMALL local radius follows from actual cover,
actual full polygon slope and actual interpolation at the selected point. -/
theorem graphHeightGap_local_radius (S : Finset CellTag)
    {f : HeisenbergPoint 1 → ℝ → ℝ} (hf : FullPolygonSlope (3/4 : ℝ) f)
    (q x : Point 2)
    (hq : f (sliceBasePoint (realify q)) (q.y (1 : Fin 2) : ℝ)=
      (q.x (1 : Fin 2) : ℝ))
    (hcover : x∈leftWordBall q (3584*(resolutionRadius S q+1))) :
    graphHeightGap f (realify x)≤75264*((resolutionRadius S x : ℝ)+1) :=
  (wordBall_tracking_three_quarters hf q x hq hcover).trans
    (tracking_radius_bound S x q hcover)

end
end RicciVerification.L1CoherentStoppingDistance
end

#print axioms RicciVerification.L1CoherentStoppingDistance.wordDistance
#print axioms RicciVerification.L1CoherentStoppingDistance.wordDistance_self
#print axioms RicciVerification.L1CoherentStoppingDistance.wordDistance_eq_zero_iff
#print axioms RicciVerification.L1CoherentStoppingDistance.wordDistance_symm
#print axioms RicciVerification.L1CoherentStoppingDistance.wordDistance_triangle
#print axioms RicciVerification.L1CoherentStoppingDistance.wordDistance_le_iff
#print axioms RicciVerification.L1CoherentStoppingDistance.wordDistance_dist
#print axioms RicciVerification.L1CoherentStoppingDistance.nodeCost
#print axioms RicciVerification.L1CoherentStoppingDistance.stoppingDistance
#print axioms RicciVerification.L1CoherentStoppingDistance.stoppingDistance_empty
#print axioms RicciVerification.L1CoherentStoppingDistance.stoppingDistance_attains
#print axioms RicciVerification.L1CoherentStoppingDistance.stoppingDistance_le_cost
#print axioms RicciVerification.L1CoherentStoppingDistance.stoppingDistance_pos
#print axioms RicciVerification.L1CoherentStoppingDistance.stoppingDistance_le_word_add
#print axioms RicciVerification.L1CoherentStoppingDistance.stoppingDistance_abs_le
#print axioms RicciVerification.L1CoherentStoppingDistance.stoppingDistance_lipschitz
#print axioms RicciVerification.L1CoherentStoppingDistance.regionDistance
#print axioms RicciVerification.L1CoherentStoppingDistance.regionDistance_attains
#print axioms RicciVerification.L1CoherentStoppingDistance.regionDistance_pos
#print axioms RicciVerification.L1CoherentStoppingDistance.regionDistance_cell_bound
#print axioms RicciVerification.L1CoherentStoppingDistance.regionDistance_abs_le
#print axioms RicciVerification.L1CoherentStoppingDistance.resolutionDivisor
#print axioms RicciVerification.L1CoherentStoppingDistance.resolutionDivisor_eq
#print axioms RicciVerification.L1CoherentStoppingDistance.resolutionRadius
#print axioms RicciVerification.L1CoherentStoppingDistance.divide_radius_comparison
#print axioms RicciVerification.L1CoherentStoppingDistance.resolutionRadius_comparison
#print axioms RicciVerification.L1CoherentStoppingDistance.resolutionRadius_cover
#print axioms RicciVerification.L1CoherentStoppingDistance.tracking_radius_bound
#print axioms RicciVerification.L1CoherentStoppingDistance.exists_stopping_resolution_skeleton
#print axioms RicciVerification.L1CoherentStoppingDistance.exists_region_resolution_skeleton
#print axioms RicciVerification.L1CoherentStoppingDistance.graphHeightGap_local_radius
