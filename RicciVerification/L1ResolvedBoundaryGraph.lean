module

public import RicciVerification.L1VariableRadiusSkeleton
public import RicciVerification.L1PolygonConeGraphExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Resolved actual boundary data construct an interpolating polygon graph.

Author: lean_reuse_review Codex AI, exclusively authorized to author this ONE
new mathematical leaf. Earlier polygon/cone-extension, axis symmetry, source
regularity, planar and NY/CK strategy participation is disclosed. The author
is excluded from independent review of these bodies. The initial draft is
source-only; any focused cached-import native development check is recorded
separately. No whole-closure audit or Comparator result is asserted.

Reuse: primary's L1VariableRadiusSkeleton constructs the actual finite
selection, separation and word-ball cover. Source_inventory's separately
credited L1ResolvedBoundaryConeFree derives actual real-polygon slope from
literal crossing, regularity, local error, dominant coefficient, central
tilt and resolution data. The present author's L1PolygonConeGraphExtension
constructs the actual infimum graph and the actual integer graph perimeter.
These accepted suppliers are unchanged. Canonical List/map/length and group
product APIs retain the Apache 2.0 notices of Johannes Hölzl (2017),
Floris van Doorn, Sébastien Gouëzel, Alex J. Best and original contributors
in Mathlib.Algebra.BigOperators.Group.List.Basic and its canonical imports.
Finite-set, absolute-value, real-order/cast and proof-producing arithmetic
APIs retain their pinned Lean/Mathlib author and license notices.

The local common-model scale s is NOT bounded by stopping radii. The actual
direct condition 64*(s+1)<=gauge(p,q) is part of each pair's literal model
data. Skeleton separation only triggers availability of these data.
No cone-free set, graph, slope, perimeter or tracking conclusion is assumed.

For an actual real polygon from a graph point q to b, append the actual
RIGHT height correction taking b to the graph above its same projection.
The full graph slope and the polygon's horizontal displacement bound give
  gap <= lam*(D+gap)+D,
hence gap <=(1+lam)/(1-lam)*D. At lam=3/4 this is 7D. Actual signed lattice
words are explicitly lifted to real polygons with cost EXACTLY word length.
Consequently the constructed 3584*(radius(q)+1) cover gives the actual height
gap bound 25088*(radius(q)+1), including zero assigned radii.

The conclusion concerns a nonempty finite piece of actual inside crossing
starts satisfying the displayed resolved-pair hypotheses. It does not say
that every cut boundary has coherent models, that the cut equals the graph,
or that a corona/Carleson/NY conclusion has been obtained. No CC metric,
arbitrary real lattice rotation or raw-point topology is introduced.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
open scoped BigOperators
namespace RicciVerification.L1ResolvedBoundaryGraph
noncomputable section
open RicciVerification.Lattice L1Perimeter L1PolygonCones L1PolygonConeGraphExtension
open L1ResolvedBoundaryConeFree L1VariableRadiusSkeleton HilbertVertical
attribute [local instance] Classical.propDecidable

/-- Every actual signed lattice letter is a real source-axis step. -/
def realSignedStep {m : ℕ} : Letter m → RealHorizontalStep m
  | .xPos j => ⟨j,true,1⟩
  | .xNeg j => ⟨j,true,-1⟩
  | .yPos j => ⟨j,false,1⟩
  | .yNeg j => ⟨j,false,-1⟩

theorem realSignedStep_value {m : ℕ} (s : Letter m) :
    (realSignedStep s).value=realify s.value := by
  cases s <;> simp [realSignedStep,RealHorizontalStep.value]

theorem realSignedStep_cost {m : ℕ} (s : Letter m) :
    |(realSignedStep s).amount|=1 := by
  cases s <;> norm_num [realSignedStep]

def realSignedWord {m : ℕ} (w : List (Letter m)) : List (RealHorizontalStep m) :=
  w.map realSignedStep

theorem evaluate_realSignedWord {m : ℕ} (w : List (Letter m)) :
    realHorizontalEvaluate (realSignedWord w)=realify (evaluate w) := by
  induction w with
  | nil => simp [realSignedWord,realHorizontalEvaluate]
  | cons s w ih =>
      change heisenbergMul (realSignedStep s).value
        (realHorizontalEvaluate (realSignedWord w))=realify (s.value*evaluate w)
      rw [realSignedStep_value,ih,realify_mul]

theorem cost_realSignedWord {m : ℕ} (w : List (Letter m)) :
    realHorizontalCost (realSignedWord w)=(w.length : ℝ) := by
  induction w with
  | nil => simp [realSignedWord,realHorizontalCost]
  | cons s w ih =>
      change |(realSignedStep s).amount|+realHorizontalCost (realSignedWord w)=
        ((s::w).length : ℝ)
      rw [realSignedStep_cost,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
      ring

theorem exists_polygon_of_mem_leftWordBall {q b : Point 2} {D : ℕ}
    (hb : b∈leftWordBall q D) :
    ∃w : List (RealHorizontalStep 2),
      realHorizontalEvaluate w=relativePoint (realify q) (realify b) ∧
        realHorizontalCost w≤(D : ℝ) := by
  obtain ⟨w,hlen,heval⟩ := (mem_leftWordBall q b).mp hb
  refine ⟨realSignedWord w,?_,?_⟩
  · change realHorizontalEvaluate (realSignedWord w)=
      heisenbergMul (heisenbergInv (realify q)) (realify b)
    rw [evaluate_realSignedWord,heval,realify_mul,realify_inv]
  · rw [cost_realSignedWord]
    exact_mod_cast hlen

/-- Slope along every actual real polygon, before lattice restriction. -/
def FullPolygonSlope (lam : ℝ) (f : HeisenbergPoint 1 → ℝ → ℝ) : Prop :=
  ∀(h k : HeisenbergPoint 1)(y v : ℝ)(w : List (RealHorizontalStep 2)),
    realHorizontalEvaluate w=
      relativePoint (realSlicePoint h y (f h y)) (realSlicePoint k v (f k v)) →
        |f k v-f h y|≤lam*realHorizontalCost w

/-- The actual X1 height difference above b's unchanged slice projection. -/
def graphHeightGap (f : HeisenbergPoint 1 → ℝ → ℝ) (b : HeisenbergPoint 2) : ℝ :=
  |b.x (1 : Fin 2)-f (sliceBasePoint b) (b.y (1 : Fin 2))|

/-- Appending a genuine right-axis correction pays the tracking factor.
No graph-neighborhood conclusion is an input. -/
theorem polygon_tracking {lam D : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    {f : HeisenbergPoint 1 → ℝ → ℝ} (hf : FullPolygonSlope lam f)
    (q b : HeisenbergPoint 2)
    (hq : f (sliceBasePoint q) (q.y (1 : Fin 2))=q.x (1 : Fin 2))
    (w : List (RealHorizontalStep 2))
    (hw : realHorizontalEvaluate w=relativePoint q b)
    (hD : realHorizontalCost w≤D) :
    graphHeightGap f b≤((1+lam)/(1-lam))*D := by
  let t : ℝ := f (sliceBasePoint b) (b.y (1 : Fin 2))
  have hqrec :
      realSlicePoint (sliceBasePoint q) (q.y (1 : Fin 2))
        (f (sliceBasePoint q) (q.y (1 : Fin 2)))=q := by
    rw [hq,L1PolygonConeGraphExtension.slicePoint_reconstruct]
  have heval :
      realHorizontalEvaluate (w++axisWord (t-b.x (1 : Fin 2)))=
        relativePoint
          (realSlicePoint (sliceBasePoint q) (q.y (1 : Fin 2))
            (f (sliceBasePoint q) (q.y (1 : Fin 2))))
          (realSlicePoint (sliceBasePoint b) (b.y (1 : Fin 2)) t) := by
    rw [L1PolygonCones.evaluate_append,hw,axisWord_evaluate,hqrec]
    have hshift := relative_slice_shift q (sliceBasePoint b) (b.y (1 : Fin 2))
      (b.x (1 : Fin 2)) (t-b.x (1 : Fin 2))
    rw [L1PolygonConeGraphExtension.slicePoint_reconstruct,show b.x (1 : Fin 2)+(t-b.x (1 : Fin 2))=t by ring] at hshift
    exact hshift.symm
  have hslope : |t-q.x (1 : Fin 2)|≤
      lam*(realHorizontalCost w+|t-b.x (1 : Fin 2)|) := by
    have h := hf (sliceBasePoint q) (sliceBasePoint b)
      (q.y (1 : Fin 2)) (b.y (1 : Fin 2))
      (w++axisWord (t-b.x (1 : Fin 2))) heval
    rw [L1PolygonCones.cost_append,axisWord_cost,hq] at h
    exact h
  have hx : |b.x (1 : Fin 2)-q.x (1 : Fin 2)|≤realHorizontalCost w := by
    have h := (horizontal_coordinates_le (realHorizontalEvaluate w) (1 : Fin 2)).1.trans
      (realAxisWord_bounds w).1
    rwa [hw,relativePoint_height] at h
  have htri := abs_sub_le (b.x (1 : Fin 2)) (q.x (1 : Fin 2)) t
  rw [abs_sub_comm (q.x (1 : Fin 2)) t] at htri
  rw [abs_sub_comm t (b.x (1 : Fin 2))] at hslope
  have hmul := mul_le_mul_of_nonneg_left hD hlam0
  have hscaled : (1-lam)*|b.x (1 : Fin 2)-t|≤(1+lam)*D := by
    nlinarith only [htri,hx,hslope,hmul,hD]
  change |b.x (1 : Fin 2)-t|≤((1+lam)/(1-lam))*D
  calc
    _ ≤ ((1+lam)*D)/(1-lam) :=
      (le_div_iff₀ (sub_pos.mpr hlam)).mpr (by nlinarith only [hscaled])
    _ = _ := by ring

theorem wordBall_tracking {lam : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    {f : HeisenbergPoint 1 → ℝ → ℝ} (hf : FullPolygonSlope lam f)
    (q b : Point 2) {D : ℕ}
    (hq : f (sliceBasePoint (realify q)) ((q.y (1 : Fin 2) : ℤ) : ℝ)=
      (q.x (1 : Fin 2) : ℝ))
    (hb : b∈leftWordBall q D) :
    graphHeightGap f (realify b)≤((1+lam)/(1-lam))*(D : ℝ) := by
  obtain ⟨w,hw,hD⟩ := exists_polygon_of_mem_leftWordBall hb
  exact polygon_tracking hlam0 hlam hf (realify q) (realify b) hq w hw hD

theorem wordBall_tracking_three_quarters
    {f : HeisenbergPoint 1 → ℝ → ℝ} (hf : FullPolygonSlope (3/4 : ℝ) f)
    (q b : Point 2) {D : ℕ}
    (hq : f (sliceBasePoint (realify q)) (q.y (1 : Fin 2) : ℝ)=
      (q.x (1 : Fin 2) : ℝ))
    (hb : b∈leftWordBall q D) :
    graphHeightGap f (realify b)≤7*(D : ℝ) := by
  have h := wordBall_tracking (by norm_num) (by norm_num) hf q b hq hb
  simpa only [show ((1+(3/4 : ℝ))/(1-3/4))=7 by norm_num] using h

/-- Literal Source30 common-model data, with the DIRECT resolution guard.
There is no comparison of the model scale with assigned stopping radii. -/
def ResolvedPairModel (A : Finset (Point 2)) (C N : ℕ) (p q : Point 2) : Prop :=
  ∃ (T : Finset (Point 2)) (s : ℕ) (alpha beta : Fin 2 → ℝ) (gamma d : ℝ),
    1≤s ∧ s≤N ∧
    leftWordBall p (s+1)⊆T ∧ leftWordBall q (s+1)⊆T ∧
    C^6*(affineDisagreement A T alpha beta gamma d).card<s^6 ∧
    0 < |leftXCoefficient alpha gamma p 1| ∧
    |leftXCoefficient alpha gamma p 0|≤2*|leftXCoefficient alpha gamma p 1| ∧
    |leftYCoefficient beta gamma p 0|≤2*|leftXCoefficient alpha gamma p 1| ∧
    |leftYCoefficient beta gamma p 1|≤2*|leftXCoefficient alpha gamma p 1| ∧
    |gamma| *boundaryPairGauge p q≤|leftXCoefficient alpha gamma p 1|/64 ∧
    64*((s : ℝ)+1)≤boundaryPairGauge p q

/-- Only pairs separated by the actual selection guard require common data. -/
def ResolvedModelAvailability (A V : Finset (Point 2)) (C N : ℕ)
    (radius : Point 2 → ℕ) : Prop :=
  ∀p∈V,∀q∈V,
    ((64*(radius p+radius q+2) : ℕ) : ℝ)<boundaryPairGauge p q →
      ResolvedPairModel A C N p q

theorem selected_coneFree
    {A V S : Finset (Point 2)} {C N : ℕ} {radius : Point 2 → ℕ}
    (hreg : SourceRegularThrough A C N)
    (hboundary : ∀p∈V,p∈A ∧ ∃step : Letter 2,p*step.value∉A)
    (hmodels : ResolvedModelAvailability A V C N radius)
    (hSV : S⊆V)
    (hsep : ∀p∈S,∀q∈S,p≠q →
      ((64*(radius p+radius q+2) : ℕ) : ℝ)<boundaryPairGauge p q) :
    ConeFree (3/4 : ℝ) (realify '' (S : Set (Point 2))) := by
  apply coneFree_of_resolved_boundary_models hreg (S : Set (Point 2))
  · intro p hp
    exact hboundary p (hSV hp)
  · intro p hp q hq hpq
    exact hmodels p (hSV hp) q (hSV hq) (hsep p hp q hq hpq)

/-- An actual selected graph, its perimeter, and its quantitative cover.
All conclusions are derived from literal boundary/model data. -/
theorem exists_resolved_boundary_graph
    (A V : Finset (Point 2)) (C N : ℕ) (radius : Point 2 → ℕ)
    (hreg : SourceRegularThrough A C N) (hne : V.Nonempty)
    (hboundary : ∀p∈V,p∈A ∧ ∃step : Letter 2,p*step.value∉A)
    (hmodels : ResolvedModelAvailability A V C N radius) :
    ∃(S : Finset (Point 2))(f : HeisenbergPoint 1 → ℝ → ℝ),
      S⊆V ∧ S.Nonempty ∧
      (∀p∈S,∀q∈S,p≠q →
        ((64*(radius p+radius q+2) : ℕ) : ℝ)<boundaryPairGauge p q) ∧
      ConeFree (3/4 : ℝ) (realify '' (S : Set (Point 2))) ∧
      (∀q∈S,f (sliceBasePoint (realify q)) (q.y (1 : Fin 2) : ℝ)=
        (q.x (1 : Fin 2) : ℝ)) ∧
      FullPolygonSlope (3/4 : ℝ) f ∧
      HasRealPolygonSlope (3/4 : ℝ) (fun h y => f (realify h) (y : ℝ)) ∧
      (∀(R : ℕ),1≤R →
        ‖graphVerticalVector (roundedGraph (fun h y => f (realify h) (y : ℝ)))
          ((ballFinset 1 R).product (Finset.Icc (-(R : ℤ)) (R : ℤ))) (R^2)‖≤
            4*graphPerimeterConstant*(R : ℝ)^5) ∧
      ∀b∈V,∃q∈S,radius b≤radius q ∧
        b∈leftWordBall q (3584*(radius q+1)) ∧
        graphHeightGap f (realify b)≤25088*((radius q : ℝ)+1) := by
  obtain ⟨S,hSV,hneS,hsep,hcover⟩ := exists_resolved_skeleton V radius
  have hSN : S.Nonempty := hneS.mp hne
  have hfree := selected_coneFree hreg hboundary hmodels hSV hsep
  have hrealne : (realify '' (S : Set (Point 2))).Nonempty := by
    obtain ⟨q,hq⟩ := hSN
    exact ⟨realify q,q,hq,rfl⟩
  obtain ⟨f,hinterp,hfull,hint⟩ :=
    exists_interpolating_polygon_graph (by norm_num : (0 : ℝ)≤3/4)
      (by norm_num : (3/4 : ℝ)<1) (realify '' (S : Set (Point 2))) hrealne hfree
  refine ⟨S,f,hSV,hSN,hsep,hfree,?_,hfull,hint,?_,?_⟩
  · intro q hq
    exact hinterp (realify q) ⟨q,hq,rfl⟩
  · intro R hR
    have h := real_polygon_graph_perimeter_bound
      (by norm_num : (0 : ℝ)≤3/4) (by norm_num : (3/4 : ℝ)<1) hint hR
    calc
      _ ≤ graphPerimeterConstant*(R : ℝ)^5/(1-(3/4 : ℝ)) := h
      _ = _ := by ring
  · intro b hb
    obtain ⟨q,hq,hrad,hball⟩ := hcover b hb
    refine ⟨q,hq,hrad,hball,?_⟩
    have hqgraph : f (sliceBasePoint (realify q)) (q.y (1 : Fin 2) : ℝ)=
        (q.x (1 : Fin 2) : ℝ) :=
      hinterp (realify q) ⟨q,hq,rfl⟩
    have htrack := wordBall_tracking_three_quarters hfull q b hqgraph hball
    calc
      _ ≤ 7*((3584*(radius q+1) : ℕ) : ℝ) := htrack
      _ = _ := by push_cast; ring

end
end RicciVerification.L1ResolvedBoundaryGraph
end

#print axioms RicciVerification.L1ResolvedBoundaryGraph.realSignedStep
#print axioms RicciVerification.L1ResolvedBoundaryGraph.realSignedStep_value
#print axioms RicciVerification.L1ResolvedBoundaryGraph.realSignedStep_cost
#print axioms RicciVerification.L1ResolvedBoundaryGraph.realSignedWord
#print axioms RicciVerification.L1ResolvedBoundaryGraph.evaluate_realSignedWord
#print axioms RicciVerification.L1ResolvedBoundaryGraph.cost_realSignedWord
#print axioms RicciVerification.L1ResolvedBoundaryGraph.exists_polygon_of_mem_leftWordBall
#print axioms RicciVerification.L1ResolvedBoundaryGraph.FullPolygonSlope
#print axioms RicciVerification.L1ResolvedBoundaryGraph.graphHeightGap
#print axioms RicciVerification.L1ResolvedBoundaryGraph.polygon_tracking
#print axioms RicciVerification.L1ResolvedBoundaryGraph.wordBall_tracking
#print axioms RicciVerification.L1ResolvedBoundaryGraph.wordBall_tracking_three_quarters
#print axioms RicciVerification.L1ResolvedBoundaryGraph.ResolvedPairModel
#print axioms RicciVerification.L1ResolvedBoundaryGraph.ResolvedModelAvailability
#print axioms RicciVerification.L1ResolvedBoundaryGraph.selected_coneFree
#print axioms RicciVerification.L1ResolvedBoundaryGraph.exists_resolved_boundary_graph
