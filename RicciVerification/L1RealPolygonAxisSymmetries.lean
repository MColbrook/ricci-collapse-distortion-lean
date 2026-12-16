module

public import RicciVerification.L1LatticeAxisSymmetries
public import RicciVerification.L1PolygonCones
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual integral-axis symmetries on REAL source polygon words.

Author: lean_reuse_review Codex AI, exclusively authorized to author this ONE
new source-only leaf. The author participated in axis/cone/graph strategy,
symmetric-coordinate and NY/CK research and authored separate cone-hull and
planar suppliers. The author is excluded from independent review of these
bodies. No Lean, native check, SSH, log, kernel or Comparator was run here.

The real point formulas and proof pattern adapt Primary's accepted
L1LatticeAxisSymmetries. The actual real horizontal steps, polygon evaluation
and cost come from the separately credited L1RealGraphPolygons. Actual
Heisenberg algebra and realify retain their recorded source provenance.
Canonical reuse: Mathlib.Logic.Equiv.Defs (Leonardo de Moura, Mario Carneiro;
Microsoft 2015, Apache 2.0), especially apply_eq_iff_eq_symm_apply; and
Mathlib.Algebra.BigOperators.Group.Finset.Defs (Johannes Hölzl 2017,
Apache 2.0), especially Equiv.sum_comp. Canonical List.map_map/List.map_id,
absolute-value facts and proof-producing ring tactics retain their original
pinned contributor and license notices.

Quarter and its inverse are EXACTLY
  Q(x,y,z)=(-y,x,z-sum(x*y)),
  Qback(x,y,z)=(y,-x,z-sum(x*y)).
The central correction is retained over R. The maps commute with the actual
noncommutative multiplication and agree with realification of the accepted
integer maps. The permutation convention is P_e(p).x_j=p.x_(e j), likewise
for y, with z fixed. Accordingly a polygon step at j goes to e.symm j.

A real X(j,t) step maps under Q to Y(j,t); a Y(j,t) step maps to X(j,-t).
The inverse signed rules are proved. List-map evaluation commutes with each
actual point map, and the actual sum of absolute axis amounts is unchanged.
The explicit inverse point/step/word maps are proved, without installing
Group, topology or measure instances on raw HeisenbergPoint.

For side=false select original x_j; side=true select original y_j. Composition
of P_(swap target j) with identity or Qback sends this selected coordinate
to the target X coordinate with POSITIVE sign. Both point and polygon inverses
are explicit. The actual polygon cone witness is transported, including an
H5 consequence for the checked PositiveCone at target coordinate 1.

All general maps and word identities include rank zero. Statements selecting
coordinates take actual j,target:Fin m and assert no nonexistent index at m=0.
Only the PositiveCone specialization fixes m=2. No arbitrary real lattice
rotation, Euclidean isometry, CC metric identification, all-cut graph/corona,
angle prevalence or NY conclusion is assumed or asserted.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false
open Set
open scoped BigOperators
namespace RicciVerification.L1RealPolygonAxisSymmetries
noncomputable section
open Lattice L1Perimeter
attribute [local instance] Classical.propDecidable

theorem map_inverse_of_mul {m n : ℕ} (F : HeisenbergPoint m→HeisenbergPoint n)
    (hidentity : F (heisenbergIdentity m)=heisenbergIdentity n)
    (hmul : ∀p q,F (heisenbergMul p q)=heisenbergMul (F p) (F q))
    (p : HeisenbergPoint m) :
    F (heisenbergInv p)=heisenbergInv (F p) := by
  have hprod : heisenbergMul (F p) (F (heisenbergInv p))=heisenbergIdentity n := by
    rw [←hmul,heisenbergMul_inv,hidentity]
  have h := congrArg (fun z => heisenbergMul (heisenbergInv (F p)) z) hprod
  rw [←heisenbergMul_assoc,heisenbergInv_mul,heisenbergIdentity_mul,
    heisenbergMul_identity] at h
  exact h

theorem evaluate_map_of_mul {m n : ℕ} (F : HeisenbergPoint m→HeisenbergPoint n)
    (hidentity : F (heisenbergIdentity m)=heisenbergIdentity n)
    (hmul : ∀p q,F (heisenbergMul p q)=heisenbergMul (F p) (F q))
    (T : RealHorizontalStep m→RealHorizontalStep n)
    (hstep : ∀s,(T s).value=F s.value) (w : List (RealHorizontalStep m)) :
    realHorizontalEvaluate (w.map T)=F (realHorizontalEvaluate w) := by
  induction w with
  | nil =>
      change heisenbergIdentity n=F (heisenbergIdentity m)
      exact hidentity.symm
  | cons s w ih =>
      change heisenbergMul (T s).value (realHorizontalEvaluate (w.map T))=
        F (heisenbergMul s.value (realHorizontalEvaluate w))
      rw [hstep,ih,hmul]

theorem cost_map_of_abs {m n : ℕ} (T : RealHorizontalStep m→RealHorizontalStep n)
    (hcost : ∀s,|(T s).amount|=|s.amount|) (w : List (RealHorizontalStep m)) :
    realHorizontalCost (w.map T)=realHorizontalCost w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
      change |(T s).amount|+realHorizontalCost (w.map T)=|s.amount|+realHorizontalCost w
      rw [hcost,ih]

def quarter {m : ℕ} (p : HeisenbergPoint m) : HeisenbergPoint m :=
  ⟨-p.y,p.x,p.z-∑j,p.x j*p.y j⟩

def quarterBack {m : ℕ} (p : HeisenbergPoint m) : HeisenbergPoint m :=
  ⟨p.y,-p.x,p.z-∑j,p.x j*p.y j⟩

theorem quarterBack_quarter {m : ℕ} (p : HeisenbergPoint m) :
    quarterBack (quarter p)=p := by
  have hsum : (∑j : Fin m,p.y j*p.x j)=∑j : Fin m,p.x j*p.y j :=
    Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  apply HeisenbergPoint.ext
  · rfl
  · funext j
    simp only [quarterBack,quarter,Pi.neg_apply,neg_neg]
  · simp only [quarterBack,quarter,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
    rw [hsum]
    ring

theorem quarter_quarterBack {m : ℕ} (p : HeisenbergPoint m) :
    quarter (quarterBack p)=p := by
  have hsum : (∑j : Fin m,p.y j*p.x j)=∑j : Fin m,p.x j*p.y j :=
    Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  apply HeisenbergPoint.ext
  · funext j
    simp only [quarterBack,quarter,Pi.neg_apply,neg_neg]
  · rfl
  · simp only [quarterBack,quarter,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
    rw [hsum]
    ring

theorem quarter_identity (m : ℕ) :
    quarter (heisenbergIdentity m)=heisenbergIdentity m := by
  apply HeisenbergPoint.ext
  · funext j
    simp [quarter,heisenbergIdentity]
  · rfl
  · simp [quarter,heisenbergIdentity]

theorem quarterBack_identity (m : ℕ) :
    quarterBack (heisenbergIdentity m)=heisenbergIdentity m := by
  apply HeisenbergPoint.ext
  · rfl
  · funext j
    simp [quarterBack,heisenbergIdentity]
  · simp [quarterBack,heisenbergIdentity]

theorem quarter_mul {m : ℕ} (p q : HeisenbergPoint m) :
    quarter (heisenbergMul p q)=heisenbergMul (quarter p) (quarter q) := by
  have hcross : (∑j : Fin m,p.y j*q.x j)=∑j : Fin m,q.x j*p.y j :=
    Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  apply HeisenbergPoint.ext
  · funext j
    change -(p.y j+q.y j)= -p.y j+ -q.y j
    ring
  · rfl
  · simp only [quarter,heisenbergMul,Pi.neg_apply,add_mul,mul_add,neg_mul,
      Finset.sum_add_distrib,Finset.sum_neg_distrib]
    rw [hcross]
    ring

def quarterEquiv (m : ℕ) : HeisenbergPoint m≃HeisenbergPoint m where
  toFun := quarter
  invFun := quarterBack
  left_inv := quarterBack_quarter
  right_inv := quarter_quarterBack

theorem quarterBack_mul {m : ℕ} (p q : HeisenbergPoint m) :
    quarterBack (heisenbergMul p q)=heisenbergMul (quarterBack p) (quarterBack q) := by
  apply (quarterEquiv m).injective
  change quarter (quarterBack (heisenbergMul p q))=
    quarter (heisenbergMul (quarterBack p) (quarterBack q))
  rw [quarter_quarterBack,quarter_mul,quarter_quarterBack,quarter_quarterBack]

theorem quarter_X {m : ℕ} (j : Fin m) (t : ℝ) :
    quarter (heisenbergX j t)=heisenbergY j t := by
  apply HeisenbergPoint.ext
  · funext i
    simp [quarter,heisenbergX,heisenbergY]
  · rfl
  · simp [quarter,heisenbergX,heisenbergY]

theorem quarter_Y {m : ℕ} (j : Fin m) (t : ℝ) :
    quarter (heisenbergY j t)=heisenbergX j (-t) := by
  apply HeisenbergPoint.ext
  · funext i
    by_cases hi : i=j <;> simp [quarter,heisenbergX,heisenbergY,hi]
  · rfl
  · simp [quarter,heisenbergX,heisenbergY]

theorem quarterBack_X {m : ℕ} (j : Fin m) (t : ℝ) :
    quarterBack (heisenbergX j t)=heisenbergY j (-t) := by
  apply HeisenbergPoint.ext
  · rfl
  · funext i
    by_cases hi : i=j <;> simp [quarterBack,heisenbergX,heisenbergY,hi]
  · simp [quarterBack,heisenbergX,heisenbergY]

theorem quarterBack_Y {m : ℕ} (j : Fin m) (t : ℝ) :
    quarterBack (heisenbergY j t)=heisenbergX j t := by
  apply HeisenbergPoint.ext
  · rfl
  · funext i
    simp [quarterBack,heisenbergX,heisenbergY]
  · simp [quarterBack,heisenbergX,heisenbergY]

def quarterStep {m : ℕ} (s : RealHorizontalStep m) : RealHorizontalStep m :=
  ⟨s.coordinate,!s.xDirection,if s.xDirection then s.amount else -s.amount⟩

def quarterBackStep {m : ℕ} (s : RealHorizontalStep m) : RealHorizontalStep m :=
  ⟨s.coordinate,!s.xDirection,if s.xDirection then -s.amount else s.amount⟩

theorem quarterBackStep_quarterStep {m : ℕ} (s : RealHorizontalStep m) :
    quarterBackStep (quarterStep s)=s := by
  rcases s with ⟨j,b,t⟩
  cases b <;> simp [quarterStep,quarterBackStep]

theorem quarterStep_quarterBackStep {m : ℕ} (s : RealHorizontalStep m) :
    quarterStep (quarterBackStep s)=s := by
  rcases s with ⟨j,b,t⟩
  cases b <;> simp [quarterStep,quarterBackStep]

theorem quarterStep_value {m : ℕ} (s : RealHorizontalStep m) :
    (quarterStep s).value=quarter s.value := by
  cases hs : s.xDirection <;>
    simp [quarterStep,RealHorizontalStep.value,hs,quarter_X,quarter_Y]

theorem quarterBackStep_value {m : ℕ} (s : RealHorizontalStep m) :
    (quarterBackStep s).value=quarterBack s.value := by
  cases hs : s.xDirection <;>
    simp [quarterBackStep,RealHorizontalStep.value,hs,quarterBack_X,quarterBack_Y]

theorem quarterStep_cost {m : ℕ} (s : RealHorizontalStep m) :
    |(quarterStep s).amount|=|s.amount| := by
  cases hs : s.xDirection <;> simp [quarterStep,hs]

theorem quarterBackStep_cost {m : ℕ} (s : RealHorizontalStep m) :
    |(quarterBackStep s).amount|=|s.amount| := by
  cases hs : s.xDirection <;> simp [quarterBackStep,hs]

def quarterWord {m : ℕ} (w : List (RealHorizontalStep m)) : List (RealHorizontalStep m) :=
  w.map quarterStep

def quarterBackWord {m : ℕ} (w : List (RealHorizontalStep m)) : List (RealHorizontalStep m) :=
  w.map quarterBackStep

theorem evaluate_quarterWord {m : ℕ} (w : List (RealHorizontalStep m)) :
    realHorizontalEvaluate (quarterWord w)=quarter (realHorizontalEvaluate w) :=
  evaluate_map_of_mul quarter (quarter_identity m) quarter_mul quarterStep quarterStep_value w

theorem evaluate_quarterBackWord {m : ℕ} (w : List (RealHorizontalStep m)) :
    realHorizontalEvaluate (quarterBackWord w)=quarterBack (realHorizontalEvaluate w) :=
  evaluate_map_of_mul quarterBack (quarterBack_identity m) quarterBack_mul
    quarterBackStep quarterBackStep_value w

theorem cost_quarterWord {m : ℕ} (w : List (RealHorizontalStep m)) :
    realHorizontalCost (quarterWord w)=realHorizontalCost w :=
  cost_map_of_abs quarterStep quarterStep_cost w

theorem cost_quarterBackWord {m : ℕ} (w : List (RealHorizontalStep m)) :
    realHorizontalCost (quarterBackWord w)=realHorizontalCost w :=
  cost_map_of_abs quarterBackStep quarterBackStep_cost w

theorem quarterBackWord_quarterWord {m : ℕ} (w : List (RealHorizontalStep m)) :
    quarterBackWord (quarterWord w)=w := by
  simp only [quarterWord,quarterBackWord,List.map_map,Function.comp_def,
    quarterBackStep_quarterStep,List.map_id,List.map_id_fun']
  rfl

theorem quarterWord_quarterBackWord {m : ℕ} (w : List (RealHorizontalStep m)) :
    quarterWord (quarterBackWord w)=w := by
  simp only [quarterWord,quarterBackWord,List.map_map,Function.comp_def,
    quarterStep_quarterBackStep,List.map_id,List.map_id_fun']
  rfl

theorem quarter_realify {m : ℕ} (p : Point m) :
    quarter (realify p)=realify (L1LatticeAxisSymmetries.quarter p) := by
  apply HeisenbergPoint.ext
  · funext j
    simp [quarter,L1LatticeAxisSymmetries.quarter,realify]
  · rfl
  · simp [quarter,L1LatticeAxisSymmetries.quarter,realify]

theorem quarterBack_realify {m : ℕ} (p : Point m) :
    quarterBack (realify p)=realify (L1LatticeAxisSymmetries.quarterBack p) := by
  apply HeisenbergPoint.ext
  · rfl
  · funext j
    simp [quarterBack,L1LatticeAxisSymmetries.quarterBack,realify]
  · simp [quarterBack,L1LatticeAxisSymmetries.quarterBack,realify]

def permute {m : ℕ} (e : Equiv.Perm (Fin m)) (p : HeisenbergPoint m) : HeisenbergPoint m :=
  ⟨fun j => p.x (e j),fun j => p.y (e j),p.z⟩

theorem permute_inverse {m : ℕ} (e : Equiv.Perm (Fin m)) (p : HeisenbergPoint m) :
    permute e.symm (permute e p)=p := by
  apply HeisenbergPoint.ext
  · funext j
    simp only [permute,e.apply_symm_apply]
  · funext j
    simp only [permute,e.apply_symm_apply]
  · rfl

theorem permute_inverse' {m : ℕ} (e : Equiv.Perm (Fin m)) (p : HeisenbergPoint m) :
    permute e (permute e.symm p)=p := by
  simpa only [Equiv.symm_symm] using permute_inverse e.symm p

theorem permute_identity {m : ℕ} (e : Equiv.Perm (Fin m)) :
    permute e (heisenbergIdentity m)=heisenbergIdentity m := by
  apply HeisenbergPoint.ext <;> rfl

theorem permute_mul {m : ℕ} (e : Equiv.Perm (Fin m)) (p q : HeisenbergPoint m) :
    permute e (heisenbergMul p q)=heisenbergMul (permute e p) (permute e q) := by
  apply HeisenbergPoint.ext
  · rfl
  · rfl
  · change p.z+q.z+(∑j,p.x j*q.y j)=p.z+q.z+(∑j,p.x (e j)*q.y (e j))
    rw [_root_.Equiv.sum_comp e (fun j => p.x j*q.y j)]

def permuteEquiv {m : ℕ} (e : Equiv.Perm (Fin m)) :
    HeisenbergPoint m≃HeisenbergPoint m where
  toFun := permute e
  invFun := permute e.symm
  left_inv := permute_inverse e
  right_inv := permute_inverse' e

theorem permute_X {m : ℕ} (e : Equiv.Perm (Fin m)) (j : Fin m) (t : ℝ) :
    permute e (heisenbergX j t)=heisenbergX (e.symm j) t := by
  apply HeisenbergPoint.ext
  · funext i
    simp [permute,heisenbergX,e.apply_eq_iff_eq_symm_apply]
  · rfl
  · rfl

theorem permute_Y {m : ℕ} (e : Equiv.Perm (Fin m)) (j : Fin m) (t : ℝ) :
    permute e (heisenbergY j t)=heisenbergY (e.symm j) t := by
  apply HeisenbergPoint.ext
  · rfl
  · funext i
    simp [permute,heisenbergY,e.apply_eq_iff_eq_symm_apply]
  · rfl

def permuteStep {m : ℕ} (e : Equiv.Perm (Fin m)) (s : RealHorizontalStep m) :
    RealHorizontalStep m :=
  ⟨e.symm s.coordinate,s.xDirection,s.amount⟩

theorem permuteStep_inverse {m : ℕ} (e : Equiv.Perm (Fin m)) (s : RealHorizontalStep m) :
    permuteStep e.symm (permuteStep e s)=s := by
  rcases s with ⟨j,b,t⟩
  simp [permuteStep]

theorem permuteStep_value {m : ℕ} (e : Equiv.Perm (Fin m)) (s : RealHorizontalStep m) :
    (permuteStep e s).value=permute e s.value := by
  cases hs : s.xDirection <;>
    simp [permuteStep,RealHorizontalStep.value,hs,permute_X,permute_Y]

theorem permuteStep_cost {m : ℕ} (e : Equiv.Perm (Fin m)) (s : RealHorizontalStep m) :
    |(permuteStep e s).amount|=|s.amount| := rfl

def permuteWord {m : ℕ} (e : Equiv.Perm (Fin m)) (w : List (RealHorizontalStep m)) :
    List (RealHorizontalStep m) :=
  w.map (permuteStep e)

theorem evaluate_permuteWord {m : ℕ} (e : Equiv.Perm (Fin m))
    (w : List (RealHorizontalStep m)) :
    realHorizontalEvaluate (permuteWord e w)=permute e (realHorizontalEvaluate w) :=
  evaluate_map_of_mul (permute e) (permute_identity e) (permute_mul e)
    (permuteStep e) (permuteStep_value e) w

theorem cost_permuteWord {m : ℕ} (e : Equiv.Perm (Fin m))
    (w : List (RealHorizontalStep m)) :
    realHorizontalCost (permuteWord e w)=realHorizontalCost w :=
  cost_map_of_abs (permuteStep e) (permuteStep_cost e) w

theorem permuteWord_inverse {m : ℕ} (e : Equiv.Perm (Fin m))
    (w : List (RealHorizontalStep m)) : permuteWord e.symm (permuteWord e w)=w := by
  simp only [permuteWord,List.map_map,Function.comp_def,permuteStep_inverse,List.map_id,List.map_id_fun']
  rfl

theorem permuteWord_inverse' {m : ℕ} (e : Equiv.Perm (Fin m))
    (w : List (RealHorizontalStep m)) : permuteWord e (permuteWord e.symm w)=w := by
  simpa only [Equiv.symm_symm] using permuteWord_inverse e.symm w

theorem permute_realify {m : ℕ} (e : Equiv.Perm (Fin m)) (p : Point m) :
    permute e (realify p)=realify (L1LatticeAxisSymmetries.permute e p) := rfl

def axisMap {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m)) (p : HeisenbergPoint m) :
    HeisenbergPoint m :=
  if side then permute e (quarterBack p) else permute e p

def axisMapBack {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m)) (p : HeisenbergPoint m) :
    HeisenbergPoint m :=
  if side then quarter (permute e.symm p) else permute e.symm p

theorem axisMapBack_axisMap {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (p : HeisenbergPoint m) : axisMapBack side e (axisMap side e p)=p := by
  cases side <;>
    simp [axisMap,axisMapBack,permute_inverse,quarter_quarterBack]

theorem axisMap_axisMapBack {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (p : HeisenbergPoint m) : axisMap side e (axisMapBack side e p)=p := by
  cases side <;>
    simp [axisMap,axisMapBack,permute_inverse',quarterBack_quarter]

theorem axisMap_identity {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m)) :
    axisMap side e (heisenbergIdentity m)=heisenbergIdentity m := by
  cases side <;> simp [axisMap,quarterBack_identity,permute_identity]

theorem axisMap_mul {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (p q : HeisenbergPoint m) :
    axisMap side e (heisenbergMul p q)=
      heisenbergMul (axisMap side e p) (axisMap side e q) := by
  cases side <;> simp [axisMap,quarterBack_mul,permute_mul]

theorem axisMap_inv {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (p : HeisenbergPoint m) :
    axisMap side e (heisenbergInv p)=heisenbergInv (axisMap side e p) :=
  map_inverse_of_mul (axisMap side e) (axisMap_identity side e) (axisMap_mul side e) p

theorem axisMap_relative {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (p q : HeisenbergPoint m) :
    axisMap side e (heisenbergMul (heisenbergInv p) q)=
      heisenbergMul (heisenbergInv (axisMap side e p)) (axisMap side e q) := by
  rw [axisMap_mul,axisMap_inv]

theorem axisMap_realify {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m)) (p : Point m) :
    axisMap side e (realify p)=
      realify (if side then
        L1LatticeAxisSymmetries.permute e (L1LatticeAxisSymmetries.quarterBack p)
      else L1LatticeAxisSymmetries.permute e p) := by
  cases side <;> simp [axisMap,quarterBack_realify,permute_realify]

def axisWord {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (w : List (RealHorizontalStep m)) : List (RealHorizontalStep m) :=
  permuteWord e (if side then quarterBackWord w else w)

def axisBackWord {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (w : List (RealHorizontalStep m)) : List (RealHorizontalStep m) :=
  if side then quarterWord (permuteWord e.symm w) else permuteWord e.symm w

theorem evaluate_axisWord {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (w : List (RealHorizontalStep m)) :
    realHorizontalEvaluate (axisWord side e w)=axisMap side e (realHorizontalEvaluate w) := by
  cases side <;> simp [axisWord,axisMap,evaluate_permuteWord,evaluate_quarterBackWord]

theorem evaluate_axisBackWord {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (w : List (RealHorizontalStep m)) :
    realHorizontalEvaluate (axisBackWord side e w)=axisMapBack side e (realHorizontalEvaluate w) := by
  cases side <;> simp [axisBackWord,axisMapBack,evaluate_permuteWord,evaluate_quarterWord]

theorem cost_axisWord {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (w : List (RealHorizontalStep m)) :
    realHorizontalCost (axisWord side e w)=realHorizontalCost w := by
  cases side <;> simp [axisWord,cost_permuteWord,cost_quarterBackWord]

theorem cost_axisBackWord {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (w : List (RealHorizontalStep m)) :
    realHorizontalCost (axisBackWord side e w)=realHorizontalCost w := by
  cases side <;> simp [axisBackWord,cost_permuteWord,cost_quarterWord]

theorem axisBackWord_axisWord {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (w : List (RealHorizontalStep m)) : axisBackWord side e (axisWord side e w)=w := by
  cases side <;>
    simp [axisWord,axisBackWord,permuteWord_inverse,quarterWord_quarterBackWord]

theorem axisWord_axisBackWord {m : ℕ} (side : Bool) (e : Equiv.Perm (Fin m))
    (w : List (RealHorizontalStep m)) : axisWord side e (axisBackWord side e w)=w := by
  cases side <;>
    simp [axisWord,axisBackWord,permuteWord_inverse',quarterBackWord_quarterWord]

def axisCoordinate {m : ℕ} (side : Bool) (j : Fin m) (p : HeisenbergPoint m) : ℝ :=
  if side then p.y j else p.x j

theorem axisMap_selected_height {m : ℕ} (side : Bool) (j target : Fin m)
    (p : HeisenbergPoint m) :
    (axisMap side (Equiv.swap target j) p).x target=axisCoordinate side j p := by
  cases side <;> simp [axisMap,axisCoordinate,permute,quarterBack]

def AxisPositiveCone {m : ℕ} (lam : ℝ) (side : Bool) (j : Fin m)
    (g : HeisenbergPoint m) : Prop :=
  ∃w : List (RealHorizontalStep m),realHorizontalEvaluate w=g ∧
    lam*realHorizontalCost w<axisCoordinate side j g

theorem axisMap_cone_iff {m : ℕ} (lam : ℝ) (side : Bool) (j target : Fin m)
    (g : HeisenbergPoint m) :
    AxisPositiveCone lam false target (axisMap side (Equiv.swap target j) g) ↔
      AxisPositiveCone lam side j g := by
  constructor
  · rintro ⟨w,hw,hcost⟩
    refine ⟨axisBackWord side (Equiv.swap target j) w,?_,?_⟩
    · rw [evaluate_axisBackWord,hw,axisMapBack_axisMap]
    · rw [cost_axisBackWord]
      have hc : lam*realHorizontalCost w<
          (axisMap side (Equiv.swap target j) g).x target := hcost
      rw [axisMap_selected_height] at hc
      exact hc
  · rintro ⟨w,hw,hcost⟩
    refine ⟨axisWord side (Equiv.swap target j) w,?_,?_⟩
    · rw [evaluate_axisWord,hw]
    · rw [cost_axisWord]
      change lam*realHorizontalCost w<
        (axisMap side (Equiv.swap target j) g).x target
      rw [axisMap_selected_height]
      exact hcost

theorem selected_positiveCone_iff (lam : ℝ) (side : Bool) (j : Fin 2)
    (g : HeisenbergPoint 2) :
    L1PolygonCones.PositiveCone lam (axisMap side (Equiv.swap (1 : Fin 2) j) g) ↔
      AxisPositiveCone lam side j g := by
  change AxisPositiveCone lam false (1 : Fin 2)
    (axisMap side (Equiv.swap (1 : Fin 2) j) g) ↔ AxisPositiveCone lam side j g
  exact axisMap_cone_iff lam side j 1 g

/-- Actual ordered-pair cone-free data transfers to the checked H5 height cone. -/
theorem selected_image_cone_free (lam : ℝ) (side : Bool) (j : Fin 2)
    (S : Set (HeisenbergPoint 2))
    (hfree : ∀p∈S,∀q∈S,
      ¬AxisPositiveCone lam side j (heisenbergMul (heisenbergInv p) q)) :
    ∀p∈(axisMap side (Equiv.swap (1 : Fin 2) j)) '' S,
      ∀q∈(axisMap side (Equiv.swap (1 : Fin 2) j)) '' S,
        ¬L1PolygonCones.PositiveCone lam (heisenbergMul (heisenbergInv p) q) := by
  rintro p ⟨s,hs,rfl⟩ q ⟨t,ht,rfl⟩ hc
  rw [←axisMap_relative] at hc
  exact hfree s hs t ht ((selected_positiveCone_iff lam side j _).mp hc)

end
end RicciVerification.L1RealPolygonAxisSymmetries
end

#print axioms RicciVerification.L1RealPolygonAxisSymmetries.map_inverse_of_mul
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.evaluate_map_of_mul
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.cost_map_of_abs
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarter
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterBack
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterBack_quarter
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarter_quarterBack
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarter_identity
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterBack_identity
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarter_mul
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterEquiv
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterBack_mul
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarter_X
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarter_Y
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterBack_X
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterBack_Y
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterStep
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterBackStep
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterBackStep_quarterStep
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterStep_quarterBackStep
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterStep_value
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterBackStep_value
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterStep_cost
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterBackStep_cost
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterBackWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.evaluate_quarterWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.evaluate_quarterBackWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.cost_quarterWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.cost_quarterBackWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterBackWord_quarterWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterWord_quarterBackWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarter_realify
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.quarterBack_realify
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permute
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permute_inverse
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permute_inverse'
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permute_identity
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permute_mul
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permuteEquiv
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permute_X
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permute_Y
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permuteStep
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permuteStep_inverse
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permuteStep_value
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permuteStep_cost
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permuteWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.evaluate_permuteWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.cost_permuteWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permuteWord_inverse
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permuteWord_inverse'
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.permute_realify
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisMap
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisMapBack
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisMapBack_axisMap
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisMap_axisMapBack
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisMap_identity
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisMap_mul
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisMap_inv
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisMap_relative
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisMap_realify
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisBackWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.evaluate_axisWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.evaluate_axisBackWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.cost_axisWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.cost_axisBackWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisBackWord_axisWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisWord_axisBackWord
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisCoordinate
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisMap_selected_height
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.AxisPositiveCone
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.axisMap_cone_iff
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.selected_positiveCone_iff
#print axioms RicciVerification.L1RealPolygonAxisSymmetries.selected_image_cone_free
