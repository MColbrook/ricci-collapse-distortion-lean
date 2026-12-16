module

public import RicciVerification.L1RealGraphSlicing
public import RicciVerification.Heisenberg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Real-height H5 graph slope from actual real horizontal-axis polygons.
All polygon displacements use exactly the source real Heisenberg law and
cost sum |axis amount|. Extra-coordinate commutation gives a genuine
two-step polygon between adjacent-slice graph points; all slice and
rounding bounds are then discharged. The final bound is C R^5/(1-lam).
The regularity condition is explicit geometric polygon-slope data, not a
perimeter estimate. No continuous Carnot metric equivalence, all-cut
corona decomposition, or NY endpoint theorem is asserted. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice RicciVerification.HilbertVertical

structure RealHorizontalStep (m : ℕ) where
  coordinate : Fin m
  xDirection : Bool
  amount : ℝ

def RealHorizontalStep.value {m : ℕ} (s : RealHorizontalStep m) : HeisenbergPoint m :=
  if s.xDirection then heisenbergX s.coordinate s.amount else heisenbergY s.coordinate s.amount

def realHorizontalEvaluate {m : ℕ} : List (RealHorizontalStep m) → HeisenbergPoint m
  | [] => heisenbergIdentity m
  | s::w => heisenbergMul s.value (realHorizontalEvaluate w)

def realHorizontalCost {m : ℕ} : List (RealHorizontalStep m) → ℝ
  | [] => 0
  | s::w => |s.amount|+realHorizontalCost w

lemma realHorizontalCost_nonneg {m : ℕ} (w : List (RealHorizontalStep m)) :
    0 ≤ realHorizontalCost w := by
  induction w with
  | nil => exact le_rfl
  | cons s w ih => exact add_nonneg (abs_nonneg _) ih

def realSlicePoint (h : HeisenbergPoint 1) (y x : ℝ) : HeisenbergPoint 2 :=
  ⟨![h.x 0,x],![h.y 0,y],h.z⟩

lemma realSlicePoint_mul_base (h k : HeisenbergPoint 1) (y x : ℝ) :
    heisenbergMul (realSlicePoint h y x) (realSlicePoint k 0 0) =
      realSlicePoint (heisenbergMul h k) y x := by
  apply HeisenbergPoint.ext
  · funext i;fin_cases i <;> simp [realSlicePoint,heisenbergMul]
  · funext i;fin_cases i <;> simp [realSlicePoint,heisenbergMul]
  · simp [realSlicePoint,heisenbergMul,Fin.sum_univ_two]

lemma realSlicePoint_mul_xAxis (h : HeisenbergPoint 1) (y x t : ℝ) :
    heisenbergMul (realSlicePoint h y x) (heisenbergX (1 : Fin 2) t) =
      realSlicePoint h y (x+t) := by
  apply HeisenbergPoint.ext
  · funext i;fin_cases i <;> simp [realSlicePoint,heisenbergMul,heisenbergX]
  · funext i;fin_cases i <;> simp [realSlicePoint,heisenbergMul,heisenbergX]
  · simp [realSlicePoint,heisenbergMul,heisenbergX]

def realSliceStep : Letter 1 → RealHorizontalStep 2
  | .xPos _ => ⟨0,true,1⟩
  | .xNeg _ => ⟨0,true,-1⟩
  | .yPos _ => ⟨0,false,1⟩
  | .yNeg _ => ⟨0,false,-1⟩

lemma realSliceStep_value (s : Letter 1) :
    (realSliceStep s).value=realSlicePoint (realify s.value) 0 0 := by
  cases s with
  | xPos j =>
    fin_cases j
    apply HeisenbergPoint.ext
    · funext i;fin_cases i <;> simp [realSliceStep,RealHorizontalStep.value,realSlicePoint,realify,Letter.value,heisenbergX]
    · funext i;fin_cases i <;> simp [realSliceStep,RealHorizontalStep.value,realSlicePoint,realify,Letter.value,heisenbergX]
    · simp [realSliceStep,RealHorizontalStep.value,realSlicePoint,realify,Letter.value,heisenbergX,heisenbergY]
  | xNeg j =>
    fin_cases j
    apply HeisenbergPoint.ext
    · funext i;fin_cases i <;> simp [realSliceStep,RealHorizontalStep.value,realSlicePoint,realify,Letter.value,heisenbergX]
    · funext i;fin_cases i <;> simp [realSliceStep,RealHorizontalStep.value,realSlicePoint,realify,Letter.value,heisenbergX]
    · simp [realSliceStep,RealHorizontalStep.value,realSlicePoint,realify,Letter.value,heisenbergX,heisenbergY]
  | yPos j =>
    fin_cases j
    apply HeisenbergPoint.ext
    · funext i;fin_cases i <;> simp [realSliceStep,RealHorizontalStep.value,realSlicePoint,realify,Letter.value,heisenbergY]
    · funext i;fin_cases i <;> simp [realSliceStep,RealHorizontalStep.value,realSlicePoint,realify,Letter.value,heisenbergY]
    · simp [realSliceStep,RealHorizontalStep.value,realSlicePoint,realify,Letter.value,heisenbergX,heisenbergY]
  | yNeg j =>
    fin_cases j
    apply HeisenbergPoint.ext
    · funext i;fin_cases i <;> simp [realSliceStep,RealHorizontalStep.value,realSlicePoint,realify,Letter.value,heisenbergY]
    · funext i;fin_cases i <;> simp [realSliceStep,RealHorizontalStep.value,realSlicePoint,realify,Letter.value,heisenbergY]
    · simp [realSliceStep,RealHorizontalStep.value,realSlicePoint,realify,Letter.value,heisenbergX,heisenbergY]

lemma realSliceStep_cost (s : Letter 1) : |(realSliceStep s).amount|=1 := by
  cases s <;> norm_num [realSliceStep]

def realGraphPoint (f : Point 1 → ℤ → ℝ) (h : Point 1) (y : ℤ) : HeisenbergPoint 2 :=
  realSlicePoint (realify h) (y : ℝ) (f h y)

lemma real_graph_relative_step (f : Point 1 → ℤ → ℝ) (h : Point 1) (y : ℤ) (s : Letter 1) :
    heisenbergMul (heisenbergInv (realGraphPoint f h y)) (realGraphPoint f (h*s.value) y) =
      heisenbergMul (realSliceStep s).value (heisenbergX (1 : Fin 2) (f (h*s.value) y-f h y)) := by
  have he : realGraphPoint f (h*s.value) y =
      heisenbergMul (heisenbergMul (realGraphPoint f h y) (realSlicePoint (realify s.value) 0 0))
        (heisenbergX (1 : Fin 2) (f (h*s.value) y-f h y)) := by
    unfold realGraphPoint
    rw [realSlicePoint_mul_base,realSlicePoint_mul_xAxis,realify_mul]
    congr 1
    ring
  rw [he,←heisenbergMul_assoc,←heisenbergMul_assoc,heisenbergInv_mul,heisenbergIdentity_mul,
    realSliceStep_value]

/-- Explicit geometric slope test along genuine source-axis polygons
between actual real-height graph points on lattice-base slices. -/
def HasRealPolygonSlope (lam : ℝ) (f : Point 1 → ℤ → ℝ) : Prop :=
  ∀ (h k : Point 1) (y v : ℤ) (w : List (RealHorizontalStep 2)),
    realHorizontalEvaluate w=heisenbergMul (heisenbergInv (realGraphPoint f h y)) (realGraphPoint f k v) →
      |f k v-f h y| ≤ lam*realHorizontalCost w

/-- Flat graphs satisfy the geometric condition, including zero slope. -/
theorem real_polygon_slope_const {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) :
    HasRealPolygonSlope lam (fun _ _ => a) := by
  intro h k y v w he
  simp only [sub_self,abs_zero]
  exact mul_nonneg hlam (realHorizontalCost_nonneg w)

/-- Actual two-step real horizontal polygon proves the full slice bound. -/
theorem real_polygon_slope_slice_edge_bound {lam : ℝ} (hlam : lam < 1)
    {f : Point 1 → ℤ → ℝ} (hf : HasRealPolygonSlope lam f)
    (h : Point 1) (y : ℤ) (s : Letter 1) :
    |f (h*s.value) y-f h y| ≤ lam/(1-lam) := by
  let w : List (RealHorizontalStep 2) :=
    [realSliceStep s,⟨1,true,f (h*s.value) y-f h y⟩]
  have he : realHorizontalEvaluate w=
      heisenbergMul (heisenbergInv (realGraphPoint f h y)) (realGraphPoint f (h*s.value) y) := by
    rw [real_graph_relative_step]
    simp [w,realHorizontalEvaluate,RealHorizontalStep.value,heisenbergMul_identity]
  have hc : realHorizontalCost w=1+|f (h*s.value) y-f h y| := by
    simp only [w,realHorizontalCost,realSliceStep_cost,add_zero]
  have hb := hf h (h*s.value) y y w he
  rw [hc] at hb
  apply (le_div_iff₀ (sub_pos.mpr hlam)).mpr
  nlinarith only [hb]

/-- Genuine lattice boundary estimate for arbitrary real-height graphs
with explicit geometric polygon slope. Rounding is exact on the lattice;
the final constant is absolute and the slope factor is 1/(1-lam). -/
theorem real_polygon_graph_perimeter_bound {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam < 1) {f : Point 1 → ℤ → ℝ}
    (hf : HasRealPolygonSlope lam f) {R : ℕ} (hR : 1 ≤ R) :
    ‖graphVerticalVector (roundedGraph f) ((ballFinset 1 R).product
        (Finset.Icc (-(R : ℤ)) (R : ℤ))) (R^2)‖ ≤ graphPerimeterConstant*(R : ℝ)^5/(1-lam) := by
  have hL : 0 ≤ lam/(1-lam) := div_nonneg hlam0 (sub_pos.mpr hlam).le
  have hb := real_height_graph_perimeter_bound f hR hL
    (fun y hy h s hh hhs => real_polygon_slope_slice_edge_bound hlam hf h y s)
  calc
    _ ≤ graphPerimeterConstant*(R : ℝ)^5*(lam/(1-lam)+1) := hb
    _ = _ := by field_simp [(sub_pos.mpr hlam).ne'] <;> ring

#print axioms real_graph_relative_step
#print axioms real_polygon_slope_const
#print axioms real_polygon_slope_slice_edge_bound
#print axioms real_polygon_graph_perimeter_bound

end
end RicciVerification.L1Perimeter
