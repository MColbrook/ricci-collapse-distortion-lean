module

public import RicciVerification.L1RealGraphPolygons
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual horizontal-polygon semigroups for intrinsic graph extension.

Primary Codex AI implementation, excluded from independent body review.
The actual real-axis polygon objects and graph-perimeter supplier retain
L1RealGraphPolygons' recorded authorship. Canonical lists, real arithmetic,
finite sums, absolute values and proof-producing tactics retain the pinned
Lean/Mathlib original contributors and Apache 2.0 notices.

Every real H5 point is reached by an explicit EIGHT-step axis polygon in the
source's nonsymmetric law. The last four steps are the actual central
rectangle, with its exact signed correction. No CC-distance or topology
instance is installed. Append, reverse and costs are proved for these actual
polygons. The cone uses a witnessed strict polygon cost inequality, not a
postulated metric or a graph-extension theorem.

The cone is closed under the actual group multiplication, contains positive
height-axis steps when lambda<1, excludes identity when lambda>=0, and admits
both left and right small negative height-axis perturbations. These are
algebraic supporting inputs for a later real-completeness graph construction.
No all-cut cone avoidance, stopping region, corona or NY conclusion follows
from this file alone.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option Elab.async false
open scoped BigOperators
namespace RicciVerification.L1PolygonCones
noncomputable section
open L1Perimeter
attribute [local instance] Classical.propDecidable

def heightAxis (t : ℝ) : HeisenbergPoint 2 := heisenbergX (1 : Fin 2) t

theorem heightAxis_x (t : ℝ) : (heightAxis t).x (1 : Fin 2)=t := by
  simp [heightAxis,heisenbergX]

theorem heightAxis_mul (s t : ℝ) :
    heisenbergMul (heightAxis s) (heightAxis t)=heightAxis (s+t) := by
  apply HeisenbergPoint.ext
  · funext j
    by_cases hj : j=(1 : Fin 2) <;> simp [heightAxis,heisenbergX,heisenbergMul,hj]
  · funext j
    simp [heightAxis,heisenbergX,heisenbergMul]
  · simp [heightAxis,heisenbergX,heisenbergMul]

theorem heightAxis_inv (t : ℝ) : heisenbergInv (heightAxis t)=heightAxis (-t) := by
  apply HeisenbergPoint.ext
  · funext j
    by_cases hj : j=(1 : Fin 2) <;> simp [heightAxis,heisenbergX,heisenbergInv,hj]
  · funext j
    simp [heightAxis,heisenbergX,heisenbergInv]
  · simp [heightAxis,heisenbergX,heisenbergInv]

theorem evaluate_append {m : ℕ} (u v : List (RealHorizontalStep m)) :
    realHorizontalEvaluate (u++v)=
      heisenbergMul (realHorizontalEvaluate u) (realHorizontalEvaluate v) := by
  induction u with
  | nil => simp only [List.nil_append,realHorizontalEvaluate,heisenbergIdentity_mul]
  | cons a u ih =>
    simp only [List.cons_append,realHorizontalEvaluate,ih,heisenbergMul_assoc]

theorem cost_append {m : ℕ} (u v : List (RealHorizontalStep m)) :
    realHorizontalCost (u++v)=realHorizontalCost u+realHorizontalCost v := by
  induction u with
  | nil => simp only [List.nil_append,realHorizontalCost,zero_add]
  | cons a u ih => simp only [List.cons_append,realHorizontalCost,ih,add_assoc]

def reverseStep {m : ℕ} (s : RealHorizontalStep m) : RealHorizontalStep m :=
  ⟨s.coordinate,s.xDirection,-s.amount⟩

theorem reverseStep_value {m : ℕ} (s : RealHorizontalStep m) :
    (reverseStep s).value=heisenbergInv s.value := by
  cases hs : s.xDirection <;>
    ext j <;> simp [reverseStep,RealHorizontalStep.value,hs,heisenbergX,heisenbergY,heisenbergInv] <;>
      split_ifs <;> simp_all

theorem reverseStep_cost {m : ℕ} (s : RealHorizontalStep m) :
    |(reverseStep s).amount|=|s.amount| := by
  simp only [reverseStep,abs_neg]

def inverseWord {m : ℕ} (w : List (RealHorizontalStep m)) : List (RealHorizontalStep m) :=
  w.reverse.map reverseStep

theorem inverse_product {m : ℕ} (g h : HeisenbergPoint m) :
    heisenbergInv (heisenbergMul g h)=
      heisenbergMul (heisenbergInv h) (heisenbergInv g) := by
  apply HeisenbergPoint.ext
  · funext j
    simp only [heisenbergInv,heisenbergMul]
    ring
  · funext j
    simp only [heisenbergInv,heisenbergMul]
    ring
  · simp only [heisenbergInv,heisenbergMul,add_mul,mul_add,
      neg_mul,mul_neg,neg_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib]
    ring

theorem evaluate_inverseWord {m : ℕ} (w : List (RealHorizontalStep m)) :
    realHorizontalEvaluate (inverseWord w)=heisenbergInv (realHorizontalEvaluate w) := by
  induction w with
  | nil =>
    simp [inverseWord,realHorizontalEvaluate,heisenbergInv,heisenbergIdentity]
  | cons a w ih =>
    have he : inverseWord (a::w)=inverseWord w++[reverseStep a] := by
      simp only [inverseWord,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    rw [he,evaluate_append,ih]
    simp only [realHorizontalEvaluate,heisenbergMul_identity,reverseStep_value,inverse_product]

theorem cost_inverseWord {m : ℕ} (w : List (RealHorizontalStep m)) :
    realHorizontalCost (inverseWord w)=realHorizontalCost w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have he : inverseWord (a::w)=inverseWord w++[reverseStep a] := by
      simp only [inverseWord,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    rw [he,cost_append,ih]
    simp only [realHorizontalCost,reverseStep_cost,add_zero,add_comm]

def completeWord (g : HeisenbergPoint 2) : List (RealHorizontalStep 2) :=
  let z : ℝ := g.z-(g.x 0*g.y 0+g.x 1*g.y 1)
  [⟨0,true,g.x 0⟩,⟨1,true,g.x 1⟩,⟨0,false,g.y 0⟩,⟨1,false,g.y 1⟩,
    ⟨0,true,z⟩,⟨0,false,1⟩,⟨0,true,-z⟩,⟨0,false,-1⟩]

theorem evaluate_completeWord (g : HeisenbergPoint 2) :
    realHorizontalEvaluate (completeWord g)=g := by
  apply HeisenbergPoint.ext
  · funext j
    fin_cases j <;>
      simp [completeWord,realHorizontalEvaluate,RealHorizontalStep.value,
        heisenbergX,heisenbergY,heisenbergMul,heisenbergIdentity,Fin.sum_univ_two] <;> ring
  · funext j
    fin_cases j <;>
      simp [completeWord,realHorizontalEvaluate,RealHorizontalStep.value,
        heisenbergX,heisenbergY,heisenbergMul,heisenbergIdentity,Fin.sum_univ_two] <;> ring
  · simp [completeWord,realHorizontalEvaluate,RealHorizontalStep.value,
      heisenbergX,heisenbergY,heisenbergMul,heisenbergIdentity,Fin.sum_univ_two]
    ring

theorem every_point_has_word (g : HeisenbergPoint 2) :
    ∃w : List (RealHorizontalStep 2),realHorizontalEvaluate w=g :=
  ⟨completeWord g,evaluate_completeWord g⟩

def PositiveCone (lam : ℝ) (g : HeisenbergPoint 2) : Prop :=
  ∃w : List (RealHorizontalStep 2),realHorizontalEvaluate w=g ∧
    lam*realHorizontalCost w<g.x (1 : Fin 2)

theorem positiveCone_positive_height {lam : ℝ} (hlam0 : 0≤lam)
    {g : HeisenbergPoint 2} (hg : PositiveCone lam g) : 0<g.x (1 : Fin 2) := by
  obtain ⟨w,_hw,hcost⟩ := hg
  exact lt_of_le_of_lt (mul_nonneg hlam0 (realHorizontalCost_nonneg w)) hcost

theorem identity_not_positiveCone {lam : ℝ} (hlam0 : 0≤lam) :
    ¬PositiveCone lam (heisenbergIdentity 2) := by
  intro h
  have hh := positiveCone_positive_height hlam0 h
  norm_num only [heisenbergIdentity] at hh

theorem positiveCone_mul {lam : ℝ} {g h : HeisenbergPoint 2}
    (hg : PositiveCone lam g) (hh : PositiveCone lam h) :
    PositiveCone lam (heisenbergMul g h) := by
  obtain ⟨u,hu,huc⟩ := hg
  obtain ⟨v,hv,hvc⟩ := hh
  refine ⟨u++v,?_,?_⟩
  · rw [evaluate_append,hu,hv]
  · rw [cost_append]
    change lam*(realHorizontalCost u+realHorizontalCost v)<g.x 1+h.x 1
    nlinarith only [huc,hvc]

theorem heightAxis_mem_positiveCone {lam t : ℝ}
    (_hlam0 : 0≤lam) (hlam : lam<1) (ht : 0<t) :
    PositiveCone lam (heightAxis t) := by
  refine ⟨[⟨1,true,t⟩],?_,?_⟩
  · simp only [realHorizontalEvaluate,RealHorizontalStep.value,ite_true,
      heisenbergMul_identity,heightAxis]
  · simp only [realHorizontalCost,add_zero,abs_of_pos ht,heightAxis_x]
    nlinarith only [mul_pos (sub_pos.mpr hlam) ht]

/-- Both strict perturbations are PAID by the actual polygon witness margin. -/
theorem positiveCone_small_negative_shifts {lam : ℝ} (hlam0 : 0≤lam)
    {g : HeisenbergPoint 2} (hg : PositiveCone lam g) :
    ∃e : ℝ,0<e ∧
      PositiveCone lam (heisenbergMul g (heightAxis (-e))) ∧
      PositiveCone lam (heisenbergMul (heightAxis (-e)) g) := by
  obtain ⟨w,hw,hcost⟩ := hg
  let margin : ℝ := g.x (1 : Fin 2)-lam*realHorizontalCost w
  have hm : 0<margin := sub_pos.mpr hcost
  let e : ℝ := margin/(2*(1+lam))
  have hden : 0<2*(1+lam) := by positivity
  have he : 0<e := div_pos hm hden
  have heq : 2*(1+lam)*e=margin := by
    dsimp only [e]
    field_simp [hden.ne'] <;> ring
  have hsmall : (1+lam)*e<margin := by nlinarith only [heq,hm]
  dsimp only [margin] at hsmall
  refine ⟨e,he,⟨w++[⟨1,true,-e⟩],?_,?_⟩,⟨⟨1,true,-e⟩::w,?_,?_⟩⟩
  · rw [evaluate_append,hw]
    simp only [realHorizontalEvaluate,RealHorizontalStep.value,ite_true,
      heisenbergMul_identity,heightAxis]
  · rw [cost_append]
    simp only [realHorizontalCost,add_zero,abs_neg,abs_of_pos he]
    change lam*(realHorizontalCost w+e)<g.x 1-e
    nlinarith only [hsmall]
  · simp only [realHorizontalEvaluate,RealHorizontalStep.value,ite_true,heightAxis,hw]
  · simp only [realHorizontalCost,abs_neg,abs_of_pos he]
    change lam*(e+realHorizontalCost w)< -e+g.x 1
    nlinarith only [hsmall]

end
end RicciVerification.L1PolygonCones
end

#print axioms RicciVerification.L1PolygonCones.heightAxis
#print axioms RicciVerification.L1PolygonCones.heightAxis_x
#print axioms RicciVerification.L1PolygonCones.heightAxis_mul
#print axioms RicciVerification.L1PolygonCones.heightAxis_inv
#print axioms RicciVerification.L1PolygonCones.evaluate_append
#print axioms RicciVerification.L1PolygonCones.cost_append
#print axioms RicciVerification.L1PolygonCones.reverseStep
#print axioms RicciVerification.L1PolygonCones.reverseStep_value
#print axioms RicciVerification.L1PolygonCones.reverseStep_cost
#print axioms RicciVerification.L1PolygonCones.inverseWord
#print axioms RicciVerification.L1PolygonCones.inverse_product
#print axioms RicciVerification.L1PolygonCones.evaluate_inverseWord
#print axioms RicciVerification.L1PolygonCones.cost_inverseWord
#print axioms RicciVerification.L1PolygonCones.completeWord
#print axioms RicciVerification.L1PolygonCones.evaluate_completeWord
#print axioms RicciVerification.L1PolygonCones.every_point_has_word
#print axioms RicciVerification.L1PolygonCones.PositiveCone
#print axioms RicciVerification.L1PolygonCones.positiveCone_positive_height
#print axioms RicciVerification.L1PolygonCones.identity_not_positiveCone
#print axioms RicciVerification.L1PolygonCones.positiveCone_mul
#print axioms RicciVerification.L1PolygonCones.heightAxis_mem_positiveCone
#print axioms RicciVerification.L1PolygonCones.positiveCone_small_negative_shifts
