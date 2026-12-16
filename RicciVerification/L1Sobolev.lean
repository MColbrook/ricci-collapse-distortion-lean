module

public import RicciVerification.L1SobolevCuts
public import RicciVerification.L1CutoffLocalization
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual global scalar Sobolev from genuine H5 cut isoperimetry.
Finite real layer-cake identities are reused with attribution from the
pinned Tau Ceti contributors (Apache-2.0). Canonical PiLp Minkowski and
proved whole-group finite coarea yield a dimension-independent bound on
every finite sample. No NY or Sobolev conclusion is an assumption. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset WithLp
open scoped ENNReal BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice RicciVerification.HilbertVertical
local instance : Fact (1 ≤ sobolevExponent) := ⟨by
  change (1 : ℝ≥0∞) ≤ 6/5
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by simp)]
  norm_num⟩

/-- The SAME actual finite layer cake represents values and every pair
increment. This reuses Tau Ceti's proved nonnegative finite widths. -/
theorem nonnegative_value_pair_coarea {X : Type*} [DecidableEq X] {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hfin : f.HasFiniteSupport) :
    ∃ (w : ℝ →₀ ℝ) (A : ℝ → Finset X), (∀ t, 0 ≤ w t) ∧
      (∀ x, f x=∑ t ∈ w.support, w t*cutIndicator (A t) x) ∧
      ∀ x y, |f x-f y|=∑ t ∈ w.support,
        w t*|cutIndicator (A t) x-cutIndicator (A t) y| := by
  classical
  let S := hfin.toFinset
  obtain ⟨w,hw,hws,hwe⟩ :=
    (insert 0 (S.image f)).exists_finsupp_sum_ite_lt_eq (by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact le_rfl
      · obtain ⟨x,_,rfl⟩ := mem_image.mp ha
        exact hf x)
  have hfS (x : X) (hx : x ∉ S) : f x=0 :=
    not_not.mp fun h => hx (hfin.mem_toFinset.mpr h)
  have hrep (x : X) : w.sum (fun t c => if t < f x then c else 0)=f x := by
    apply hwe
    by_cases hx : x ∈ S
    · exact mem_insert_of_mem (mem_image_of_mem f hx)
    · simp [hfS x hx]
  let A (t : ℝ) := S.filter (fun x => t < f x)
  have hlevel (t : ℝ) (ht : 0 ≤ t) (x : X) : x ∈ A t ↔ t < f x := by
    simp only [A,mem_filter]
    exact ⟨And.right,fun h => ⟨hfin.mem_toFinset.mpr (ne_of_gt (ht.trans_lt h)),h⟩⟩
  refine ⟨w,A,hw,?_,?_⟩
  · intro x
    calc
      f x=w.sum (fun t c => if t < f x then c else 0) := (hrep x).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t ht
        by_cases hlt : t < f x <;> simp [cutIndicator,hlevel t (hws t ht).1 x,hlt]
  · intro x y
    calc
      |f x-f y|=w.sum (fun t c => c*
          |(if t < f x then (1 : ℝ) else 0)-(if t < f y then (1 : ℝ) else 0)|) := by
        rw [←w.abs_sum_ite_lt_sub hw,hrep,hrep]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t ht
        simp only [cutIndicator,hlevel t (hws t ht).1]

/-- Actual whole-group horizontal coarea, with one common family of
finite cuts and the genuine source right-generator orientation. -/
theorem nonnegative_global_horizontal_coarea (U : Point 2 →₀ ℝ) (hU : ∀ x, 0 ≤ U x) :
    ∃ (w : ℝ →₀ ℝ) (A : ℝ → Finset (Point 2)), (∀ t, 0 ≤ w t) ∧
      (∀ x, U x=∑ t ∈ w.support, w t*cutIndicator (A t) x) ∧
      globalHorizontalNormSum U=∑ t ∈ w.support, w t*(horizontalBoundaryCard (A t) : ℝ) := by
  obtain ⟨w,A,hw,hval,hpair⟩ := nonnegative_value_pair_coarea hU U.hasFiniteSupport
  refine ⟨w,A,hw,hval,?_⟩
  have hOne (g : Point 2) : finsuppNormSum (latticeShift g U-U)=
      ∑ t ∈ w.support, w t*(rightBoundaryCard (A t) g : ℝ) := by
    rw [finsuppNormSum_eq_tsum]
    simp only [Finsupp.sub_apply,latticeShift_apply,Real.norm_eq_abs]
    simp_rw [hpair]
    rw [Summable.tsum_finsetSum (fun t ht => Summable.mul_left (w t)
      (right_cut_distance_summable (A t) g))]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Summable.tsum_mul_left (w t) (right_cut_distance_summable (A t) g),
      right_cut_distance_eq_boundary]
  simp only [globalHorizontalNormSum,hOne]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [←Finset.mul_sum]
  simp only [horizontalBoundaryCard,Nat.cast_sum]

def absoluteFinsupp (U : Point 2 →₀ ℝ) : Point 2 →₀ ℝ := U.mapRange (fun r => |r|) (by simp)
@[simp] lemma absoluteFinsupp_apply (U : Point 2 →₀ ℝ) (x : Point 2) : absoluteFinsupp U x=|U x| := rfl

lemma finsupp_right_difference_summable (U : Point 2 →₀ ℝ) (g : Point 2) :
    Summable (fun x => |U (x*g)-U x|) := by
  classical
  let d := latticeShift g U-U
  have hd : Summable (fun x => ‖d x‖) := summable_of_ne_finset_zero (s := d.support) (fun x hx => by
    rw [Finsupp.notMem_support_iff.mp hx,norm_zero])
  simpa only [d,Finsupp.sub_apply,latticeShift_apply,Real.norm_eq_abs] using hd

/-- Actual absolute-value contraction of the whole-group horizontal
energy; all involved derivatives are proved summable from finite support. -/
theorem absoluteFinsupp_global_horizontal_le (U : Point 2 →₀ ℝ) :
    globalHorizontalNormSum (absoluteFinsupp U) ≤ globalHorizontalNormSum U := by
  unfold globalHorizontalNormSum
  apply Finset.sum_le_sum
  intro s hs
  rw [finsuppNormSum_eq_tsum,finsuppNormSum_eq_tsum]
  simp only [Finsupp.sub_apply,latticeShift_apply,Real.norm_eq_abs,absoluteFinsupp_apply]
  exact Summable.tsum_le_tsum (fun x => abs_abs_sub_abs_le_abs_sub _ _)
    (finsupp_right_difference_summable (absoluteFinsupp U) s.value)
    (finsupp_right_difference_summable U s.value)

/-- Genuine global finite-support scalar Sobolev on actual source H5,
using canonical L^(6/5) on ANY finite sample and the ACTUAL whole-group
horizontal L1 energy, with one explicit absolute constant. -/
theorem source_finite_scalar_sobolev (U : Point 2 →₀ ℝ) (T : Finset (Point 2)) :
    ‖finiteSobolevVector T (fun x => U x)‖ ≤ 256*globalHorizontalNormSum U := by
  obtain ⟨w,A,hw,hval,henergy⟩ := nonnegative_global_horizontal_coarea (absoluteFinsupp U)
    (fun x => abs_nonneg (U x))
  have hVec : finiteSobolevVector T (fun x => absoluteFinsupp U x)=
      ∑ t ∈ w.support, w t • finiteSobolevVector T (cutIndicator (A t)) := by
    apply PiLp.ext
    intro x
    simp only [finiteSobolevVector,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,
      PiLp.toLp_apply,smul_eq_mul]
    exact hval x.val
  have hNorm : ‖finiteSobolevVector T (fun x => U x)‖=
      ‖finiteSobolevVector T (fun x => absoluteFinsupp U x)‖ := by
    rw [PiLp.norm_eq_sum (by norm_num),PiLp.norm_eq_sum (by norm_num)]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    simp only [finiteSobolevVector,PiLp.toLp_apply,absoluteFinsupp_apply,Real.norm_eq_abs,abs_abs]
  calc
    _ = ‖∑ t ∈ w.support, w t • finiteSobolevVector T (cutIndicator (A t))‖ := hNorm.trans (congrArg norm hVec)
    _ ≤ ∑ t ∈ w.support, ‖w t • finiteSobolevVector T (cutIndicator (A t))‖ := norm_sum_le _ _
    _ = ∑ t ∈ w.support, w t*‖finiteSobolevVector T (cutIndicator (A t))‖ := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [norm_smul,Real.norm_of_nonneg (hw t)]
    _ ≤ ∑ t ∈ w.support, w t*(256*(horizontalBoundaryCard (A t) : ℝ)) :=
      Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (finite_sobolev_cut_bound (A t) T) (hw t)
    _ = 256*globalHorizontalNormSum (absoluteFinsupp U) := by
      rw [henergy,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (absoluteFinsupp_global_horizontal_le U) (by norm_num)

#print axioms nonnegative_value_pair_coarea
#print axioms nonnegative_global_horizontal_coarea
#print axioms absoluteFinsupp_global_horizontal_le
#print axioms source_finite_scalar_sobolev

end
end RicciVerification.L1Perimeter
