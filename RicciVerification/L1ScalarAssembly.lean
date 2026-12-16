module

public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.Curry
public import Mathlib.Data.Fin.VecNotation

/-! Concrete scalar L1 realization of finite sums of scalar L1 maps,
including two genuine real horizontal coordinates. Reuse: canonical
Mathlib indicator classes and Tau Ceti's disjoint-indicator norm and
Bochner Fubini linear isometric equivalence (Apache-2.0, exact pinned
revision). No metric embedding or graph estimate is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory
open scoped BigOperators ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section

section Assembly
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

def countL1Assembly (v : ι → Ω →₁[μ] ℝ) :
    Lp (Ω →₁[μ] ℝ) 1 (Measure.count : Measure ι) :=
  ∑ i, indicatorConstLp 1 (measurableSet_singleton i)
    (by simp : (Measure.count : Measure ι) {i} ≠ ∞) (v i)

lemma countL1Assembly_sub (v w : ι → Ω →₁[μ] ℝ) :
    countL1Assembly (fun i => v i-w i) = countL1Assembly v-countL1Assembly w := by
  unfold countL1Assembly
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [indicatorConstLp_sub]

lemma countL1Assembly_norm (v : ι → Ω →₁[μ] ℝ) : ‖countL1Assembly v‖ = ∑ i, ‖v i‖ := by
  classical
  have hd : Pairwise (Function.onFun Disjoint (fun i : ι => ({i} : Set ι))) := by
    intro i j hij
    exact Set.disjoint_singleton.mpr hij
  rw [countL1Assembly,TauCeti.norm_sum_indicatorConstLp_one
    (fun i => measurableSet_singleton i) (fun i => by simp) hd]
  simp only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_mul]

/-- Actual scalar L1 assembly, with genuine product measure and canonical
Fubini isometry rather than an abstract closure-under-sums assumption. -/
def scalarL1Assembly (v : ι → Ω →₁[μ] ℝ) : (ι × Ω) →₁[(Measure.count : Measure ι).prod μ] ℝ :=
  (Lp.curryEquiv ℝ ℝ (Measure.count : Measure ι) μ ENNReal.one_ne_top).symm (countL1Assembly v)

/-- Exact pair norm, including an empty index type. -/
theorem scalarL1Assembly_pair_norm (v w : ι → Ω →₁[μ] ℝ) :
    ‖scalarL1Assembly v-scalarL1Assembly w‖ = ∑ i, ‖v i-w i‖ := by
  unfold scalarL1Assembly
  rw [←map_sub,LinearIsometryEquiv.norm_map,←countL1Assembly_sub,countL1Assembly_norm]

end Assembly

section UnitIndicator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {s : Set Ω} (hs : MeasurableSet s) (hμ : μ s = 1)

def unitIndicatorL1 (c : ℝ) : Ω →₁[μ] ℝ :=
  indicatorConstLp 1 hs (by rw [hμ];simp) c

/-- A genuine measurable unit-mass set supplies an actual isometric real
coordinate in the same scalar L1 space. -/
theorem unitIndicatorL1_pair_norm (c d : ℝ) :
    ‖unitIndicatorL1 hs hμ c-unitIndicatorL1 hs hμ d‖ = |c-d| := by
  unfold unitIndicatorL1
  rw [indicatorConstLp_sub,norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp only [measureReal_def,hμ,ENNReal.toReal_one,Real.one_rpow,mul_one,Real.norm_eq_abs]

variable [SigmaFinite μ]

include hs hμ

/-- Two actual real coordinates and any actual scalar L1 map are realized
in one scalar L1 space, with their sum norm exactly preserved. -/
theorem adjoin_two_real_coordinates {X : Type*} (x y : X → ℝ) (F : X → Ω →₁[μ] ℝ) :
    ∃ G : X → (Fin 3 × Ω) →₁[(Measure.count : Measure (Fin 3)).prod μ] ℝ,
      ∀ a b, ‖G b-G a‖ = |x b-x a|+|y b-y a|+‖F b-F a‖ := by
  let V (a : X) : Fin 3 → Ω →₁[μ] ℝ :=
    ![unitIndicatorL1 hs hμ (x a),unitIndicatorL1 hs hμ (y a),F a]
  refine ⟨fun a => scalarL1Assembly (V a),?_⟩
  intro a b
  rw [scalarL1Assembly_pair_norm]
  simp only [V,Fin.sum_univ_succ,Fin.val_zero,Matrix.cons_val_zero,Fin.succ_zero_eq_one,
    Matrix.cons_val_one,Matrix.cons_val_succ,Fin.sum_univ_zero,Fin.succ_one_eq_two,add_zero]
  rw [unitIndicatorL1_pair_norm,unitIndicatorL1_pair_norm]
  ring

end UnitIndicator

#print axioms countL1Assembly_norm
#print axioms scalarL1Assembly_pair_norm
#print axioms unitIndicatorL1_pair_norm
#print axioms adjoin_two_real_coordinates

end
end RicciVerification.L1Endpoint
