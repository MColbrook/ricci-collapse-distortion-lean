module

public import RicciVerification.MetricTensor
public import RicciVerification.ActualCoefficients
public import Mathlib.Topology.Constructions.SumProd
import Mathlib.Tactic.Positivity

/-!
Extension of a proved quantitative continuous-tensor lower bound through
the polar axis. The off-axis bound is an explicit hypothesis of this
general lemma. Instantiating it with the actual Ricci tensor still requires
the geometric curvature identification; this file does not assume or
declare the paper's Ricci conclusion.
-/

@[expose] public section

open scoped ContDiff
namespace RicciVerification.Cartesian
noncomputable section

def axisMargin {p m : ℕ} (q : Space p m) : ℝ :=
  1 / (10 * baseU q * baseL q)

theorem axisMargin_pos {p m : ℕ} (q : Space p m) : 0 < axisMargin q := by
  have hU := baseU_pos q
  have hL := baseL_pos q
  unfold axisMargin
  positivity

theorem axisMargin_contDiff (p m : ℕ) : ContDiff ℝ ∞ (@axisMargin p m) := by
  apply contDiff_const.div ((contDiff_const.mul (baseU_contDiff p m)).mul
    (baseL_contDiff p m))
  intro q
  have hU := baseU_pos q
  have hL := baseL_pos q
  positivity

theorem axisMargin_eq_derivativeMargin {p m : ℕ} (q : Space p m) :
    axisMargin q = derivativeMargin (Real.sqrt (radiusSquared q)) := by
  simp only [axisMargin, derivativeMargin, baseU_eq_paperU_radius, baseL_eq_paperL_radius]

theorem nonaxis_dense (p m : ℕ) : Dense {q : Space p m | q.1 ≠ 0} := by
  have h := (dense_compl_singleton (0 : Fin (p + 1) → ℝ)).prod
    (dense_univ : Dense (Set.univ : Set ((Fin m → ℝ) × ((Fin m → ℝ) × ℝ))))
  convert h using 1
  ext q
  simp

/-- Pointwise scalar continuity suffices; no choice of tensor norm is needed. -/
theorem continuousQuadratic_lower_extension {p m : ℕ}
    (R : Space p m → Space p m → ℝ)
    (hR : ∀ v, Continuous (fun q => R q v))
    (haway : ∀ q : Space p m, q.1 ≠ 0 → ∀ v : Space p m,
      axisMargin q * metricTensor q v v ≤ R q v) :
    ∀ q v : Space p m, axisMargin q * metricTensor q v v ≤ R q v := by
  intro q v
  have hl : Continuous (fun x : Space p m => axisMargin x * metricTensor x v v) :=
    (axisMargin_contDiff p m).continuous.mul
      (((metricTensor_contDiff p m).continuous.clm_apply continuous_const).clm_apply continuous_const)
  have hc := closure_minimal
    (show {x : Space p m | x.1 ≠ 0} ⊆
      {x : Space p m | axisMargin x * metricTensor x v v ≤ R x v} from
      fun x hx => haway x hx v) (isClosed_le hl (hR v))
  rw [(nonaxis_dense p m).closure_eq] at hc
  exact hc (Set.mem_univ q)

theorem continuousQuadratic_positive_of_nonaxis_lower {p m : ℕ}
    (R : Space p m → Space p m → ℝ)
    (hR : ∀ v, Continuous (fun q => R q v))
    (haway : ∀ q : Space p m, q.1 ≠ 0 → ∀ v : Space p m,
      axisMargin q * metricTensor q v v ≤ R q v) :
    ∀ q v : Space p m, v ≠ 0 → 0 < R q v := by
  intro q v hv
  exact (mul_pos (axisMargin_pos q) (metricTensor_positive q v hv)).trans_le
    (continuousQuadratic_lower_extension R hR haway q v)

theorem continuousTensor_lower_extension {p m : ℕ}
    (R : Space p m → Space p m →L[ℝ] Space p m →L[ℝ] ℝ) (hR : Continuous R)
    (haway : ∀ q : Space p m, q.1 ≠ 0 → ∀ v : Space p m,
      axisMargin q * metricTensor q v v ≤ R q v v) :
    ∀ q v : Space p m, axisMargin q * metricTensor q v v ≤ R q v v := by
  intro q v
  have hl : Continuous (fun x : Space p m => axisMargin x * metricTensor x v v) :=
    (axisMargin_contDiff p m).continuous.mul
      (((metricTensor_contDiff p m).continuous.clm_apply continuous_const).clm_apply continuous_const)
  have hr : Continuous (fun x : Space p m => R x v v) :=
    (hR.clm_apply continuous_const).clm_apply continuous_const
  have hc := closure_minimal
    (show {x : Space p m | x.1 ≠ 0} ⊆
      {x : Space p m | axisMargin x * metricTensor x v v ≤ R x v v} from
      fun x hx => haway x hx v) (isClosed_le hl hr)
  rw [(nonaxis_dense p m).closure_eq] at hc
  exact hc (Set.mem_univ q)

theorem continuousTensor_positive_of_nonaxis_lower {p m : ℕ}
    (R : Space p m → Space p m →L[ℝ] Space p m →L[ℝ] ℝ) (hR : Continuous R)
    (haway : ∀ q : Space p m, q.1 ≠ 0 → ∀ v : Space p m,
      axisMargin q * metricTensor q v v ≤ R q v v) :
    ∀ q v : Space p m, v ≠ 0 → 0 < R q v v := by
  intro q v hv
  exact (mul_pos (axisMargin_pos q) (metricTensor_positive q v hv)).trans_le
    (continuousTensor_lower_extension R hR haway q v)

end
end RicciVerification.Cartesian
