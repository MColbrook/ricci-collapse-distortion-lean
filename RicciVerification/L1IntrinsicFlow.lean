module

public import TauCeti.Analysis.ODE.GlobalSolution
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual characteristic charts for a bounded periodic intrinsic graph,
as used in Naor--Young, Foliated corona decompositions, Section3.2.
The real-plane vector field is (1,-ψ), so these are genuine ODE solutions,
not prescribed coordinate charts or unproved flow axioms. Reuse with
attribution: TauCeti.Analysis.ODE.GlobalSolution (Apache-2.0) supplies the
kernel-checked globally Lipschitz Picard construction, uniqueness and
continuous dependence. Special oscillating graphs and endpoint estimates
are not asserted here. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set
open scoped NNReal
namespace RicciVerification.L1Endpoint
noncomputable section

/-- The actual intrinsic horizontal characteristic field. -/
def intrinsicField (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (1,-ψ q)

lemma intrinsicField_lipschitz {ψ : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) : LipschitzWith K (intrinsicField ψ) := by
  change LipschitzWith K (fun q : ℝ × ℝ => ((1 : ℝ),-ψ q))
  have hc : LipschitzWith 0 (fun _ : ℝ × ℝ => (1 : ℝ)) := LipschitzWith.const 1
  simpa only [Pi.neg_def,max_eq_right (show (0 : ℝ≥0) ≤ K from zero_le)] using
    hc.prodMk hψ.neg

/-- The genuine global intrinsic flow. -/
def intrinsicFlow (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (q : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  ODE.globalSolution (intrinsicField ψ) (intrinsicField_lipschitz hψ) q s

@[simp] theorem intrinsicFlow_zero (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q : ℝ × ℝ) : intrinsicFlow ψ hψ q 0 = q :=
  ODE.globalSolution_zero _ _ _

theorem intrinsicFlow_hasDerivAt (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (intrinsicFlow ψ hψ q) (1,-ψ (intrinsicFlow ψ hψ q s)) s :=
  ODE.hasDerivAt_globalSolution _ _ _ _

theorem intrinsicFlow_add (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q : ℝ × ℝ) (s t : ℝ) :
    intrinsicFlow ψ hψ q (s+t) = intrinsicFlow ψ hψ (intrinsicFlow ψ hψ q s) t :=
  ODE.globalSolution_add _ _ _ _ _

@[simp] theorem intrinsicFlow_inv (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q : ℝ × ℝ) (s : ℝ) :
    intrinsicFlow ψ hψ (intrinsicFlow ψ hψ q s) (-s) = q := by
  rw [← intrinsicFlow_add,add_neg_cancel,intrinsicFlow_zero]

theorem intrinsicFlow_continuous (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) :
    Continuous (fun q : ℝ × (ℝ × ℝ) => intrinsicFlow ψ hψ q.2 q.1) :=
  ODE.continuous_globalSolution _ _

/-- The first coordinate is exactly the source characteristic time. -/
@[simp] theorem intrinsicFlow_fst (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q : ℝ × ℝ) (s : ℝ) :
    (intrinsicFlow ψ hψ q s).1 = q.1+s := by
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ => (intrinsicFlow ψ hψ q r).1-r) 0 t := by
    have hp : HasDerivAt (fun r : ℝ => (intrinsicFlow ψ hψ q r).1) 1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (intrinsicFlow_hasDerivAt ψ hψ q t)
    simpa only [Pi.sub_def,id,sub_self] using hp.sub (hasDerivAt_id t)
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  simp only [intrinsicFlow_zero,sub_zero] at he
  linarith

/-- Every genuine period of ψ is also a translation symmetry of its flow. -/
theorem intrinsicFlow_translate (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (c : ℝ × ℝ) (hc : ∀ q, ψ (q+c) = ψ q)
    (q : ℝ × ℝ) (s : ℝ) :
    intrinsicFlow ψ hψ (q+c) s = intrinsicFlow ψ hψ q s+c := by
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ => intrinsicFlow ψ hψ q r+c)
      (intrinsicField ψ (intrinsicFlow ψ hψ q t+c)) t := by
    simpa only [intrinsicField,hc] using (intrinsicFlow_hasDerivAt ψ hψ q t).add_const c
  have he := congrFun (ODE.eq_globalSolution (intrinsicField ψ)
    (intrinsicField_lipschitz hψ) hd) s
  simpa only [intrinsicFlow,ODE.globalSolution_zero] using he.symm

/-- The flow-coordinate chart used for the actual small graph tiles. -/
def intrinsicChart (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (q : ℝ × ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  intrinsicFlow ψ hψ (q.1,q.2+st.2) st.1

@[simp] theorem intrinsicChart_fst (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q st : ℝ × ℝ) :
    (intrinsicChart ψ hψ q st).1 = q.1+st.1 :=
  intrinsicFlow_fst ψ hψ _ _

/-- The chart is a global homeomorphism, with the actual backwards flow
as inverse. Thus its tile interiors cannot be manufactured by a chosen
noninvertible coordinate map. -/
def intrinsicChartHomeomorph (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q : ℝ × ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := intrinsicChart ψ hψ q
  invFun := fun w => (w.1-q.1,(intrinsicFlow ψ hψ w (q.1-w.1)).2-q.2)
  left_inv := by
    intro st
    have ht : q.1-(intrinsicChart ψ hψ q st).1 = -st.1 := by
      rw [intrinsicChart_fst];ring
    apply Prod.ext
    · simp only [intrinsicChart_fst,add_sub_cancel_left]
    · change (intrinsicFlow ψ hψ (intrinsicChart ψ hψ q st)
        (q.1-(intrinsicChart ψ hψ q st).1)).2-q.2 = st.2
      rw [ht]
      change (intrinsicFlow ψ hψ
        (intrinsicFlow ψ hψ (q.1,q.2+st.2) st.1) (-st.1)).2-q.2 = st.2
      rw [intrinsicFlow_inv]
      simp only [add_sub_cancel_left]
  right_inv := by
    intro w
    have he : (q.1,q.2+((intrinsicFlow ψ hψ w (q.1-w.1)).2-q.2)) =
        intrinsicFlow ψ hψ w (q.1-w.1) := by
      apply Prod.ext
      · rw [intrinsicFlow_fst];ring
      · ring
    change intrinsicFlow ψ hψ
      (q.1,q.2+((intrinsicFlow ψ hψ w (q.1-w.1)).2-q.2)) (w.1-q.1) = w
    rw [he,← intrinsicFlow_add]
    have ht : q.1-w.1+(w.1-q.1) = 0 := by ring
    rw [ht,intrinsicFlow_zero]
  continuous_toFun := by
    exact (intrinsicFlow_continuous ψ hψ).comp
      (continuous_fst.prodMk (continuous_const.prodMk (continuous_const.add continuous_snd)))
  continuous_invFun := by
    exact (continuous_fst.sub continuous_const).prodMk
      (((intrinsicFlow_continuous ψ hψ).comp
        ((continuous_const.sub continuous_fst).prodMk continuous_id)).snd.sub continuous_const)

#print axioms intrinsicFlow_hasDerivAt
#print axioms intrinsicFlow_fst
#print axioms intrinsicFlow_translate
#print axioms intrinsicChartHomeomorph

end
end RicciVerification.L1Endpoint
