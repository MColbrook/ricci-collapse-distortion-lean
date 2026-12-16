module

public import RicciVerification.L1LocalGraphEstimate
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Absolute R^5 localized vertical-perimeter bound for actual integer
H5 intrinsic word graphs. The actual finite ell2 norm, integer vertical
boundary count, exact source word balls and already proved cutoff are
used. This closes the radius scaling of the discrete graph ingredient.
It is not a uniform perimeter theorem for arbitrary finite cuts and
contains no assumed corona decomposition or literature theorem. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice RicciVerification.HilbertVertical

def graphVerticalVector (f : Point 1 → ℤ → ℤ) (S : Finset (Point 1 × ℤ)) (K : ℕ) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k => graphVerticalPerimeter f S ((k.val+1 : ℕ) : ℤ) /
    ((k.val+1 : ℕ) : ℝ)

theorem graphVerticalVector_norm_sq (f : Point 1 → ℤ → ℤ)
    (S : Finset (Point 1 × ℤ)) (K : ℕ) :
    ‖graphVerticalVector f S K‖^2 =
      ∑ k ∈ Finset.Ioc 0 K, (graphVerticalPerimeter f S (k : ℤ))^2 / (k : ℝ)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [graphVerticalVector,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,div_pow]
  let u (k : ℕ) : ℝ := (graphVerticalPerimeter f S (k : ℤ))^2 / (k : ℝ)^2
  change (∑ k : Fin K, u (k.val+1)) = ∑ k ∈ Finset.Ioc 0 K, u k
  rw [←Finset.sum_range (fun k => u (k+1))]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_Ioc_succ_top (Nat.zero_le K)]

def graphPerimeterConstant : ℝ := 384*27*21^2*3

theorem graphPerimeterConstant_pos : 0 < graphPerimeterConstant := by
  norm_num [graphPerimeterConstant]

/-- True localized integer H5 graph bound with one explicit absolute
constant before every radius, graph and slope. This has the correct R^5
homogeneous boundary scaling; no arbitrary-cut NY conclusion follows
until the separate corona/packing reduction is proved. -/
theorem intrinsic_word_graph_perimeter_bound {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam : lam < 1) {f : Point 1 → ℤ → ℤ}
    (hf : HasWordIntrinsicSlope lam f) {R : ℕ} (hR : 1 ≤ R) :
    ‖graphVerticalVector f ((ballFinset 1 R).product
        (Finset.Icc (-(R : ℤ)) (R : ℤ))) (R^2)‖ ≤
      graphPerimeterConstant * (R : ℝ)^5 * (lam/(1-lam)) := by
  let I : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let L : ℝ := lam/(1-lam)
  have hL : 0 ≤ L := div_nonneg hlam0 (sub_pos.mpr hlam).le
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hA : (wordBallCard 1 R : ℝ) ≤ 27*(R : ℝ)^4 := by
    have hb := wordBallCard_upper_power 1 R hR
    norm_num at hb
    exact_mod_cast hb
  have hB : (wordBallCard 1 (21*R) : ℝ) ≤ 27*(21*(R : ℝ))^4 := by
    have hb := wordBallCard_upper_power 1 (21*R) (by omega)
    norm_num at hb
    exact_mod_cast hb
  have hI : (I.card : ℝ) ≤ 3*(R : ℝ) := by
    have hRZ : (1 : ℤ) ≤ R := by exact_mod_cast hR
    have hc := Int.card_Icc_of_le (-(R : ℤ)) (R : ℤ) (by omega)
    have hb : (I.card : ℤ) ≤ 3*(R : ℤ) := by
      dsimp [I]
      rw [hc]
      omega
    exact_mod_cast hb
  have hsq := intrinsic_word_graph_vertical_bound hlam0 hlam hf I hR
  have hnum :
      147456 * (wordBallCard 1 R : ℝ) * (wordBallCard 1 (21*R) : ℝ) * (I.card : ℝ)^2 * L^2 ≤
        (graphPerimeterConstant*(R : ℝ)^5*L)^2 := by
    calc
      _ ≤ 147456 * (27*(R : ℝ)^4) * (27*(21*(R : ℝ))^4) * (3*(R : ℝ))^2 * L^2 := by
        gcongr
      _ = _ := by unfold graphPerimeterConstant;ring
  have hn :
      ‖graphVerticalVector f ((ballFinset 1 R).product I) (R^2)‖^2 ≤
        (graphPerimeterConstant*(R : ℝ)^5*L)^2 := by
    rw [graphVerticalVector_norm_sq]
    exact hsq.trans hnum
  have hbound0 : 0 ≤ graphPerimeterConstant*(R : ℝ)^5*L := by
    have := graphPerimeterConstant_pos
    positivity
  change ‖graphVerticalVector f ((ballFinset 1 R).product I) (R^2)‖ ≤ _
  change ‖graphVerticalVector f ((ballFinset 1 R).product I) (R^2)‖ ≤
    graphPerimeterConstant*(R : ℝ)^5*L
  nlinarith only [hn,hbound0,norm_nonneg (graphVerticalVector f ((ballFinset 1 R).product I) (R^2))]

#print axioms graphVerticalVector_norm_sq
#print axioms intrinsic_word_graph_perimeter_bound

end
end RicciVerification.L1Perimeter
