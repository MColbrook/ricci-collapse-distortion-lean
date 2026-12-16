module

public import RicciVerification.L1GraphPerimeterPower
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Actual lattice epigraphs of arbitrary real-height graphs. Rounding
preserves every lattice epigraph membership exactly, and increases a real
slice edge bound by at most one. Thus the checked graph slicing extends
to real heights, without assuming integer-valued continuous graphs or
an unproved rounding/perimeter estimate. The remaining all-cut corona
construction is separate. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice RicciVerification.HilbertVertical

def roundedGraph (f : Point 1 → ℤ → ℝ) (h : Point 1) (y : ℤ) : ℤ := ⌊f h y⌋

def realHeightEpigraph (f : Point 1 → ℤ → ℝ) : Set (Point 2) :=
  {q | f (sliceBase q) (q.y 1) < (q.x 1 : ℝ)}

/-- Rounding is exact for every actual lattice graph cut point. -/
theorem realHeightEpigraph_eq_rounded (f : Point 1 → ℤ → ℝ) :
    realHeightEpigraph f=intrinsicEpigraph (roundedGraph f) := by
  ext q
  change f (sliceBase q) (q.y 1) < (q.x 1 : ℝ) ↔ ⌊f (sliceBase q) (q.y 1)⌋ < q.x 1
  exact Int.floor_lt.symm

/-- True real floor difference bound, proved from the canonical floor
sandwich. No execution oracle or rounding approximation is assumed. -/
theorem floor_difference_abs_le (a b : ℝ) : |(⌊a⌋ : ℝ)-(⌊b⌋ : ℝ)| ≤ |a-b|+1 := by
  have ha := Int.floor_le a
  have hb := Int.floor_le b
  have ha' := Int.lt_floor_add_one a
  have hb' := Int.lt_floor_add_one b
  rw [abs_le]
  constructor <;> linarith [le_abs_self (a-b),neg_abs_le (a-b)]

lemma roundedGraph_edge_bound (f : Point 1 → ℤ → ℝ) {L : ℝ}
    (h : Point 1) (y : ℤ) (s : Letter 1)
    (he : |f (h*s.value) y-f h y| ≤ L) :
    |(roundedGraph f (h*s.value) y : ℝ)-roundedGraph f h y| ≤ L+1 := by
  exact (floor_difference_abs_le _ _).trans (add_le_add he (le_refl 1))

/-- Exact absolute radius-power consequence of the actual finite graph
energy bound. This is elementary counting algebra; the energy hypothesis
is discharged by the graph-slice theorem in the final real-height result. -/
theorem graph_radius_five_of_local_energy (f : Point 1 → ℤ → ℤ) {R : ℕ} (hR : 1 ≤ R)
    {L : ℝ} (hL : 0 ≤ L)
    (henergy : (∑ k ∈ Finset.Ioc 0 (R^2),
      (graphVerticalPerimeter f ((ballFinset 1 R).product
        (Finset.Icc (-(R : ℤ)) (R : ℤ))) (k : ℤ))^2 / (k : ℝ)^2) ≤
      147456*(wordBallCard 1 R : ℝ)*(wordBallCard 1 (21*R) : ℝ)*
        ((Finset.Icc (-(R : ℤ)) (R : ℤ)).card : ℝ)^2*L^2) :
    ‖graphVerticalVector f ((ballFinset 1 R).product
        (Finset.Icc (-(R : ℤ)) (R : ℤ))) (R^2)‖ ≤ graphPerimeterConstant*(R : ℝ)^5*L := by
  let I : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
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
    have hb : (I.card : ℤ) ≤ 3*(R : ℤ) := by dsimp [I];rw [hc];omega
    exact_mod_cast hb
  have hnum :
      147456*(wordBallCard 1 R : ℝ)*(wordBallCard 1 (21*R) : ℝ)*(I.card : ℝ)^2*L^2 ≤
        (graphPerimeterConstant*(R : ℝ)^5*L)^2 := by
    calc
      _ ≤ 147456*(27*(R : ℝ)^4)*(27*(21*(R : ℝ))^4)*(3*(R : ℝ))^2*L^2 := by gcongr
      _ = _ := by unfold graphPerimeterConstant;ring
  have hn : ‖graphVerticalVector f ((ballFinset 1 R).product I) (R^2)‖^2 ≤
      (graphPerimeterConstant*(R : ℝ)^5*L)^2 := by
    rw [graphVerticalVector_norm_sq]
    exact henergy.trans hnum
  have hbound0 : 0 ≤ graphPerimeterConstant*(R : ℝ)^5*L := by
    have := graphPerimeterConstant_pos
    positivity
  change ‖graphVerticalVector f ((ballFinset 1 R).product I) (R^2)‖ ≤ _
  nlinarith only [hn,hbound0,norm_nonneg (graphVerticalVector f ((ballFinset 1 R).product I) (R^2))]

/-- Actual real-height graph lattice perimeter bound. The only graph
input is its actual real horizontal slice edge bound on the required
outer H3 ball. All rounding, cutoff and slice-energy estimates are proved. -/
theorem real_height_graph_perimeter_bound (f : Point 1 → ℤ → ℝ)
    {R : ℕ} (hR : 1 ≤ R) {L : ℝ} (hL : 0 ≤ L)
    (hedge : ∀ y ∈ (Finset.Icc (-(R : ℤ)) (R : ℤ)), ∀ (h : Point 1) (s : Letter 1),
      h ∈ wordBall 1 (21*R+1) → h*s.value ∈ wordBall 1 (21*R+1) →
        |f (h*s.value) y-f h y| ≤ L) :
    ‖graphVerticalVector (roundedGraph f) ((ballFinset 1 R).product
        (Finset.Icc (-(R : ℤ)) (R : ℤ))) (R^2)‖ ≤
      graphPerimeterConstant*(R : ℝ)^5*(L+1) := by
  apply graph_radius_five_of_local_energy _ hR (by linarith : 0 ≤ L+1)
  apply local_graph_vertical_slice_bound _ _ hR (by linarith : 0 ≤ L+1)
  intro y hy h s hh hhs
  exact roundedGraph_edge_bound f h y s (hedge y hy h s hh hhs)

#print axioms realHeightEpigraph_eq_rounded
#print axioms floor_difference_abs_le
#print axioms graph_radius_five_of_local_energy
#print axioms real_height_graph_perimeter_bound

end
end RicciVerification.L1Perimeter
