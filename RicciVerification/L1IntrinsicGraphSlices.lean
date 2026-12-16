module

public import RicciVerification.L1HeisenbergGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Concrete intrinsic graph slope implies slice Lipschitz bounds on the
source integer H5 group. The hypothesis is stated using actual signed
horizontal words between actual graph points. The resulting constant is
lambda/(1-lambda). No perimeter or NY inequality is an input. This is a
discrete graph-slice lemma; no equivalence with a continuous Carnot metric
or a corona decomposition is asserted. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

def liftSliceLetter : Letter 1 → Letter 2
  | .xPos _ => .xPos 0
  | .xNeg _ => .xNeg 0
  | .yPos _ => .yPos 0
  | .yNeg _ => .yNeg 0

lemma slicePoint_letter (s : Letter 1) :
    slicePoint s.value 0 0 = (liftSliceLetter s).value := by
  cases s with
  | xPos j =>
    fin_cases j
    apply Point.ext
    · funext i;fin_cases i <;> simp [slicePoint,liftSliceLetter,Letter.value]
    · funext i;fin_cases i <;> simp [slicePoint,liftSliceLetter,Letter.value]
    · rfl
  | xNeg j =>
    fin_cases j
    apply Point.ext
    · funext i;fin_cases i <;> simp [slicePoint,liftSliceLetter,Letter.value]
    · funext i;fin_cases i <;> simp [slicePoint,liftSliceLetter,Letter.value]
    · rfl
  | yPos j =>
    fin_cases j
    apply Point.ext
    · funext i;fin_cases i <;> simp [slicePoint,liftSliceLetter,Letter.value]
    · funext i;fin_cases i <;> simp [slicePoint,liftSliceLetter,Letter.value]
    · rfl
  | yNeg j =>
    fin_cases j
    apply Point.ext
    · funext i;fin_cases i <;> simp [slicePoint,liftSliceLetter,Letter.value]
    · funext i;fin_cases i <;> simp [slicePoint,liftSliceLetter,Letter.value]
    · rfl

lemma slicePoint_mul_xAxis (h : Point 1) (y x t : ℤ) :
    slicePoint h y x * xAxis (1 : Fin 2) t = slicePoint h y (x+t) := by
  apply Point.ext
  · funext i;fin_cases i <;> simp [slicePoint,xAxis]
  · funext i;fin_cases i <;> simp [slicePoint,xAxis]
  · simp [slicePoint,xAxis]

lemma graph_relative_step (f : Point 1 → ℤ → ℤ) (h : Point 1) (y : ℤ) (s : Letter 1) :
    (slicePoint h y (f h y))⁻¹ * slicePoint (h*s.value) y (f (h*s.value) y) =
      (liftSliceLetter s).value * xAxis (1 : Fin 2) (f (h*s.value) y-f h y) := by
  have he : slicePoint (h*s.value) y (f (h*s.value) y) =
      (slicePoint h y (f h y) * slicePoint s.value 0 0) *
        xAxis (1 : Fin 2) (f (h*s.value) y-f h y) := by
    rw [slicePoint_mul_base,slicePoint_mul_xAxis]
    congr 1
    ring
  rw [he,slicePoint_letter]
  simp [mul_assoc]

/-- The actual graph-point slope condition, formulated with existing
source word balls and with no word-distance or perimeter assumption. -/
def HasWordIntrinsicSlope (lam : ℝ) (f : Point 1 → ℤ → ℤ) : Prop :=
  ∀ (h k : Point 1) (y v : ℤ) (R : ℕ),
    (slicePoint h y (f h y))⁻¹ * slicePoint k v (f k v) ∈ wordBall 2 R →
      |(f k v : ℝ)-f h y| ≤ lam * (R : ℝ)

/-- Actual extra-coordinate commutation provides a word of length
1+|height change| between the adjacent-slice graph points. -/
theorem graph_step_word_bound (f : Point 1 → ℤ → ℤ) (h : Point 1) (y : ℤ) (s : Letter 1) :
    (slicePoint h y (f h y))⁻¹ * slicePoint (h*s.value) y (f (h*s.value) y) ∈
      wordBall 2 (1+(f (h*s.value) y-f h y).natAbs) := by
  rw [graph_relative_step]
  apply mul_mem_wordBall
  · exact ⟨[liftSliceLetter s],by simp,by simp⟩
  · exact xAxis_mem_wordBall (1 : Fin 2) _

/-- The genuine slice edge bound has the exact dimension-free slope
factor. Every horizontal sign and both first-plane axes occur. -/
theorem intrinsic_slope_slice_edge_bound {lam : ℝ} (hlam : lam < 1)
    {f : Point 1 → ℤ → ℤ} (hf : HasWordIntrinsicSlope lam f)
    (h : Point 1) (y : ℤ) (s : Letter 1) :
    |(f (h*s.value) y : ℝ)-f h y| ≤ lam/(1-lam) := by
  have hb := hf h (h*s.value) y y _ (graph_step_word_bound f h y s)
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] at hb
  apply (le_div_iff₀ (sub_pos.mpr hlam)).mpr
  nlinarith only [hb]

#print axioms graph_relative_step
#print axioms graph_step_word_bound
#print axioms intrinsic_slope_slice_edge_bound

end
end RicciVerification.L1Perimeter
