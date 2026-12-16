module

public import RicciVerification.GrushinBendAlgebra

/-! Actual entry/exit normal progress of the original bilinear reference.
The constants retain the full original transverse range[-3,3] and closed
height interval[0,7]. No projection onto a physical endface is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

private theorem min_half_height {s : ℝ} (hs0 : 0≤s) (hs : s≤7) : s/2≤min s (7/2) := by
  by_cases h : s≤7/2
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right (le_of_not_ge h)]
    linarith

/-- The incoming normal progress controls the complete source parameter. -/
theorem bendZ_entry_progress {a s : ℝ} (ha : a≤3) (hs0 : 0≤s) (hs1 : s≤7) :
    s≤14*bendZ a s := by
  have hm := min_half_height hs0 hs1
  have hC : (1/2 : ℝ)≤7/2-a := by linarith
  have h1 := mul_nonneg (show 0≤min s (7/2)-s/2 by linarith)
    (show 0≤7/2-a by linarith)
  have h2 := mul_nonneg hs0 (show 0≤(7/2-a)-1/2 by linarith)
  unfold bendZ
  nlinarith

 theorem bendY_complement (a s : ℝ) :
    7/2-bendY a s=(2/7)*min (7-s) (7/2)*(7/2-a) := by
  unfold bendY
  by_cases hs : s≤7/2
  · rw [max_eq_right (show s-7/2≤0 by linarith),min_eq_right (show (7/2 : ℝ)≤7-s by linarith)]
    ring
  · rw [max_eq_left (show 0≤s-7/2 by linarith),min_eq_left (show 7-s≤(7/2 : ℝ) by linarith)]
    ring

/-- The outgoing normal progress controls distance to the terminal parameter. -/
theorem bendY_exit_progress {a s : ℝ} (ha : a≤3) (hs0 : 0≤s) (hs1 : s≤7) :
    7-s≤14*(7/2-bendY a s) := by
  rw [bendY_complement]
  exact bendZ_entry_progress ha (by linarith) (by linarith)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.bendZ_entry_progress
#print axioms RicciVerification.Grushin.Wu.bendY_complement
#print axioms RicciVerification.Grushin.Wu.bendY_exit_progress
