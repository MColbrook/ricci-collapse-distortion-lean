module

public import RicciVerification.L1SourceRunCharges
public import RicciVerification.L1CutRegularScales

/-! Actual horizontal run-endpoint counts are bounded by actual edge
energy in the same starting-point window, with coefficient one. This
is not a weighted run-length, vertical-profile or corona estimate.
Canonical finite sums and owned cut-energy suppliers retain their
pinned Mathlib/TauCeti author and Apache2 attribution. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

 theorem sourceLetter_projection_nonzero {m : ℕ} (s : Letter m) :
    s.value.x≠0 ∨ s.value.y≠0 := by
  cases s with
  | xPos j =>
    left;intro h
    have he := congrFun h j
    simpa [Letter.value] using he
  | xNeg j =>
    left;intro h
    have he := congrFun h j
    simpa [Letter.value] using he
  | yPos j =>
    right;intro h
    have he := congrFun h j
    simpa [Letter.value] using he
  | yNeg j =>
    right;intro h
    have he := congrFun h j
    simpa [Letter.value] using he

 theorem source_crossing_cut_norm {m : ℕ} (A : Finset (Point m)) (g x : Point m) :
    ‖cutIndicator A (x*g)-cutIndicator A x‖=if x∈orbitCrossings A g then (1 : ℝ) else 0 := by
  by_cases hx : x∈A <;> by_cases hy : x*g∈A <;>
    norm_num [cutIndicator,mem_orbitCrossings,hx,hy]

 theorem source_crossing_card_eq_energy {m : ℕ} (A : Finset (Point m))
    (g : Point m) (T : Finset (Point m)) :
    (((orbitCrossings A g)∩T).card : ℝ)=∑x∈T,‖cutIndicator A (x*g)-cutIndicator A x‖ := by
  simp_rw [source_crossing_cut_norm]
  rw [←Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter,Finset.inter_comm]

 def sourceAxisRunCharge {m : ℕ} (A T : Finset (Point m)) (J : Finset ℕ) : ℕ :=
    ∑s : Letter m,∑j∈J,localSourceRunCharge A s.value (sourceLetter_projection_nonzero s) T j

 theorem source_axis_run_energy_budget {m : ℕ} (A T : Finset (Point m)) (J : Finset ℕ) :
    (sourceAxisRunCharge A T J : ℝ)≤∑x∈T,∑s : Letter m,‖cutIndicator A (x*s.value)-cutIndicator A x‖ := by
  have hs (s : Letter m) :
      ((∑j∈J,localSourceRunCharge A s.value (sourceLetter_projection_nonzero s) T j) : ℝ)≤
        ∑x∈T,‖cutIndicator A (x*s.value)-cutIndicator A x‖ := by
    rw [←source_crossing_card_eq_energy]
    exact_mod_cast local_source_run_endpoint_budget A s.value (sourceLetter_projection_nonzero s) T J
  calc
    _ = ∑s : Letter m,((∑j∈J,localSourceRunCharge A s.value (sourceLetter_projection_nonzero s) T j) : ℝ) := by
      simp only [sourceAxisRunCharge,Nat.cast_sum]
    _ ≤ ∑s : Letter m,∑x∈T,‖cutIndicator A (x*s.value)-cutIndicator A x‖ :=
      Finset.sum_le_sum (fun s _ => hs s)
    _ = _ := Finset.sum_comm

 theorem source_regular_axis_run_budget {A : Finset (Point 2)} {B N R : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2) (hR : 1≤R) (hRN : R≤N) (J : Finset ℕ) :
    (sourceAxisRunCharge A (leftWordBall a R) J : ℝ)≤(B : ℝ)^5*(R : ℝ)^5 := by
  exact (source_axis_run_energy_budget A (leftWordBall a R) J).trans (hreg.2.2.1 a R hR hRN)

end
end RicciVerification.L1Perimeter

#print axioms RicciVerification.L1Perimeter.sourceLetter_projection_nonzero
#print axioms RicciVerification.L1Perimeter.source_crossing_cut_norm
#print axioms RicciVerification.L1Perimeter.source_crossing_card_eq_energy
#print axioms RicciVerification.L1Perimeter.sourceAxisRunCharge
#print axioms RicciVerification.L1Perimeter.source_axis_run_energy_budget
#print axioms RicciVerification.L1Perimeter.source_regular_axis_run_budget
