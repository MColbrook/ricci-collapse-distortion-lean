module

public import RicciVerification.LatticeDefinitions
public import RicciVerification.LatticeDistance

/-! The proof-side bridge from independently exposed coordinate data to
the actual proved integer group and its ambient Riemannian distances. -/

@[expose] public section

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace RicciVerification.LatticeData

def toLattice {m : ℕ} (h : Point m) : Lattice.Point m := ⟨h.x, h.y, h.z⟩

def Letter.toLattice {m : ℕ} : Letter m → Lattice.Letter m
  | .xPos j => .xPos j
  | .xNeg j => .xNeg j
  | .yPos j => .yPos j
  | .yNeg j => .yNeg j

theorem toLattice_multiply {m : ℕ} (h k : Point m) :
    toLattice (multiply h k) = toLattice h * toLattice k := rfl

theorem toLattice_inverse {m : ℕ} (h : Point m) :
    toLattice (inverse h) = (toLattice h)⁻¹ := rfl

theorem toLattice_letterValue {m : ℕ} (s : Letter m) :
    toLattice s.value = s.toLattice.value := by
  cases s <;> rfl

theorem toLattice_evaluate {m : ℕ} (w : List (Letter m)) :
    toLattice (evaluate w) = Lattice.evaluate (w.map Letter.toLattice) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [evaluate, List.map_cons, Lattice.evaluate_cons,
      toLattice_multiply, toLattice_letterValue, ih]

theorem toLattice_mem_wordBall {m n : ℕ} {h : Point m} (hh : h ∈ wordBall m n) :
    toLattice h ∈ Lattice.wordBall m n := by
  obtain ⟨w, hw, he⟩ := hh
  refine ⟨w.map Letter.toLattice, by simpa using hw, ?_⟩
  rw [← toLattice_evaluate, he]

noncomputable section

theorem sourceA_eq (n : ℕ) : sourceA n = Lattice.sourceA n := rfl

theorem profile_eq {m : ℕ} (n : ℕ) (h : Point m) :
    profile n h = Lattice.horizontalSize (Lattice.realify (toLattice h)) +
      Lattice.sourceEpsilon n * Real.sqrt |((toLattice h).z : ℝ)| := rfl

theorem dilatedPoint_eq (p : ℕ) {m : ℕ} (n : ℕ) (h : Point m) :
    dilatedPoint p n h = Cartesian.Orbit.point (Lattice.dilated n (toLattice h)) := rfl

/-- Full uniform pair-distance comparison using only the independently
exposed source data in its statement. -/
theorem source_lemma_3_2 {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (hn : 2 ≤ n) {h k : Point m} (hh : h ∈ wordBall m n) (hk : k ∈ wordBall m n) :
    profile n (multiply (inverse h) k) / 30000 ≤
      (@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
        (dilatedPoint p n h) (dilatedPoint p n k)) / sourceA n ∧
    (@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
        (dilatedPoint p n h) (dilatedPoint p n k)) / sourceA n ≤
      8 * profile n (multiply (inverse h) k) := by
  simpa only [profile_eq, toLattice_multiply, toLattice_inverse, dilatedPoint_eq, sourceA_eq]
    using Lattice.source_lemma_3_2_pair (p := p) (m := m) (n := n)
      (h := toLattice h) (k := toLattice k) hp hm hn
      (toLattice_mem_wordBall hh) (toLattice_mem_wordBall hk)

end
end RicciVerification.LatticeData
