module

public import RicciVerification.LatticePaths

/-! The concrete first-Heisenberg subgroup in any source Heisenberg
lattice. This preserves the source signed word balls and central elements.
It transfers the Γ₁ analytic obstruction to both source dimensions without
assuming any invariance of the ambient Riemannian metric. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace RicciVerification.Lattice
noncomputable section

lemma line_single_pairing {m : ℕ} (j : Fin m) (a b : ℤ) :
    (∑ i, Pi.single j a i * Pi.single j b i) = a * b := by
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_apply, Ne.symm hij, hij]
  · simp

/-- Actual source coordinates: x_j=x_0, y_j=y_0, with z unchanged. -/
def lineEmbedding {m : ℕ} (j : Fin m) : Point 1 →* Point m where
  toFun h := ⟨Pi.single j (h.x 0), Pi.single j (h.y 0), h.z⟩
  map_one' := by
    apply Point.ext
    · funext i; simp
    · funext i; simp
    · simp
  map_mul' h k := by
    apply Point.ext
    · funext i
      by_cases hi : i = j <;> simp [Pi.single_apply, hi]
    · funext i
      by_cases hi : i = j <;> simp [Pi.single_apply, hi]
    · simp [line_single_pairing]

@[simp] theorem lineEmbedding_x {m : ℕ} (j : Fin m) (h : Point 1) (i : Fin m) :
    (lineEmbedding j h).x i = (Pi.single j (h.x 0) : Fin m → ℤ) i := rfl
@[simp] theorem lineEmbedding_y {m : ℕ} (j : Fin m) (h : Point 1) (i : Fin m) :
    (lineEmbedding j h).y i = (Pi.single j (h.y 0) : Fin m → ℤ) i := rfl
@[simp] theorem lineEmbedding_z {m : ℕ} (j : Fin m) (h : Point 1) :
    (lineEmbedding j h).z = h.z := rfl

lemma lineEmbedding_injective {m : ℕ} (j : Fin m) : Function.Injective (lineEmbedding j) := by
  intro h k he
  apply Point.ext
  · funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    have ht := congrArg (fun g : Point m => g.x j) he
    simpa using ht
  · funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    have ht := congrArg (fun g : Point m => g.y j) he
    simpa using ht
  · exact congrArg (fun g : Point m => g.z) he

def lineLetter {m : ℕ} (j : Fin m) : Letter 1 → Letter m
  | .xPos _ => .xPos j
  | .xNeg _ => .xNeg j
  | .yPos _ => .yPos j
  | .yNeg _ => .yNeg j

@[simp] lemma lineEmbedding_letter {m : ℕ} (j : Fin m) (s : Letter 1) :
    lineEmbedding j s.value = (lineLetter j s).value := by
  cases s with
  | xPos i =>
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    apply Point.ext <;> simp [lineEmbedding, lineLetter, Letter.value]
  | xNeg i =>
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    apply Point.ext <;> simp [lineEmbedding, lineLetter, Letter.value]
  | yPos i =>
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    apply Point.ext <;> simp [lineEmbedding, lineLetter, Letter.value]
  | yNeg i =>
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    apply Point.ext <;> simp [lineEmbedding, lineLetter, Letter.value]

@[simp] lemma lineEmbedding_central {m : ℕ} (j : Fin m) (t : ℤ) :
    lineEmbedding j (central 1 t) = central m t := by
  apply Point.ext <;> simp [lineEmbedding, central]

lemma lineEmbedding_evaluate {m : ℕ} (j : Fin m) (w : List (Letter 1)) :
    lineEmbedding j (evaluate w) = evaluate (w.map (lineLetter j)) := by
  induction w with
  | nil => simp
  | cons s w ih => simp only [evaluate_cons, map_mul, lineEmbedding_letter,
      List.map_cons, ih]

lemma lineEmbedding_mem_wordBall {m R : ℕ} (j : Fin m) {h : Point 1}
    (hh : h ∈ wordBall 1 R) : lineEmbedding j h ∈ wordBall m R := by
  obtain ⟨w, hw, rfl⟩ := hh
  exact ⟨w.map (lineLetter j), by simpa using hw, (lineEmbedding_evaluate j w).symm⟩

#print axioms lineEmbedding
#print axioms lineEmbedding_injective
#print axioms lineEmbedding_mem_wordBall

end
end RicciVerification.Lattice
