module

public import RicciVerification.LatticeStatement
public import RicciVerification.HilbertVerticalHilbert

/-! Statement-side coordinate transport for the proved appendix Hilbert
inequality. No group instance or proof-side distance is needed in the
exposed coordinate statement. -/

@[expose] public section

open scoped BigOperators

namespace RicciVerification.LatticeData
noncomputable section

def pointEquiv (m : ℕ) : Point m ≃ Lattice.Point m where
  toFun := toLattice
  invFun q := ⟨q.x, q.y, q.z⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem pointEquiv_apply {m : ℕ} (q : Point m) :
    pointEquiv m q = toLattice q := rfl

def transfer {H : Type*} [Zero H] {m : ℕ} (f : Point m →₀ H) : Lattice.Point m →₀ H :=
  Finsupp.equivMapDomain (pointEquiv m) f

@[simp] theorem transfer_apply {H : Type*} [Zero H] {m : ℕ}
    (f : Point m →₀ H) (q : Point m) : transfer f (toLattice q) = f q := by
  change f ((pointEquiv m).symm (pointEquiv m q)) = f q
  rw [Equiv.symm_apply_apply]

theorem squaredTranslationEnergy_transfer {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    (f : Point m →₀ H) (r : Point m) :
    (∑' q : Lattice.Point m, ‖transfer f (q * toLattice r) - transfer f q‖^2) =
      ∑' q : Point m, ‖f (multiply q r) - f q‖^2 := by
  have h := (pointEquiv m).tsum_eq
    (fun q : Lattice.Point m => ‖transfer f (q * toLattice r) - transfer f q‖^2)
  simpa only [pointEquiv_apply, ← toLattice_multiply, transfer_apply] using h.symm

theorem source_hilbert_vertical_inequality {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (f : Point m →₀ H) (j : Fin m) :
    Summable (fun k : ℕ =>
      (∑' q : Point m,
        ‖f (multiply q ⟨0, 0, ((k + 1 : ℕ) : ℤ)⟩) - f q‖^2) /
          ((k + 1 : ℕ) : ℝ)^2) ∧
    (∑' k : ℕ,
      (∑' q : Point m,
        ‖f (multiply q ⟨0, 0, ((k + 1 : ℕ) : ℤ)⟩) - f q‖^2) /
          ((k + 1 : ℕ) : ℝ)^2) ≤
      4608 * ((∑' q : Point m, ‖f (multiply q (Letter.xPos j).value) - f q‖^2) +
        (∑' q : Point m, ‖f (multiply q (Letter.yPos j).value) - f q‖^2)) := by
  have hz (k : ℕ) : (HilbertVertical.Z m 1)^(k + 1) =
      toLattice (⟨0, 0, ((k + 1 : ℕ) : ℤ)⟩ : Point m) := by
    rw [HilbertVertical.Z_pow, mul_one]
    rfl
  have hx : HilbertVertical.X j 1 = toLattice (Letter.xPos j).value := rfl
  have hy : HilbertVertical.Y j 1 = toLattice (Letter.yPos j).value := rfl
  simpa only [hz, hx, hy, squaredTranslationEnergy_transfer] using
    HilbertVertical.source_hilbert_vertical_inequality (transfer f) j

/-- Coordinate form for real or complex Hilbert targets of arbitrary dimension. -/
theorem source_rclike_hilbert_vertical_inequality {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {m : ℕ}
    (f : Point m →₀ H) (j : Fin m) :
    Summable (fun k : ℕ =>
      (∑' q : Point m,
        ‖f (multiply q ⟨0, 0, ((k + 1 : ℕ) : ℤ)⟩) - f q‖^2) /
          ((k + 1 : ℕ) : ℝ)^2) ∧
    (∑' k : ℕ,
      (∑' q : Point m,
        ‖f (multiply q ⟨0, 0, ((k + 1 : ℕ) : ℤ)⟩) - f q‖^2) /
          ((k + 1 : ℕ) : ℝ)^2) ≤
      4608 * ((∑' q : Point m, ‖f (multiply q (Letter.xPos j).value) - f q‖^2) +
        (∑' q : Point m, ‖f (multiply q (Letter.yPos j).value) - f q‖^2)) := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  exact source_hilbert_vertical_inequality f j

end
end RicciVerification.LatticeData
