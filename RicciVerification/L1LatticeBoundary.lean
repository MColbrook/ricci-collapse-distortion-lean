module

public import RicciVerification.L1DiscreteCoarea
public import RicciVerification.LatticePaths
public import TauCeti.GroupTheory.Amenable.LevelSet
public import TauCeti.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Tactic.Linarith

/-! Actual finite-cut translation boundaries on the source integer
Heisenberg groups. Generic boundary triangle/inverse facts and common
finite coarea are reused from the pinned Tau Ceti amenability proofs
(Apache-2.0; Tau Ceti contributors). The opposite action is the genuine
right action, so all source displacements are h*g. The proved central
bound here is a single-scale word bound only; it is not the uniform
weighted all-scale NY theorem. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section

section Boundary
variable {G : Type*} [Group G] [DecidableEq G]

def rightBoundaryCard (A : Finset G) (g : G) : ℕ :=
  ((MulOpposite.op g • A) ∆ A).card

@[simp] theorem rightBoundaryCard_one (A : Finset G) : rightBoundaryCard A 1 = 0 := by
  simp [rightBoundaryCard]

@[simp] theorem rightBoundaryCard_inv (A : Finset G) (g : G) :
    rightBoundaryCard A g⁻¹ = rightBoundaryCard A g := by
  simpa only [rightBoundaryCard,←MulOpposite.op_inv] using
    Finset.card_inv_smul_finset_symmDiff (MulOpposite.op g) A

theorem rightBoundaryCard_mul_le (A : Finset G) (g h : G) :
    rightBoundaryCard A (g*h) ≤ rightBoundaryCard A g+rightBoundaryCard A h := by
  simpa only [rightBoundaryCard,←MulOpposite.op_mul,Nat.add_comm] using
    Finset.card_mul_smul_finset_symmDiff_le (MulOpposite.op h) (MulOpposite.op g) A

/-- Exact source-oriented scalar cut distance equals the cardinality of
the actual translated symmetric difference. The inverse in the point
preimage is discharged by actual boundary inverse invariance. -/
theorem right_cut_distance_eq_boundary (A : Finset G) (g : G) :
    (∑' x : G, |cutIndicator A (x*g)-cutIndicator A x|) = (rightBoundaryCard A g : ℝ) := by
  classical
  let B := (MulOpposite.op (g⁻¹) • A) ∆ A
  have hmem (x : G) : x ∈ MulOpposite.op (g⁻¹) • A ↔ x*g ∈ A := by
    simp only [Finset.mem_smul_finset,smul_eq_iff_eq_inv_smul,exists_eq_right]
    simp
  have hmem' (x : G) : x ∈ (MulOpposite.op g)⁻¹ • A ↔ x*g ∈ A := by
    simpa only [MulOpposite.op_inv] using hmem x
  have hind (x : G) : |cutIndicator A (x*g)-cutIndicator A x| =
      if x ∈ B then (1 : ℝ) else 0 := by
    by_cases h₁ : x*g ∈ A <;> by_cases h₂ : x ∈ A <;>
      simp [B,cutIndicator,Finset.mem_symmDiff,hmem,hmem',h₁,h₂]
  rw [tsum_eq_sum (s := B) (fun x hx => by rw [hind,ite_eq_right hx])]
  calc
    (∑ x ∈ B, |cutIndicator A (x*g)-cutIndicator A x|) = ∑ _x ∈ B, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hind,ite_eq_left hx]
    _ = (B.card : ℝ) := by simp
    _ = _ := by
      change (rightBoundaryCard A (g⁻¹) : ℝ) = _
      rw [rightBoundaryCard_inv]

/-- Common finite coarea for every actual right translation. The same
nonnegative coefficients work for all group elements and all scales. -/
theorem nonnegative_right_group_coarea {p : G → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hfin : p.HasFiniteSupport) :
    ∃ (w : ℝ →₀ ℝ) (A : ℝ → Finset G), (∀ t, 0 ≤ w t) ∧
      ∀ g : G, (∑' x : G, |p (x*g)-p x|) =
        w.sum (fun t c => c * (rightBoundaryCard (A t) g : ℝ)) := by
  obtain ⟨w,hw,_,_,he⟩ :=
    TauCeti.exists_finsupp_layerCake (G := Gᵐᵒᵖ) (X := G) hp hfin
  let A (t : ℝ) := hfin.toFinset.filter (fun x => t < p x)
  refine ⟨w,A,hw,?_⟩
  intro g
  have hb := he (MulOpposite.op (g⁻¹))
  simp only [MulOpposite.smul_eq_mul_unop,MulOpposite.unop_inv,MulOpposite.unop_op,inv_inv] at hb
  change (∑' x : G, |p (x*g)-p x|) =
    w.sum (fun t c => c * (rightBoundaryCard (A t) (g⁻¹) : ℝ)) at hb
  simpa only [rightBoundaryCard_inv] using hb

end Boundary

section Lattice
open RicciVerification.Lattice

def horizontalBoundaryCard {m : ℕ} (A : Finset (Point m)) : ℕ :=
  ∑ s : Letter m, rightBoundaryCard A s.value

lemma generator_boundary_le {m : ℕ} (A : Finset (Point m)) (s : Letter m) :
    rightBoundaryCard A s.value ≤ horizontalBoundaryCard A := by
  change rightBoundaryCard A s.value ≤ ∑ q : Letter m, rightBoundaryCard A q.value
  exact Finset.single_le_sum (f := fun q : Letter m => rightBoundaryCard A q.value)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

/-- Actual word telescoping for finite-cut boundary cardinalities. -/
theorem rightBoundaryCard_evaluate_le {m : ℕ} (A : Finset (Point m)) (w : List (Letter m)) :
    rightBoundaryCard A (evaluate w) ≤ w.length*horizontalBoundaryCard A := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [evaluate_cons]
    have hb := rightBoundaryCard_mul_le A s.value (evaluate w)
    have hs := generator_boundary_le A s
    simp only [List.length_cons,Nat.add_mul,one_mul]
    omega

theorem rightBoundaryCard_wordBall_le {m R : ℕ} (A : Finset (Point m))
    {g : Point m} (hg : g ∈ wordBall m R) :
    rightBoundaryCard A g ≤ R*horizontalBoundaryCard A := by
  obtain ⟨w,hw,rfl⟩ := hg
  exact (rightBoundaryCard_evaluate_le A w).trans (Nat.mul_le_mul_right _ hw)

/-- Genuine single-scale vertical cut control from the source square and
remainder commutator word. It holds in every positive Heisenberg rank,
including m=1, and therefore does not imply the special m=2 NY endpoint. -/
theorem central_boundary_le_word {m : ℕ} (j : Fin m) (A : Finset (Point m))
    (t R : ℕ) (ht : t ≤ R^2) :
    rightBoundaryCard A (central m (t : ℤ)) ≤ (8*R+2)*horizontalBoundaryCard A :=
  rightBoundaryCard_wordBall_le A (central_nat_mem_wordBall j t R ht)

#print axioms right_cut_distance_eq_boundary
#print axioms nonnegative_right_group_coarea
#print axioms rightBoundaryCard_evaluate_le
#print axioms central_boundary_le_word

end Lattice
end
end RicciVerification.L1Perimeter
