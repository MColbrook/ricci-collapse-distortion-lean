module

public import RicciVerification.SnowflakeNets
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity

/-! Genuine finite packing estimates from explicit half-ball covers.
No source-manifold doubling or Euclidean embedding is assumed. The proof
iterates finite covers and counts separated points in the covering balls. -/
@[expose] public section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Snowflake
noncomputable section
variable {X : Type*} [MetricSpace X]

/-- A ball of diameter at most the separation scale contains at most one
point of a separated finite set; openness gives the needed strict inequality. -/
theorem card_le_one_of_separated_ball (t : Finset X) (x : X) {ε R : ℝ}
    (hsep : (t : Set X).Pairwise (fun a b => ε ≤ dist a b))
    (hball : ∀ y ∈ t, dist y x < R) (hR : 2*R ≤ ε) : t.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra hab
  have hlow := hsep ha hb hab
  have hu : dist a b < R+R :=
    (dist_triangle a x b).trans_lt (add_lt_add (hball a ha)
      (by simpa only [dist_comm] using hball b hb))
  linarith

/-- Iterated actual half-ball covers give an explicit finite packing bound.
The separation is ε and the covering ball radius is at most ε*2^k/2. -/
theorem finite_packing_le {N : ℕ} (hcover : HasHalfBallCovers (X := X) N)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) (t : Finset X) (x : X) (R : ℝ)
    (hR : 0 < R) (hRadius : 2*R ≤ ε*(2 : ℝ)^k)
    (hsep : (t : Set X).Pairwise (fun a b => ε ≤ dist a b))
    (hball : ∀ y ∈ t, dist y x < R) : t.card ≤ N^k := by
  classical
  induction k generalizing t x R with
  | zero =>
      simpa only [pow_zero] using card_le_one_of_separated_ball t x hsep hball
        (by simpa only [pow_zero,mul_one] using hRadius)
  | succ k ih =>
      obtain ⟨centers,hcard,hcov⟩ := hcover x R hR
      let T : X → Finset X := fun c => t.filter (fun y => dist y c < R/2)
      have hRadius' : 2*(R/2) ≤ ε*(2 : ℝ)^k := by
        rw [pow_succ] at hRadius
        nlinarith
      have hsmall : ∀ c : X, (T c).card ≤ N^k := by
        intro c
        apply ih (T c) c (R/2) (by linarith) hRadius'
        · intro a ha b hb hab
          exact hsep (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
        · intro y hy
          exact (Finset.mem_filter.mp hy).2
      have hsubset : t ⊆ centers.biUnion T := by
        intro y hy
        obtain ⟨c,hc,hyc⟩ := hcov y (hball y hy)
        exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨hy,hyc⟩⟩
      calc
        t.card ≤ (centers.biUnion T).card := Finset.card_le_card hsubset
        _ ≤ ∑ c ∈ centers, (T c).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ centers, N^k := Finset.sum_le_sum (fun c _ => hsmall c)
        _ = centers.card*N^k := by simp
        _ ≤ N*N^k := Nat.mul_le_mul_right _ hcard
        _ = N^(k+1) := by rw [pow_succ,Nat.mul_comm]

end
end RicciVerification.Snowflake
