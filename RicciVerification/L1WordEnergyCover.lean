module

public import RicciVerification.L1CutTranslation
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! Genuine finite energy covering on actual source word balls. A
proved finite maximal net constructs a bounded cover; actual nonnegative
finite sums control all varying-edge energy, without assigning edges a
constant size. This is the scale-extension supplier, not a corona bound. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

/-- Canonical finite-cover counting with genuine nonnegative values and
no disjointness assumption. Multiplicities are retained on the RHS. -/
theorem finite_cover_nonnegative_sum {X I : Type*} [DecidableEq X] [DecidableEq I]
    (T : Finset X) (S : Finset I) (B : I → Finset X) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hCover : ∀ x ∈ T, ∃ i ∈ S, x ∈ B i) :
    (∑ x ∈ T, f x) ≤ ∑ i ∈ S, ∑ x ∈ B i, f x := by
  have hPoint (x : X) (hx : x ∈ T) : f x ≤ ∑ i ∈ S, if x ∈ B i then f x else 0 := by
    obtain ⟨i,hi,hxi⟩ := hCover x hx
    have h := Finset.single_le_sum (f := fun j => if x ∈ B j then f x else 0)
      (fun j hj => by split_ifs;exact hf x;exact le_rfl) hi
    simpa only [ite_eq_left hxi] using h
  calc
    _ ≤ ∑ x ∈ T, ∑ i ∈ S, if x ∈ B i then f x else 0 := Finset.sum_le_sum hPoint
    _ = ∑ i ∈ S, ∑ x ∈ T, if x ∈ B i then f x else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hSub : T.filter (fun x => x ∈ B i) ⊆ B i := fun x hx => (Finset.mem_filter.mp hx).2
      calc
        _ = ∑ x ∈ T.filter (fun x => x ∈ B i), f x := by rw [Finset.sum_filter]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun x _ _ => hf x)

lemma leftHorizontalEnergy_mono {m R S : ℕ} {E : Type*} [NormedAddCommGroup E]
    (F : Point m → E) (a : Point m) (hRS : R ≤ S) :
    leftHorizontalEnergy F a R ≤ leftHorizontalEnergy F a S := by
  rw [leftHorizontalEnergy_eq,leftHorizontalEnergy_eq]
  exact wordHorizontalEnergy_mono _ hRS

/-- A genuine uniformly bounded finite cover controls the actual source
energy on radius R by actual energy on radius R-1 balls. Every center,
map and real normed target is included, for both source ranks. -/
theorem exists_uniform_local_energy_cover {m R : ℕ} (hm : m=1 ∨ m=2) (hR : 3 ≤ R)
    {E : Type*} [NormedAddCommGroup E] (F : Point m → E) (a : Point m) :
    ∃ S : Finset (Point m), S.card ≤ ballRatioConstant ∧
      (∀ x ∈ leftWordBall a R, ∃ s ∈ S, x ∈ leftWordBall (a*s) (R-1)) ∧
      leftHorizontalEnergy F a R ≤ ∑ s ∈ S, leftHorizontalEnergy F (a*s) (R-1) := by
  let k := (R-1)/2
  have hk : 1 ≤ k := by dsimp [k];omega
  have hRk : R ≤ 20*k := by dsimp [k];omega
  have hkk : 2*k ≤ R-1 := by dsimp [k];omega
  obtain ⟨S,hS,hCard,hSep,hNet⟩ := exists_uniform_word_ball_net hm hk
  have hCover (x : Point m) (hx : x ∈ leftWordBall a R) :
      ∃ s ∈ S, x ∈ leftWordBall (a*s) (R-1) := by
    have hx0 := wordBall_mono hRk ((mem_leftWordBall a x).mp hx)
    obtain ⟨s,hs,hxs⟩ := hNet (a⁻¹*x) hx0
    refine ⟨s,hs,(mem_leftWordBall (a*s) x).mpr ?_⟩
    simpa only [mul_inv_rev,mul_assoc] using wordBall_mono hkk hxs
  refine ⟨S,hCard,hCover,?_⟩
  exact finite_cover_nonnegative_sum (leftWordBall a R) S
    (fun s => leftWordBall (a*s) (R-1))
    (fun x => ∑ t : Letter m, ‖F (x*t.value)-F x‖)
    (fun x => Finset.sum_nonneg fun t _ => norm_nonneg _) hCover

/-- Genuine one-step upper-energy extension through a constructed finite
cover. The local energy premise is only on smaller actual balls; no
regularity or packing conclusion is presumed. -/
theorem local_energy_one_step_upper {m R : ℕ} (hm : m=1 ∨ m=2) (hR : 3 ≤ R)
    {E : Type*} [NormedAddCommGroup E] (F : Point m → E) (a : Point m) {L : ℝ}
    (hL : 0 ≤ L) (hPrior : ∀ c : Point m, leftHorizontalEnergy F c (R-1) ≤ L) :
    leftHorizontalEnergy F a R ≤ (ballRatioConstant : ℝ)*L := by
  obtain ⟨S,hCard,hCover,hE⟩ := exists_uniform_local_energy_cover hm hR F a
  have hCardR : (S.card : ℝ) ≤ ballRatioConstant := by exact_mod_cast hCard
  calc
    _ ≤ ∑ s ∈ S, leftHorizontalEnergy F (a*s) (R-1) := hE
    _ ≤ ∑ _s ∈ S, L := Finset.sum_le_sum fun s _ => hPrior (a*s)
    _ = (S.card : ℝ)*L := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hCardR hL

#print axioms finite_cover_nonnegative_sum
#print axioms exists_uniform_local_energy_cover
#print axioms local_energy_one_step_upper

end
end RicciVerification.L1Perimeter
