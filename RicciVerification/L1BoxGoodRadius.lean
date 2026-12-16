module

public import RicciVerification.L1BoxRadius
public import RicciVerification.L1GoodRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Genuine volume-sensitive good radii for source coordinate boxes.
Radius telescoping of actual two-layer cut/exterior charges constructs a
real integer box in [R,2R] whose boundary charge is paid by the ACTUAL
corresponding volume in the radius3R box. No coarea, good-radius or
regularity conclusion is presumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

lemma sum_two_layer_charge_le {R : ℕ} (hR : 1 ≤ R) (u c : ℕ → ℕ) (hMono : Monotone u)
    (hc : ∀ r : ℕ, c (r+1) ≤ 8*(u (r+2)-u r)) :
    (∑ r ∈ Finset.Ico R (2*R), (c (r+1) : ℝ)) ≤ 16*(u (3*R) : ℝ) := by
  let v (r : ℕ) : ℝ := u r
  have hPoint (r : ℕ) : (c (r+1) : ℝ) ≤ 8*(v (r+2)-v r) := by
    have hb : (c (r+1) : ℝ) ≤ ((8*(u (r+2)-u r) : ℕ) : ℝ) := by exact_mod_cast hc r
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (hMono (show r ≤ r+2 by omega)),v] using hb
  have hb : v (2*R) ≤ v (3*R) := by dsimp [v];exact_mod_cast hMono (show 2*R ≤ 3*R by omega)
  have hb' : v (2*R+1) ≤ v (3*R) := by dsimp [v];exact_mod_cast hMono (show 2*R+1 ≤ 3*R by omega)
  have h0 : 0 ≤ v R := Nat.cast_nonneg _
  have h1 : 0 ≤ v (R+1) := Nat.cast_nonneg _
  calc
    _ ≤ ∑ r ∈ Finset.Ico R (2*R), 8*(v (r+2)-v r) := Finset.sum_le_sum fun r _ => hPoint r
    _ = 8*(v (2*R+1)+v (2*R)-v (R+1)-v R) := by
      rw [←Finset.mul_sum,sum_two_step_difference (by omega)]
    _ ≤ _ := by change _ ≤ 16*v (3*R);linarith

/-- Genuine finite pigeonhole selection from an actual telescoping
integer volume/charge sequence, with the exact positive radius range. -/
theorem exists_good_two_layer_charge_radius {R : ℕ} (hR : 1 ≤ R) (u c : ℕ → ℕ)
    (hMono : Monotone u) (hc : ∀ r : ℕ, c (r+1) ≤ 8*(u (r+2)-u r)) :
    ∃ r : ℕ, R ≤ r ∧ r ≤ 2*R ∧ (R : ℝ)*(c r : ℝ) ≤ 16*(u (3*R) : ℝ) := by
  have hI : (Finset.Ico R (2*R)).Nonempty := ⟨R,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨r,hr,hMin⟩ := (Finset.Ico R (2*R)).exists_min_image (fun r => c (r+1)) hI
  have hMinSum : (R : ℝ)*(c (r+1) : ℝ) ≤ ∑ t ∈ Finset.Ico R (2*R), (c (t+1) : ℝ) := by
    calc
      _ = ∑ _t ∈ Finset.Ico R (2*R), (c (r+1) : ℝ) := by simp [Nat.card_Ico,show 2*R-R=R by omega]
      _ ≤ _ := Finset.sum_le_sum fun t ht => by exact_mod_cast hMin t ht
  have hr0 := (Finset.mem_Ico.mp hr).1
  have hr1 := (Finset.mem_Ico.mp hr).2
  exact ⟨r+1,by omega,by omega,hMinSum.trans (sum_two_layer_charge_le hR u c hMono hc)⟩

/-- Every actual finite source cut has an ACTUAL integer box radius with
small interior-side crossing charge, in terms of its true cut volume. -/
theorem exists_box_low_interior_cross_radius (A : Finset (Point 2)) (a : Point 2)
    {R : ℕ} (hR : 1 ≤ R) :
    ∃ r : ℕ, R ≤ r ∧ r ≤ 2*R ∧
      (R : ℝ)*(horizontalRegionCrossCard A (a • integerBox 2 r) : ℝ) ≤
        16*(boxCutVolume A a (3*R) : ℝ) :=
  exists_good_two_layer_charge_radius hR (boxCutVolume A a)
    (fun r => horizontalRegionCrossCard A (a • integerBox 2 r))
    (boxCutVolume_monotone A a) (box_interior_cross_annulus_le A a)

/-- The analogous actual exterior-side radius uses only finite true box-
minus-cut volumes, including when the ambient complement is infinite. -/
theorem exists_box_low_exterior_cross_radius (A : Finset (Point 2)) (a : Point 2)
    {R : ℕ} (hR : 1 ≤ R) :
    ∃ r : ℕ, R ≤ r ∧ r ≤ 2*R ∧
      (R : ℝ)*(horizontalExteriorCrossCard A (a • integerBox 2 r) : ℝ) ≤
        16*(boxOutsideVolume A a (3*R) : ℝ) :=
  exists_good_two_layer_charge_radius hR (boxOutsideVolume A a)
    (fun r => horizontalExteriorCrossCard A (a • integerBox 2 r))
    (boxOutsideVolume_monotone A a) (box_exterior_cross_annulus_le A a)

#print axioms exists_good_two_layer_charge_radius
#print axioms exists_box_low_interior_cross_radius
#print axioms exists_box_low_exterior_cross_radius

end
end RicciVerification.L1Perimeter
