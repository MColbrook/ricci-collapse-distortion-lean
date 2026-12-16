module

public import RicciVerification.L1MinimizerExteriorDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Genuine first-bad-scale selection for arbitrary finite source H5
cuts. All four discrete regularity inequalities are explicit actual word-
ball volume/edge statements. Every cut satisfies them at sufficiently
small absolute scales. Every nonempty finite cut has a real first failure
of the lower volume inequality at some finite scale. No regularity,
maximal scale, corona or NY conclusion is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

lemma cut_distance_norm_le_one {G : Type*} [DecidableEq G] (A : Finset G) (x y : G) :
    ‖cutIndicator A y-cutIndicator A x‖ ≤ 1 := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> norm_num [cutIndicator,hx,hy]

/-- Actual local edge energy is bounded by the true volume/degree count,
with no assumption on the cut, its support or the ball center. -/
theorem local_cut_energy_volume_upper (A : Finset (Point 2)) (a : Point 2)
    {R : ℕ} (hR : 1 ≤ R) :
    leftHorizontalEnergy (cutIndicator A) a R ≤ 1944*(R : ℝ)^6 := by
  have hCard : (wordBallCard 2 R : ℝ) ≤ 243*(R : ℝ)^6 := by
    have h := wordBallCard_upper_power 2 R hR
    norm_num at h
    exact_mod_cast h
  unfold leftHorizontalEnergy
  calc
    _ ≤ ∑ _x ∈ leftWordBall a R, ∑ _s : Letter 2, (1 : ℝ) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ => cut_distance_norm_le_one A x (x*s.value)
    _ = 8*(wordBallCard 2 R : ℝ) := by simp [show Fintype.card (Letter 2)=8 by decide];ring
    _ ≤ _ := by linarith

/-- A genuine crossing edge contributes one actual unit at every radius,
including zero, because its starting point belongs to its centered ball. -/
theorem crossing_local_cut_energy_one_le (A : Finset (Point 2)) (a : Point 2) (s : Letter 2)
    (ha : a ∈ A) (has : a*s.value ∉ A) (R : ℕ) :
    1 ≤ leftHorizontalEnergy (cutIndicator A) a R := by
  have hA : a ∈ leftWordBall a R := (mem_leftWordBall a a).mpr
    (by simpa only [inv_mul_cancel] using one_mem_wordBall 2 R)
  have hDiff : ‖cutIndicator A (a*s.value)-cutIndicator A a‖=1 := by simp [cutIndicator,ha,has]
  have hLetter : ‖cutIndicator A (a*s.value)-cutIndicator A a‖ ≤
      ∑ t : Letter 2, ‖cutIndicator A (a*t.value)-cutIndicator A a‖ :=
    Finset.single_le_sum (f := fun t : Letter 2 => ‖cutIndicator A (a*t.value)-cutIndicator A a‖)
      (fun t _ => norm_nonneg _) (Finset.mem_univ s)
  have hOuter : (∑ t : Letter 2, ‖cutIndicator A (a*t.value)-cutIndicator A a‖) ≤
      leftHorizontalEnergy (cutIndicator A) a R :=
    Finset.single_le_sum (f := fun x : Point 2 => ∑ t : Letter 2, ‖cutIndicator A (x*t.value)-cutIndicator A x‖)
      (fun x _ => Finset.sum_nonneg fun t _ => norm_nonneg _) hA
  rw [hDiff] at hLetter
  exact hLetter.trans hOuter

/-- Explicit actual source discrete regularity through a finite integer
scale. The volume coefficient B^6 and surface coefficient B^5 preserve
the critical dimension relation needed by the first-bad-scale argument. -/
def SourceRegularThrough (A : Finset (Point 2)) (B R : ℕ) : Prop :=
  (∀ a ∈ A, ∀ r : ℕ, 1 ≤ r → r ≤ R → r^6 ≤ B^6*localCutVolume A a r) ∧
  (∀ a ∉ A, ∀ r : ℕ, 1 ≤ r → r ≤ R → r^6 ≤ B^6*localOutsideVolume A a r) ∧
  (∀ a : Point 2, ∀ r : ℕ, 1 ≤ r → r ≤ R →
    leftHorizontalEnergy (cutIndicator A) a r ≤ (B : ℝ)^5*(r : ℝ)^5) ∧
  (∀ (a : Point 2) (s : Letter 2), a ∈ A → a*s.value ∉ A →
    ∀ r : ℕ, 1 ≤ r → r ≤ R → (r : ℝ)^5 ≤ (B : ℝ)^5*leftHorizontalEnergy (cutIndicator A) a r)

lemma sourceRegularThrough_mono {A : Finset (Point 2)} {B R S : ℕ}
    (h : SourceRegularThrough A B R) (hSR : S ≤ R) : SourceRegularThrough A B S := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha r hr hrS;exact h.1 a ha r hr (hrS.trans hSR)
  · intro a ha r hr hrS;exact h.2.1 a ha r hr (hrS.trans hSR)
  · intro a r hr hrS;exact h.2.2.1 a r hr (hrS.trans hSR)
  · intro a s ha has r hr hrS;exact h.2.2.2 a s ha has r hr (hrS.trans hSR)

/-- EVERY finite cut is genuinely discretely regular through scale B,
for every integer B>=8, with the explicit actual inequalities above. -/
theorem source_cut_regular_small_scales (A : Finset (Point 2)) {B : ℕ} (hB : 8 ≤ B) :
    SourceRegularThrough A B B := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha r hr hrB
    have hv : 1 ≤ localCutVolume A a r := (localCutVolume_zero_pos A ha).trans
      (localCutVolume_monotone A a (Nat.zero_le r))
    exact (Nat.pow_le_pow_left hrB 6).trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (B^6) hv)
  · intro a ha r hr hrB
    have hv : 1 ≤ localOutsideVolume A a r := (localOutsideVolume_zero_pos A ha).trans
      (localOutsideVolume_monotone A a (Nat.zero_le r))
    exact (Nat.pow_le_pow_left hrB 6).trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (B^6) hv)
  · intro a r hr hrB
    have hB4 : 1944 ≤ B^4 := (show 1944 ≤ 8^4 by decide).trans (Nat.pow_le_pow_left hB 4)
    have hCoefNat : 1944*r ≤ B^5 := by
      calc
        _ ≤ 1944*B := Nat.mul_le_mul_left _ hrB
        _ ≤ B^4*B := Nat.mul_le_mul_right _ hB4
        _ = _ := by ring
    have hCoef : 1944*(r : ℝ) ≤ (B : ℝ)^5 := by exact_mod_cast hCoefNat
    calc
      _ ≤ 1944*(r : ℝ)^6 := local_cut_energy_volume_upper A a hr
      _ = (1944*(r : ℝ))*(r : ℝ)^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoef (pow_nonneg (Nat.cast_nonneg _) _)
  · intro a s ha has r hr hrB
    have hE := crossing_local_cut_energy_one_le A a s ha has r
    have hPow : (r : ℝ)^5 ≤ (B : ℝ)^5 := by exact_mod_cast Nat.pow_le_pow_left hrB 5
    calc
      _ ≤ (B : ℝ)^5 := hPow
      _ = (B : ℝ)^5*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (pow_nonneg (Nat.cast_nonneg _) _)

/-- A real first bad scale is constructed for EVERY nonempty finite H5
cut. It is larger than B and all previous scales satisfy every explicit
regularity inequality. No first-failure or regularity premise is used. -/
theorem exists_source_first_bad_scale (A : Finset (Point 2)) (hA : A.Nonempty)
    {B : ℕ} (hB : 8 ≤ B) :
    ∃ R : ℕ, B<R ∧ SourceRegularThrough A B (R-1) ∧ ¬SourceRegularThrough A B R := by
  classical
  obtain ⟨a,ha⟩ := hA
  have hBad : ∃ R : ℕ, ¬SourceRegularThrough A B R := by
    let N := B^6*A.card+1
    refine ⟨N,?_⟩
    intro hReg
    have hN : 1 ≤ N := by dsimp [N];omega
    have hLow := hReg.1 a ha N hN le_rfl
    have hVol : localCutVolume A a N ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    have hMul := Nat.mul_le_mul_left (B^6) hVol
    have hPower : N ≤ N^6 := le_self_pow₀ hN (by decide)
    have hNUpper : N ≤ B^6*A.card := hPower.trans (hLow.trans hMul)
    dsimp [N] at hNUpper
    omega
  let R := Nat.find hBad
  have hFail : ¬SourceRegularThrough A B R := Nat.find_spec hBad
  have hR : B<R := by
    by_contra hn
    exact hFail (sourceRegularThrough_mono (source_cut_regular_small_scales A hB) (by omega))
  have hPrev : SourceRegularThrough A B (R-1) := by
    by_contra hn
    have hmin : R ≤ R-1 := Nat.find_min' hBad hn
    omega
  exact ⟨R,hR,hPrev,hFail⟩

#print axioms local_cut_energy_volume_upper
#print axioms crossing_local_cut_energy_one_le
#print axioms source_cut_regular_small_scales
#print axioms exists_source_first_bad_scale

end
end RicciVerification.L1Perimeter
