module

public import RicciVerification.L1CoarseAverage
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! Explicit finite quantization of actual cut-cell averages.
All means are constructed finite sums in [0,1]. A natural floor code has
n+1 possible values, including the endpoint one. Its error estimate
requires n>=1. No compactness or NY inequality is assumed or concluded.
Primary GPT-6 assembly reuses the owned finite-cell mean and pinned
Mathlib natural-floor, finite-type and real-order APIs with original
author/Apache2 attribution. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

def unitMeanCode (n : ℕ) (x : ℝ) (hx : 0≤x ∧ x≤1) : Fin (n+1) := by
  refine ⟨⌊(n : ℝ)*x⌋₊,?_⟩
  have hnx : (n : ℝ)*x≤(n : ℝ) := by nlinarith only [hx.2,(Nat.cast_nonneg n : (0 : ℝ)≤(n : ℝ))]
  have hf : ⌊(n : ℝ)*x⌋₊≤n := Nat.floor_le_of_le hnx
  omega

def unitMeanDecode (n : ℕ) (i : Fin (n+1)) : ℝ := (i.val : ℝ)/(n : ℝ)

theorem unitMeanCode_error (n : ℕ) (hn : 1≤n) (x : ℝ) (hx : 0≤x ∧ x≤1) :
    ‖x-unitMeanDecode n (unitMeanCode n x hx)‖≤1/(n : ℝ) := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hlo : (⌊(n : ℝ)*x⌋₊ : ℝ)≤(n : ℝ)*x := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hx.1)
  have hup : (n : ℝ)*x<(⌊(n : ℝ)*x⌋₊ : ℝ)+1 := Nat.lt_floor_add_one _
  have hd : (⌊(n : ℝ)*x⌋₊ : ℝ)/(n : ℝ)≤x :=
    (div_le_iff₀ hnR).mpr (by nlinarith only [hlo])
  change |x-(⌊(n : ℝ)*x⌋₊ : ℝ)/(n : ℝ)|≤1/(n : ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr hd)]
  apply (le_div_iff₀ hnR).mpr
  rw [sub_mul,div_mul_cancel₀ _ hnR.ne']
  nlinarith only [hup]

theorem unitMeanCode_same_error (n : ℕ) (hn : 1≤n) (x y : ℝ)
    (hx : 0≤x ∧ x≤1) (hy : 0≤y ∧ y≤1)
    (he : unitMeanCode n x hx=unitMeanCode n y hy) : ‖x-y‖≤2/(n : ℝ) := by
  have ha := unitMeanCode_error n hn x hx
  have hb := unitMeanCode_error n hn y hy
  rw [←he] at hb
  calc
    ‖x-y‖≤‖x-unitMeanDecode n (unitMeanCode n x hx)‖+
        ‖unitMeanDecode n (unitMeanCode n x hx)-y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 1/(n : ℝ)+1/(n : ℝ) := add_le_add ha (by simpa only [norm_sub_rev] using hb)
    _ = _ := by ring

theorem cutCoarseMean_unit (A : Finset (Point 2)) (a : Point 2) {k : ℕ} (hk : 1≤k) :
    0≤coarseCellMean (cutIndicator A) a k ∧ coarseCellMean (cutIndicator A) a k≤1 := by
  classical
  have hcard : (0 : ℝ)<(coarseCell a k).card := by
    rw [coarseCell_card_real]
    exact pow_pos (by exact_mod_cast (show 0<k by omega)) 6
  have hlo (x : Point 2) : 0≤cutIndicator A x := by simp only [cutIndicator];split_ifs <;> norm_num
  have hhi (x : Point 2) : cutIndicator A x≤1 := by simp only [cutIndicator];split_ifs <;> norm_num
  have hsum : (∑x∈coarseCell a k,cutIndicator A x)≤((coarseCell a k).card : ℝ) := by
    calc
      _ ≤ ∑_x∈coarseCell a k,(1 : ℝ) := Finset.sum_le_sum fun x _ => hhi x
      _ = _ := by simp
  unfold coarseCellMean
  rw [smul_eq_mul]
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hcard.le) (Finset.sum_nonneg fun x _ => hlo x)
  · exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)).trans_eq
      (inv_mul_cancel₀ hcard.ne')

def cutCoarseCode (A S : Finset (Point 2)) (k n : ℕ) (hk : 1≤k) : S→Fin (n+1) :=
  fun a => unitMeanCode n (coarseCellMean (cutIndicator A) a k) (cutCoarseMean_unit A a hk)

theorem cutCoarseCode_card (S : Finset (Point 2)) (n : ℕ) :
    Fintype.card (S→Fin (n+1))=(n+1)^S.card := by simp

theorem cutCoarseCode_equal_mean_error (A B S : Finset (Point 2)) {k n : ℕ}
    (hk : 1≤k) (hn : 1≤n) (he : cutCoarseCode A S k n hk=cutCoarseCode B S k n hk)
    (a : Point 2) (ha : a∈S) :
    ‖coarseCellMean (cutIndicator A) a k-coarseCellMean (cutIndicator B) a k‖≤2/(n : ℝ) := by
  exact unitMeanCode_same_error n hn _ _ (cutCoarseMean_unit A a hk) (cutCoarseMean_unit B a hk)
    (congrFun he ⟨a,ha⟩)

end
end RicciVerification.L1Perimeter

#print axioms RicciVerification.L1Perimeter.unitMeanCode
#print axioms RicciVerification.L1Perimeter.unitMeanDecode
#print axioms RicciVerification.L1Perimeter.unitMeanCode_error
#print axioms RicciVerification.L1Perimeter.unitMeanCode_same_error
#print axioms RicciVerification.L1Perimeter.cutCoarseMean_unit
#print axioms RicciVerification.L1Perimeter.cutCoarseCode
#print axioms RicciVerification.L1Perimeter.cutCoarseCode_card
#print axioms RicciVerification.L1Perimeter.cutCoarseCode_equal_mean_error
