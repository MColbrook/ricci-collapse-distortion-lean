module

public import RicciVerification.L1BumpSecondDerivative
public import RicciVerification.L1SecondJacobianBound
public import RicciVerification.L1BumpSupport
public import RicciVerification.L1CharacteristicTiles

/-! True global second-partial bounds of the actual fixed bump inserted
in a genuine characteristic tile. Outside the unit-coordinate patch both
base partials vanish by actual C∞ support; inside it the genuine backward
flow has small time. No graph-stage second-partial estimate is assumed
except the displayed actual original-field bound used by this tool. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

def inverseBumpCoordinates (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (q : ℝ × ℝ) (W H : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  ((w.1-q.1)/W,(verticalFlow ψ hψ w.1 (q.1-w.1) w.2-q.2)/H)

lemma inverseBumpCoordinates_mem_tile (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (q : ℝ × ℝ) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (w : ℝ × ℝ) (hu : inverseBumpCoordinates ψ hψ q W H w ∈
      Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    w ∈ characteristicTile ψ hψ q.1 W q.2 H := by
  have hx0 : 0 < w.1-q.1 := by
    have hh := (lt_div_iff₀ hW).1 hu.1.1
    simpa only [zero_mul] using hh
  have hx1 : w.1-q.1 < W := (div_lt_one hW).1 hu.1.2
  have hz0 : 0 < verticalFlow ψ hψ w.1 (q.1-w.1) w.2-q.2 := by
    have hh := (lt_div_iff₀ hH).1 hu.2.1
    simpa only [zero_mul] using hh
  have hz1 : verticalFlow ψ hψ w.1 (q.1-w.1) w.2-q.2 < H := (div_lt_one hH).1 hu.2.2
  have he : characteristicHeight ψ hψ q.1 w = verticalFlow ψ hψ w.1 (q.1-w.1) w.2 := by
    unfold characteristicHeight
    rw [intrinsicChart_inverse_mk]
    simp only [sub_zero]
  apply (mem_characteristicTile ψ hψ q.1 W q.2 H w).2
  rw [he]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- The actual second vertical derivative is supported inside the true
open characteristic tile, including all boundary and zero-amplitude cases. -/
theorem baseCharacteristicBump_second_support_tile (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 2 ψ) (q : ℝ × ℝ) (A : ℝ)
    {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    Function.support (graphVerticalDerivative (graphVerticalDerivative
      (characteristicBump ψ hψ q A W H baseBumpFunction))) ⊆
      characteristicTile ψ hψ q.1 W q.2 H := by
  intro w hw
  by_cases hu : inverseBumpCoordinates ψ hψ q W H w ∈
      Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  · exact inverseBumpCoordinates_mem_tile ψ hψ q hW hH w hu
  · have hz := baseBump_vertical_derivatives_zero_off hu
    apply False.elim
    apply hw
    rw [characteristicBump_verticalSecondDerivative ψ hψ hSmooth q A W H
      (baseBumpFunction_contDiff.of_le (by simp))]
    change (A/H)*(deriv (verticalJacobian ψ hψ w.1 (q.1-w.1)) w.2*
      graphVerticalDerivative baseBumpFunction (inverseBumpCoordinates ψ hψ q W H w)+
      ((verticalJacobian ψ hψ w.1 (q.1-w.1) w.2)^2/H)*
        graphVerticalDerivative (graphVerticalDerivative baseBumpFunction)
          (inverseBumpCoordinates ψ hψ q W H w)) = 0
    rw [hz.1,hz.2]
    ring

/-- Actual global source second vertical bump bound. Constants B and C
bound actual original-field/base derivatives; all inverse-flow estimates
are proved, including outside the tile. -/
theorem baseCharacteristicBump_second_bound (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hSmooth : ContDiff ℝ 2 ψ) (q : ℝ × ℝ) (A : ℝ)
    {W H B C : ℝ} (hW : 0 < W) (hH : 0 < H) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hsize : (K : ℝ)*W ≤ Real.log 2)
    (hsecond : ∀ u, |graphVerticalDerivative (graphVerticalDerivative ψ) u| ≤ B)
    (hDz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (hDzz : ∀ u, |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C)
    (w : ℝ × ℝ) :
    |graphVerticalDerivative (graphVerticalDerivative
      (characteristicBump ψ hψ q A W H baseBumpFunction)) w| ≤
      4*|A/H| * C*(B*W+1/H) := by
  by_cases ht : w ∈ characteristicTile ψ hψ q.1 W q.2 H
  · have hm := (mem_characteristicTile ψ hψ q.1 W q.2 H w).1 ht
    have habs : |q.1-w.1| ≤ W := by
      rw [abs_of_nonpos (by linarith [hm.1.1])]
      linarith [hm.1.2]
    have hst : (K : ℝ)*|q.1-w.1| ≤ Real.log 2 :=
      (mul_le_mul_of_nonneg_left habs K.coe_nonneg).trans hsize
    let J := verticalJacobian ψ hψ w.1 (q.1-w.1) w.2
    let J' := deriv (verticalJacobian ψ hψ w.1 (q.1-w.1)) w.2
    let ξ := inverseBumpCoordinates ψ hψ q W H w
    have hJ := verticalJacobian_small_time ψ hψ (hSmooth.of_le (by norm_num))
      w.1 (q.1-w.1) w.2 hst
    have hJ' : |J'| ≤ 4*B*W := by
      have hh := verticalJacobian_deriv_small_time_bound ψ hψ hSmooth hB hsecond
        w.1 (q.1-w.1) w.2 hst
      exact hh.trans (mul_le_mul_of_nonneg_left habs (by positivity))
    have hJsq : |J^2/H| ≤ 4/H := by
      rw [abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_right ?_ hH.le
      dsimp [J]
      nlinarith [hJ.1,hJ.2]
    rw [characteristicBump_verticalSecondDerivative ψ hψ hSmooth q A W H
      (baseBumpFunction_contDiff.of_le (by simp))]
    change |(A/H)*(J'*graphVerticalDerivative baseBumpFunction ξ+
      (J^2/H)*graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) ξ)| ≤ _
    rw [abs_mul]
    calc
      _ ≤ |A/H| * (|J'*graphVerticalDerivative baseBumpFunction ξ|+
          |(J^2/H)*graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) ξ|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ = |A/H| * (|J'| * |graphVerticalDerivative baseBumpFunction ξ|+
          |J^2/H| * |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) ξ|) := by
        rw [abs_mul,abs_mul]
      _ ≤ |A/H| * ((4*B*W)*C+(4/H)*C) := by
        apply mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact add_le_add (mul_le_mul hJ' (hDz ξ) (abs_nonneg _) (by positivity))
          (mul_le_mul hJsq (hDzz ξ) (abs_nonneg _) (by positivity))
      _ = _ := by ring
  · have hz : graphVerticalDerivative (graphVerticalDerivative
        (characteristicBump ψ hψ q A W H baseBumpFunction)) w = 0 := by
      by_contra hn
      exact ht (baseCharacteristicBump_second_support_tile ψ hψ hSmooth q A hW hH hn)
    rw [hz,abs_zero]
    positivity

#print axioms baseCharacteristicBump_second_support_tile
#print axioms baseCharacteristicBump_second_bound

end
end RicciVerification.L1Endpoint
