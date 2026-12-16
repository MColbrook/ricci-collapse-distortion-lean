module

public import RicciVerification.OriginNormalizedCoordinates
public import RicciVerification.CoordinateBallCovers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform finite covers of the actual origin balls at every fixed
positive relative radius. The covering number is chosen before T from
one compact box in the original coordinate norm. True metric control
was proved for all source points, including the axis. This is not yet a
uniform all-centers doubling theorem.
-/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace RicciVerification.Cartesian
noncomputable section

 theorem origin_ball_uniform_covers (p m : ℕ) {β : ℝ} (hβ : 0<β) :
    ∃N : ℕ,∀T : ℝ,0<T → ∃centers : Finset (Space p m),centers.card≤N ∧
      (∀z∈centers,@dist (Space p m) (cartesianMetricSpace p m).toDist 0 z<T) ∧
      ∀x : Space p m,@dist (Space p m) (cartesianMetricSpace p m).toDist 0 x<T →
        ∃z∈centers,@dist (Space p m) (cartesianMetricSpace p m).toDist x z<β*T := by
  let K : ℝ := 16*(1+1/β)
  have hK : 1≤K := by
    have hi : 0<1/β := one_div_pos.mpr hβ
    dsimp [K]
    linarith
  have hK0 : 0<K := by linarith
  let C : ℝ := normalizedCellConstant p m K
  have hC : 0≤C := by dsimp [C,normalizedCellConstant];positivity
  let η : ℝ := β/(8*(C+1))
  have hden : 0<8*(C+1) := by positivity
  have hη : 0<η := div_pos hβ hden
  have hβK : β*K=16*(β+1) := by dsimp [K];field_simp [hβ.ne']
  have hrad : 2/K≤β/8 := by
    apply (div_le_iff₀ hK0).mpr
    nlinarith only [hβK,hβ]
  have hηprod : η*(8*(C+1))=β := div_mul_cancel₀ β hden.ne'
  have hcell : C*η≤β/8 := by nlinarith only [hηprod,hη]
  have htotal : 2/K+C*η<β := by linarith only [hrad,hcell,hβ]
  refine Geometry.uniform_origin_covers_of_compact_coordinates
    (dX := cartesianMetricSpace p m) (dY := inferInstance)
    (0 : Space p m) (Metric.closedBall (0 : Space p m) (1+(m : ℝ)/20))
    (isCompact_closedBall _ _) (fun T q => originCoordinates T q) hη hβ ?_ ?_
  · intro T hT q hq
    simpa only [Metric.mem_closedBall,dist_zero_right] using originCoordinates_norm_bound hT q hq
  · intro T hT x y hx hy hd
    have hn : ‖originCoordinates T y-originCoordinates T x‖≤η := by
      rw [dist_comm,dist_eq_norm] at hd
      exact hd.le
    have hb := originCoordinates_distance_control hT hK x y hx hy hn
    have hs := mul_lt_mul_of_pos_left htotal hT
    exact hb.trans_lt (by simpa only [C,mul_comm] using hs)

#print axioms origin_ball_uniform_covers
end
end RicciVerification.Cartesian