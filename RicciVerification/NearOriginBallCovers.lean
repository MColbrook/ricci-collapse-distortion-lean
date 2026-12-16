module

public import RicciVerification.OriginBallCovers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! True uniform half-radius covers for source balls whose centers lie
within a fixed multiple of their radius from the origin. This is a
proved application of actual origin covers, not the global doubling
hypothesis of the generic Assouad theorem.
-/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Cartesian
noncomputable section

 theorem near_origin_uniform_half_covers (p m : ℕ) {L : ℝ} (hL : 0≤L) :
    ∃N : ℕ,∀q : Space p m,∀r : ℝ,0<r →
      @dist (Space p m) (cartesianMetricSpace p m).toDist 0 q≤L*r →
      ∃centers : Finset (Space p m),centers.card≤N ∧
        ∀x : Space p m,@dist (Space p m) (cartesianMetricSpace p m).toDist q x<r →
          ∃z∈centers,@dist (Space p m) (cartesianMetricSpace p m).toDist x z<r/2 := by
  have hLp : 0<L+1 := by linarith
  have hβ : 0<1/(2*(L+1)) := by positivity
  obtain ⟨N,hN⟩ := origin_ball_uniform_covers p m hβ
  refine ⟨N,?_⟩
  intro q r hr hq
  have hT : 0<(L+1)*r := mul_pos hLp hr
  obtain ⟨centers,hcard,_hinside,hcover⟩ := hN ((L+1)*r) hT
  refine ⟨centers,hcard,?_⟩
  intro x hx
  have hdist : @dist (Space p m) (cartesianMetricSpace p m).toDist 0 x<(L+1)*r := by
    have ht := @dist_triangle (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace 0 q x
    nlinarith only [ht,hq,hx]
  obtain ⟨z,hz,hclose⟩ := hcover x hdist
  refine ⟨z,hz,?_⟩
  have heq : (1/(2*(L+1)))*((L+1)*r)=r/2 := by field_simp [hLp.ne']
  rw [heq] at hclose
  exact hclose

#print axioms near_origin_uniform_half_covers
end
end RicciVerification.Cartesian