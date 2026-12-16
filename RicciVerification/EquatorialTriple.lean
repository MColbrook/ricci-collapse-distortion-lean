module

public import RicciVerification.PolarCharts
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Three explicit unit directions with pairwise angle 2*pi/3 and ambient
chord length sqrt 3. This supplies actual equatorial points for the compact
collapse lower bound; no metric triangle in the compact manifold is assumed.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open InnerProductGeometry
namespace RicciVerification.Collapse
noncomputable section

theorem unit_pair_facts {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℝ x y = -(1 : ℝ)/2) :
    ‖x-y‖ = Real.sqrt 3 ∧ angle x y = 2*Real.pi/3 := by
  have hsq : ‖x-y‖^2 = 3 := by rw [norm_sub_sq_real, hx, hy, hxy]; norm_num
  constructor
  · calc
      _ = Real.sqrt (‖x-y‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = _ := by rw [hsq]
  · unfold angle
    rw [hxy, hx, hy, one_mul, div_one]
    have hc : Real.cos (2*Real.pi/3) = -(1 : ℝ)/2 := by
      rw [show 2*Real.pi/3 = Real.pi - Real.pi/3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    rw [← hc, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- Three actual points on every sphere S^p of dimension at least one. -/
theorem exists_three_unit_directions {p : ℕ} (hp : 1 ≤ p) :
    ∃ x y z : Cartesian.RoundSphere p,
      (‖(x : Cartesian.AngularAmbient p)-(y : Cartesian.AngularAmbient p)‖ = Real.sqrt 3 ∧
        angle (x : Cartesian.AngularAmbient p) (y : Cartesian.AngularAmbient p) = 2*Real.pi/3) ∧
      (‖(y : Cartesian.AngularAmbient p)-(z : Cartesian.AngularAmbient p)‖ = Real.sqrt 3 ∧
        angle (y : Cartesian.AngularAmbient p) (z : Cartesian.AngularAmbient p) = 2*Real.pi/3) ∧
      (‖(x : Cartesian.AngularAmbient p)-(z : Cartesian.AngularAmbient p)‖ = Real.sqrt 3 ∧
        angle (x : Cartesian.AngularAmbient p) (z : Cartesian.AngularAmbient p) = 2*Real.pi/3) := by
  classical
  let j : Fin (p+1) := ⟨1, by omega⟩
  have hj : j ≠ 0 := by intro h; have hv := congrArg Fin.val h; dsimp [j] at hv; omega
  let e₀ : Cartesian.AngularAmbient p := EuclideanSpace.single (0 : Fin (p+1)) (1 : ℝ)
  let e₁ : Cartesian.AngularAmbient p := EuclideanSpace.single j (1 : ℝ)
  have h00 : inner ℝ e₀ e₀ = 1 := by simp [e₀, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have h11 : inner ℝ e₁ e₁ = 1 := by simp [e₁, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have h01 : inner ℝ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left, PiLp.single_apply, hj, Ne.symm hj]
  have h10 : inner ℝ e₁ e₀ = 0 := by rw [real_inner_comm, h01]
  let b : Cartesian.AngularAmbient p := (-(1 : ℝ)/2) • e₀ + (Real.sqrt 3/2) • e₁
  let c : Cartesian.AngularAmbient p := (-(1 : ℝ)/2) • e₀ - (Real.sqrt 3/2) • e₁
  have hroot := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hbb : inner ℝ b b = 1 := by
    dsimp [b]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10]
    nlinarith
  have hcc : inner ℝ c c = 1 := by
    dsimp [c]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10]
    nlinarith
  have hab : inner ℝ e₀ b = -(1 : ℝ)/2 := by
    dsimp [b]
    simp only [inner_add_right, real_inner_smul_right, h00, h01]
    ring
  have hac : inner ℝ e₀ c = -(1 : ℝ)/2 := by
    dsimp [c]
    simp only [inner_sub_right, real_inner_smul_right, h00, h01]
    ring
  have hbc : inner ℝ b c = -(1 : ℝ)/2 := by
    dsimp [b, c]
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10]
    nlinarith
  have haN : ‖e₀‖ = 1 := by rw [real_inner_self_eq_norm_sq] at h00; nlinarith [norm_nonneg e₀]
  have hbN : ‖b‖ = 1 := by rw [real_inner_self_eq_norm_sq] at hbb; nlinarith [norm_nonneg b]
  have hcN : ‖c‖ = 1 := by rw [real_inner_self_eq_norm_sq] at hcc; nlinarith [norm_nonneg c]
  let x : Cartesian.RoundSphere p := ⟨e₀, by simpa only [Metric.mem_sphere, dist_zero_right] using haN⟩
  let y : Cartesian.RoundSphere p := ⟨b, by simpa only [Metric.mem_sphere, dist_zero_right] using hbN⟩
  let z : Cartesian.RoundSphere p := ⟨c, by simpa only [Metric.mem_sphere, dist_zero_right] using hcN⟩
  exact ⟨x, y, z, unit_pair_facts e₀ b haN hbN hab,
    unit_pair_facts b c hbN hcN hbc, unit_pair_facts e₀ c haN hcN hac⟩

#print axioms unit_pair_facts
#print axioms exists_three_unit_directions

end
end RicciVerification.Collapse
