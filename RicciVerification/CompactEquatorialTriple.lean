module

public import RicciVerification.CompactAngleDistances
public import RicciVerification.CompactPoleProjection
public import RicciVerification.EquatorialTriple
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three genuine points of the compact manifold whose actual ambient
path distances lie in a fixed interval times sqrt S. The lower bound
uses a global Lipschitz projection, so paths leaving the equator are
included. The upper bound uses the exact round angle.
The rational pi bound is Mathlib's kernel-checked `Real.pi_lt_d2`
(Floris van Doorn and Mario Carneiro, Apache-2.0). -/
@[expose] public section
open Bundle TauCeti.Manifold InnerProductGeometry
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension angularDimension

theorem poleAssemble_zero_norm {p : ℕ} (u : Cartesian.AngularAmbient p) :
    ‖poleAssemble p (0,u)‖ = ‖u‖ := by
  have h := poleAssemble_inner (0,u) (0,u)
  simp only [zero_mul, zero_add, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (poleAssemble p (0,u)), norm_nonneg u]

theorem equator_pole_chord {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (z : HopfSphere m) (x y : Cartesian.RoundSphere p) :
    ‖((angularMap S (Real.pi*S/2) z x).1 : PoleAmbient p)-
      ((angularMap S (Real.pi*S/2) z y).1 : PoleAmbient p)‖ =
      ‖(x : Cartesian.AngularAmbient p)-(y : Cartesian.AngularAmbient p)‖ := by
  have ht : θ S (Real.pi*S/2) = Real.pi/2 := by
    unfold θ
    field_simp [hS.ne']
    <;> ring
  change ‖latitudeMap S (Real.pi*S/2, (x : Cartesian.AngularAmbient p))-
    latitudeMap S (Real.pi*S/2, (y : Cartesian.AngularAmbient p))‖ = _
  simp only [latitudeMap, ht, Real.cos_pi_div_two, Real.sin_pi_div_two, one_smul]
  rw [← map_sub]
  simpa only [Prod.mk_sub_mk, sub_self] using
    poleAssemble_zero_norm ((x : Cartesian.AngularAmbient p)-(y : Cartesian.AngularAmbient p))

theorem equator_pair_range {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 1 ≤ S)
    (z : HopfSphere m) (x y : Cartesian.RoundSphere p)
    (hchord : ‖(x : Cartesian.AngularAmbient p)-(y : Cartesian.AngularAmbient p)‖ = Real.sqrt 3)
    (hangle : angle (x : Cartesian.AngularAmbient p) (y : Cartesian.AngularAmbient p) =
      2*Real.pi/3) :
    (6/5 : ℝ)*Real.sqrt S ≤
      @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist
        (angularMap S (Real.pi*S/2) z x) (angularMap S (Real.pi*S/2) z y) ∧
      @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist
        (angularMap S (Real.pi*S/2) z x) (angularMap S (Real.pi*S/2) z y) ≤
      (11/5 : ℝ)*Real.sqrt S := by
  have hs : 0 < S := by linarith
  constructor
  · have hl := pole_chord_distance_lower hS
      (angularMap S (Real.pi*S/2) z x) (angularMap S (Real.pi*S/2) z y)
    rw [equator_pole_chord hs, hchord] at hl
    apply le_trans ?_ hl
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hs.le,
      Real.sq_sqrt (by positivity : 0 ≤ S/2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith
  · have hu := angular_distance_le_angle hp hS (Real.pi*S/2) z x y
    rw [hangle] at hu
    apply hu.trans
    have hpib : 2*Real.pi/3 ≤ (11/5 : ℝ) := by linarith [Real.pi_lt_d2]
    nlinarith [mul_le_mul_of_nonneg_left hpib (Real.sqrt_nonneg S)]

/-- Actual three-point configuration with positive triangle deficit. -/
theorem exists_three_equator_pair_range {p m : ℕ} (hp : 1 ≤ p) {S : ℝ} (hS : 1 ≤ S) :
    ∃ x y z : Manifold p m,
      ((6/5 : ℝ)*Real.sqrt S ≤ @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist x y ∧
        @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist x y ≤ (11/5 : ℝ)*Real.sqrt S) ∧
      ((6/5 : ℝ)*Real.sqrt S ≤ @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist y z ∧
        @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist y z ≤ (11/5 : ℝ)*Real.sqrt S) ∧
      ((6/5 : ℝ)*Real.sqrt S ≤ @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist x z ∧
        @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist x z ≤ (11/5 : ℝ)*Real.sqrt S) := by
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := Collapse.exists_three_unit_directions hp
  have hp0 : p ≠ 0 := by omega
  exact ⟨angularMap S (Real.pi*S/2) (unitHopf m) x,
    angularMap S (Real.pi*S/2) (unitHopf m) y,
    angularMap S (Real.pi*S/2) (unitHopf m) z,
    equator_pair_range hp0 hS (unitHopf m) x y hxy.1 hxy.2,
    equator_pair_range hp0 hS (unitHopf m) y z hyz.1 hyz.2,
    equator_pair_range hp0 hS (unitHopf m) x z hxz.1 hxz.2⟩

#print axioms equator_pole_chord
#print axioms equator_pair_range
#print axioms exists_three_equator_pair_range
end
end RicciVerification.Compact
