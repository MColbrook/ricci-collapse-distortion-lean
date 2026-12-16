module

public import RicciVerification.SnowflakeGeometry
public import RicciVerification.SnowflakeScalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Hilbert component of source Corollary 7.2. The argument restricts an
actual whole-manifold snowflake embedding to the source finite sets, then
uses their checked Hilbert obstruction. No snowflake distortion bound is
assumed, and every domain distance selects the actual Riemannian metric.
The L1 conclusion for m=2 is a separate, still unproved obligation.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.HilbertVertical
noncomputable section
open RicciVerification.Lattice Cartesian Cartesian.Orbit

/-- The actual finite obstruction after transferring a snowflake map. -/
theorem snowflake_lower_on_indices {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    {δ D s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) (hD : 0 ≤ D)
    (F : Point m → H)
    (hmap : ∀ h ∈ wordBall m n, ∀ k ∈ wordBall m n,
      s * (orbitDistance p n h k)^(1-δ) ≤ ‖F k - F h‖ ∧
        ‖F k - F h‖ ≤ D * s * (orbitDistance p n h k)^(1-δ)) :
    hilbertObstructionConstant * Real.log (n : ℝ)^((1 : ℝ)/4) ≤
      D * (5760000 * (n : ℝ)^2)^δ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hU : 0 < 192 * (n : ℝ)^2 := by positivity
  apply hilbert_distortion_lower_on_indices hp hm hn F
    (div_pos hs (Real.rpow_pos_of_pos hU δ))
  intro h hh k hk
  by_cases he : h = k
  · subst k
    have hd0 : orbitDistance p n h h = 0 :=
      @dist_self (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace _
    rw [hd0]
    simp only [sub_self, norm_zero, mul_zero, le_refl, and_self]
  · have hb := Snowflake.pair_transfer (by norm_num : (0 : ℝ) < 1/30000)
      (orbitDistance_ge_fixed hp hm hn hh hk he)
      (orbitDistance_le_polynomial hp hm hn hh hk) hδ hs hD (hmap h hh k hk)
    have heq : (192 * (n : ℝ)^2) / ((1 : ℝ)/30000) = 5760000 * (n : ℝ)^2 := by ring
    simpa only [heq] using hb

/-- Positive absolute constant, independent of dimension and Hilbert target. -/
def hilbertSnowflakeConstant : ℝ := hilbertObstructionConstant / Snowflake.aspectLoss

theorem hilbertSnowflakeConstant_pos : 0 < hilbertSnowflakeConstant :=
  div_pos hilbertObstructionConstant_pos Snowflake.aspectLoss_pos

/-- Every embedding of the whole metric snowflake into any real Hilbert
space has distortion at least c*(1-α)^(-1/4), uniformly for 1/2≤α<1.
The common scale is arbitrary and positive; D≥0 includes every distortion. -/
theorem source_hilbert_snowflake_distortion_lower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    {α D s : ℝ} (hα : 1/2 ≤ α) (hα1 : α < 1) (hs : 0 < s) (hD : 0 ≤ D)
    (F : Space p m → H)
    (hmap : ∀ x y, s * (@dist (Space p m) (cartesianMetricSpace p m).toDist x y)^α ≤
        ‖F y - F x‖ ∧ ‖F y - F x‖ ≤
          D * s * (@dist (Space p m) (cartesianMetricSpace p m).toDist x y)^α) :
    hilbertSnowflakeConstant * (1-α)^(-(1 : ℝ)/4) ≤ D := by
  let δ : ℝ := 1-α
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  obtain ⟨n, hn, hlog, haspect⟩ := Snowflake.exists_optimized_index hδ hδ1
  have heα : 1-δ = α := by dsimp [δ]; ring
  have hb := snowflake_lower_on_indices hp hm hn hδ.le hs hD
    (fun h => F (point (dilated n h))) (by
      intro h hh k hk
      simpa only [orbitDistance, heα] using hmap (point (dilated n h)) (point (dilated n k)))
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 1/δ) hlog
    (by norm_num : (0 : ℝ) ≤ 1/4)
  have hlo := mul_le_mul_of_nonneg_left hpow hilbertObstructionConstant_pos.le
  have hhi := mul_le_mul_of_nonneg_left haspect hD
  have hfull := (hlo.trans hb).trans hhi
  have hepow : (1/δ)^((1 : ℝ)/4) = δ^(-(1 : ℝ)/4) := by
    rw [one_div, Real.inv_rpow hδ.le, show (-(1 : ℝ)/4) = -((1 : ℝ)/4) by ring,
      Real.rpow_neg hδ.le]
  rw [hepow] at hfull
  change (hilbertObstructionConstant / Snowflake.aspectLoss) * δ^(-(1 : ℝ)/4) ≤ D
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ Snowflake.aspectLoss_pos).mpr hfull

/-- The identical conclusion for real or complex Hilbert targets. -/
theorem source_rclike_hilbert_snowflake_distortion_lower {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {p m : ℕ}
    (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    {α D s : ℝ} (hα : 1/2 ≤ α) (hα1 : α < 1) (hs : 0 < s) (hD : 0 ≤ D)
    (F : Space p m → H)
    (hmap : ∀ x y, s * (@dist (Space p m) (cartesianMetricSpace p m).toDist x y)^α ≤
        ‖F y - F x‖ ∧ ‖F y - F x‖ ≤
          D * s * (@dist (Space p m) (cartesianMetricSpace p m).toDist x y)^α) :
    hilbertSnowflakeConstant * (1-α)^(-(1 : ℝ)/4) ≤ D := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  exact source_hilbert_snowflake_distortion_lower hp hm hα hα1 hs hD F hmap

#print axioms snowflake_lower_on_indices
#print axioms hilbertSnowflakeConstant_pos
#print axioms source_hilbert_snowflake_distortion_lower
#print axioms source_rclike_hilbert_snowflake_distortion_lower

end
end RicciVerification.HilbertVertical
