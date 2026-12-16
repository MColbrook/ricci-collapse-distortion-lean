module

public import RicciVerification.CompactHopfDensity
public import RicciVerification.CompactFibreWeights
public import RicciVerification.MetricVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The source's exact global Hopf density and its scale bound. All scalar
bounds use exact kernel arithmetic and canonical real powers. Integrating
against the genuine comparison metric gives the first sharp-volume step;
the sharp latitude-pole volume estimate remains separate. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1400000
namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension

 theorem density_sqrt_beta {p m : ℕ} {S : ℝ} (hS : 0<S) (q : Ambient p m) :
    Real.sqrt (βSquared S q) = (B S q + κ S)/(2*κ S) := by
  have hk := κ_pos hS
  have hc := add_pos (B_pos S q) hk
  have hden : 4*(κ S)^2=(2*κ S)^2 := by ring
  rw [βSquared, Real.sqrt_div (sq_nonneg _), hden,
    Real.sqrt_sq hc.le, Real.sqrt_sq (by positivity)]

 theorem relative_hopf_density_scalar {p m : ℕ} {S : ℝ} (hS : 0<S) (q : Manifold p m) :
    (Comparison.riemannianMetric p m S hS).relativeVolumeDensity
        (riemannianMetric p m S hS) q =
      (A S (inclusion q))^(2*m) * (B S (inclusion q)+κ S)/(2*(κ S)^(m+1)) := by
  rw [relative_hopf_density, density_sqrt_beta hS, αSquared, div_pow, ← pow_mul]
  have hk := (κ_pos hS).ne'
  field_simp
  <;> ring

 theorem density_A_le_one {p m : ℕ} (S : ℝ) (q : Ambient p m) : A S q ≤ 1 := by
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · have hl := Real.log_nonneg (compactU_ge_one S q)
    change 1≤100+Real.log (compactU S q)
    linarith
  · norm_num

 theorem density_B_le_half {p m : ℕ} (S : ℝ) (q : Ambient p m) : B S q ≤ 1/2 := by
  have hu := Real.rpow_le_one_of_one_le_of_nonpos (compactU_ge_one S q)
    (show -(1 : ℝ)/2≤0 by norm_num)
  have hl : (compactL S q)^(-(3 : ℝ)/4)≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by have hlog := Real.log_nonneg (compactU_ge_one S q); change 1≤100+Real.log (compactU S q); linarith)
      (by norm_num)
  have hu0 := (Real.rpow_pos_of_pos (compactU_pos S q) (-(1 : ℝ)/2)).le
  have hl0 := (Real.rpow_pos_of_pos (compactL_pos S q) (-(3 : ℝ)/4)).le
  have hh := mul_le_mul hu hl hl0 (show (0 : ℝ)≤1 by norm_num)
  change (1/2 : ℝ)*((compactU S q)^(-(1 : ℝ)/2)*(compactL S q)^(-(3 : ℝ)/4))≤1/2
  nlinarith

 theorem relative_hopf_density_le {p m : ℕ} {S : ℝ} (hS : 1≤S) (q : Manifold p m) :
    (Comparison.riemannianMetric p m S (by linarith)).relativeVolumeDensity
        (riemannianMetric p m S (by linarith)) q ≤ 1/(κ S)^(m+1) := by
  have hs : 0<S := by linarith
  have hk := κ_pos hs
  have hb := B_pos S (inclusion q)
  have ha : (A S (inclusion q))^(2*m)≤1 :=
    pow_le_one₀ (A_pos S (inclusion q)).le (density_A_le_one S (inclusion q))
  have hn : (A S (inclusion q))^(2*m)*(B S (inclusion q)+κ S)≤2 := by
    have hmul := mul_le_mul_of_nonneg_right ha (add_pos hb hk).le
    have hb1 := density_B_le_half S (inclusion q)
    have hk1 := κ_le_one hS
    nlinarith
  rw [relative_hopf_density_scalar]
  calc
    _ ≤ 2/(2*(κ S)^(m+1)) := div_le_div_of_nonneg_right hn (by positivity)
    _ = 1/(κ S)^(m+1) := by field_simp

 theorem compact_volume_le_comparison {p m : ℕ} {S : ℝ} (hS : 1≤S) :
    Geometry.metricVolume (riemannianMetric p m S (by linarith)) ≤
      (1/(κ S)^(m+1)) * Geometry.metricVolume (Comparison.riemannianMetric p m S (by linarith)) := by
  have hs : 0<S := by linarith
  rw [Geometry.metricVolume,
    (Comparison.riemannianMetric p m S hs).riemannianTotalVolume_eq_integral_relativeVolumeDensity
      (riemannianMetric p m S hs)]
  apply TauCeti.integral_le_mul_riemannianTotalVolume
  · intro x
    exact ContMDiffRiemannianMetric.relativeVolumeDensity_nonneg _ _ x.ofWithMetric
  · intro x
    exact relative_hopf_density_le hS x.ofWithMetric

end
end RicciVerification.Compact

#print axioms RicciVerification.Compact.density_sqrt_beta
#print axioms RicciVerification.Compact.relative_hopf_density_scalar
#print axioms RicciVerification.Compact.density_A_le_one
#print axioms RicciVerification.Compact.density_B_le_half
#print axioms RicciVerification.Compact.relative_hopf_density_le
#print axioms RicciVerification.Compact.compact_volume_le_comparison
