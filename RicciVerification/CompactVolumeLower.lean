module

public import RicciVerification.CompactGlobalLowerBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A genuine polynomial lower bound for the canonical normalized volume.
The global quarter-round comparison supplies a fixed positive unnormalized
mass. The proved source diameter upper bound then gives the full S^(-d)
lower bound needed by the volume corollary; no mass or convergence claim
is assumed. Actual product and scaling volume proofs are reused with
attribution from the pinned Tau Ceti contributors (Apache-2.0). -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension compactManifoldNonempty

 theorem volumeRoundProductMetric_volume_pos (p m : ℕ) :
    0 < Geometry.metricVolume (volumeRoundProductMetric p m) :=
  TauCeti.riemannianTotalVolume_pos

 def volumeDiameterFactor (p m : ℕ) : ℝ :=
    2*Real.pi*Real.sqrt (2*((p+2*m+2:ℝ)-1))

 theorem volumeDiameterFactor_pos (p m : ℕ) : 0 < volumeDiameterFactor p m := by
  have hp := Nat.cast_nonneg (α := ℝ) p
  have hm := Nat.cast_nonneg (α := ℝ) m
  exact mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos)
    (Real.sqrt_pos.mpr (by linarith))

 def volumeLowerConstant (p m : ℕ) : ℝ :=
    Geometry.metricVolume (volumeRoundProductMetric p m)/(volumeDiameterFactor p m)^(p+2*m+2)

 theorem volumeLowerConstant_pos (p m : ℕ) : 0 < volumeLowerConstant p m :=
  div_pos (volumeRoundProductMetric_volume_pos p m) (pow_pos (volumeDiameterFactor_pos p m) _)

 theorem normalizedRiemannianMetric_volume_eq_scaled {p m : ℕ} {S : ℝ} (hS : 0 < S) :
    Geometry.metricVolume (normalizedRiemannianMetric p m S hS) =
      ((compactDiameter (p := p) (m := m) hS)⁻¹)^(p+2*m+2)*
        Geometry.metricVolume (riemannianMetric p m S hS) := by
  rw [normalizedRiemannianMetric,Geometry.metricVolume_rescale_sq _
    (inv_pos.mpr (compactDiameter_pos (p := p) (m := m) hS))]
  rw [model_finrank]

 theorem normalizedRiemannianMetric_volume_lower_diameter {p m : ℕ} {S : ℝ} (hS : 16 ≤ S) :
    Geometry.metricVolume (volumeRoundProductMetric p m)/
      (2*compactDiameter (p := p) (m := m) (by linarith : 0 < S))^(p+2*m+2) ≤
      Geometry.metricVolume (normalizedRiemannianMetric p m S (by linarith)) := by
  have hs : 0 < S := by linarith
  let D := compactDiameter (p := p) (m := m) hs
  have hD : 0 < D := compactDiameter_pos (p := p) (m := m) hs
  have hb : Geometry.metricVolume (volumeRoundProductMetric p m)/(2:ℝ)^(p+2*m+2) ≤
      Geometry.metricVolume (riemannianMetric p m S hs) :=
    (div_le_iff₀ (by positivity)).mpr (by
      simpa only [mul_comm] using (roundProduct_volume_le (p := p) (m := m) hS))
  calc
    _ = (D⁻¹)^(p+2*m+2)*(Geometry.metricVolume (volumeRoundProductMetric p m)/
        (2:ℝ)^(p+2*m+2)) := by
      simp only [D,mul_pow,div_eq_mul_inv,mul_inv_rev,inv_pow]
      ring
    _ ≤ (D⁻¹)^(p+2*m+2)*Geometry.metricVolume (riemannianMetric p m S hs) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg (inv_nonneg.mpr hD.le) _)
    _ = _ := (normalizedRiemannianMetric_volume_eq_scaled hs).symm

/-- The constant is positive and fixed before S; d=p+2m+2 is exact. -/
 theorem normalizedRiemannianMetric_volume_lower {p m : ℕ} {S : ℝ} (hS : 16 ≤ S)
    (hp : 9 ≤ p) (hm : m=1 ∨ m=2) :
    volumeLowerConstant p m/S^(p+2*m+2) ≤
      Geometry.metricVolume (normalizedRiemannianMetric p m S (by linarith)) := by
  have hs : 0 < S := by linarith
  let D := compactDiameter (p := p) (m := m) hs
  have hD : 0 < D := compactDiameter_pos (p := p) (m := m) hs
  have hdu : 2*D ≤ volumeDiameterFactor p m*S := by
    have hb : D ≤ Real.pi*Real.sqrt (2*((p+2*m+2:ℝ)-1))*S := diameter_upper hS hp hm
    dsimp [volumeDiameterFactor]
    linarith
  have hpow := pow_le_pow_left₀ (mul_pos (by norm_num : (0:ℝ) < 2) hD).le hdu (p+2*m+2)
  calc
    _ = Geometry.metricVolume (volumeRoundProductMetric p m)/
        (volumeDiameterFactor p m*S)^(p+2*m+2) := by
      rw [volumeLowerConstant,div_div,mul_pow]
    _ ≤ Geometry.metricVolume (volumeRoundProductMetric p m)/(2*D)^(p+2*m+2) :=
      div_le_div_of_nonneg_left (volumeRoundProductMetric_volume_pos p m).le (by positivity) hpow
    _ ≤ _ := normalizedRiemannianMetric_volume_lower_diameter hS

#print axioms volumeRoundProductMetric_volume_pos
#print axioms volumeLowerConstant_pos
#print axioms normalizedRiemannianMetric_volume_eq_scaled
#print axioms normalizedRiemannianMetric_volume_lower_diameter
#print axioms normalizedRiemannianMetric_volume_lower

end
end RicciVerification.Compact
