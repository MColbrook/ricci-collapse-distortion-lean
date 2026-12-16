module

public import RicciVerification.CompactEquatorialTriple
public import RicciVerification.CompactNormalizedGH
public import RicciVerification.CollapseTriangleDeficit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Matching lower collapse rate for the actual diameter-normalized
compact metrics, in canonical Gromov--Hausdorff distance. A global
projection bounds paths that leave the equator. No assumed GH comparison,
metric triangle, or rotation symmetry is used. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension angularDimension
local instance compactLowerNonempty (p m : ℕ) : Nonempty (Manifold p m) :=
  ⟨northPole (unitHopf m)⟩
local instance compactLowerIntervalNonempty : Nonempty (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨0, le_rfl, zero_le_one⟩⟩

theorem compactDiameter_le_five_pi {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 1 ≤ S) :
    compactDiameter (p := p) (m := m) (S := S) (by linarith) ≤ 5*Real.pi*S := by
  have hroot : Real.sqrt S ≤ S := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ S), Real.sqrt_nonneg S]
  have h := compactDiameter_upper (m := m) hp hS
  nlinarith [mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 4*Real.pi)]

/-- Canonical GH lower estimate for the actual smooth source metric
scaled by its actual diameter. -/
theorem normalized_gh_lower {p m : ℕ} (hp : 1 ≤ p) {S : ℝ} (hS : 1 ≤ S) :
    letI : MetricSpace (Manifold p m) := normalizedMetricSpace p m S (by linarith)
    letI : PseudoMetricSpace (Manifold p m) := (normalizedMetricSpace p m S (by linarith)).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (normalizedMetricSpace p m S (by linarith)).toPseudoEMetricSpace
    1/(150*Real.pi*Real.sqrt S) ≤
      GromovHausdorff.ghDist (Manifold p m) (Set.Icc (0 : ℝ) 1) := by
  have hs : 0 < S := by linarith
  let D := compactDiameter (p := p) (m := m) hs
  have hD : 0 < D := compactDiameter_pos hs
  have hDu : D ≤ 5*Real.pi*S := compactDiameter_le_five_pi (by omega) hS
  letI : MetricSpace (Manifold p m) := normalizedMetricSpace p m S hs
  letI : PseudoMetricSpace (Manifold p m) := (normalizedMetricSpace p m S hs).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (normalizedMetricSpace p m S hs).toPseudoEMetricSpace
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := exists_three_equator_pair_range (m := m) hp hS
  have hb (a b : Manifold p m)
      (h : (6/5 : ℝ)*Real.sqrt S ≤ compactDistance hs a b ∧
        compactDistance hs a b ≤ (11/5 : ℝ)*Real.sqrt S) :
      ((6/5 : ℝ)*Real.sqrt S)/D ≤ dist a b ∧
        dist a b ≤ ((11/5 : ℝ)*Real.sqrt S)/D := by
    rw [normalizedMetricSpace_dist]
    exact ⟨div_le_div_of_nonneg_right h.1 hD.le, div_le_div_of_nonneg_right h.2 hD.le⟩
  have hgh := Collapse.triangle_range_gh_lower
    (fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ)) isometry_subtypeVal x y z
    (hb x y hxy) (hb y z hyz) (hb x z hxz)
  have he : (2*(((6/5 : ℝ)*Real.sqrt S)/D)-((11/5 : ℝ)*Real.sqrt S)/D)/6 =
      Real.sqrt S/(30*D) := by field_simp [hD.ne'] <;> ring
  rw [he] at hgh
  have hden : 30*D ≤ 150*Real.pi*S := by nlinarith
  have hbound := div_le_div_of_nonneg_left (Real.sqrt_nonneg S)
    (by positivity : 0 < 30*D) hden
  have hidentity : Real.sqrt S/(150*Real.pi*S) = 1/(150*Real.pi*Real.sqrt S) := by
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hs).ne']
    <;> nlinarith [Real.sq_sqrt hs.le]
  rw [hidentity] at hbound
  exact hbound.trans hgh

theorem normalizedGHDistance_lower {p m : ℕ} (hp : 1 ≤ p) {S : ℝ} (hS : 1 ≤ S) :
    1/(150*Real.pi*Real.sqrt S) ≤ normalizedGHDistance p m S := by
  have hs : 0 < S := by linarith
  simpa only [normalizedGHDistance, dif_pos hs] using normalized_gh_lower (m := m) hp hS

/-- Explicit two-sided sharp S^(-1/2) collapse rate for g_S. -/
theorem normalizedGHDistance_two_sided {p m : ℕ} (hp : 1 ≤ p) {S : ℝ} (hS : 1 ≤ S) :
    1/(150*Real.pi*Real.sqrt S) ≤ normalizedGHDistance p m S ∧
      normalizedGHDistance p m S ≤ 4/Real.sqrt S :=
  ⟨normalizedGHDistance_lower hp hS, normalizedGHDistance_le (by omega) hS⟩

#print axioms compactDiameter_le_five_pi
#print axioms normalized_gh_lower
#print axioms normalizedGHDistance_two_sided
end
end RicciVerification.Compact
