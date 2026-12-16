module

public import RicciVerification.HilbertUpperBounds
public import RicciVerification.HilbertNonembedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The sharp Hilbert upper embedding of the actual finite configurations.
All source-domain distances explicitly use the constructed Riemannian
metric. The finite image of the concrete Gaussian multiscale map is
isometrically expressed in a finite-dimensional real Euclidean space by
Mathlib's orthonormal-basis representation. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators ENNReal
open RicciVerification.HilbertVertical RicciVerification.Lattice RicciVerification.Cartesian RicciVerification.Cartesian.Orbit
namespace RicciVerification.HilbertUpper
noncomputable section

def hilbertUpperConstant : ℝ := 403200000
theorem hilbertUpperConstant_pos : 0 < hilbertUpperConstant := by norm_num [hilbertUpperConstant]

theorem upperMap_ambient_bounds {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (h k : Point m) (hh : h ∈ wordBall m n) (hk : k ∈ wordBall m n) :
    (1 / (1120 * sourceA n)) * orbitDistance p n h k ≤ ‖upperMap n h - upperMap n k‖ ∧
      ‖upperMap n h - upperMap n k‖ ≤
        (hilbertUpperConstant * (1 + Real.log (n : ℝ)^((1 : ℝ)/4))) *
          (1 / (1120 * sourceA n)) * orbitDistance p n h k := by
  have hm2 : m ≤ 2 := by rcases hm with rfl | rfl <;> norm_num
  have hA := sourceA_pos hn
  have hlog := log_nat_pos hn
  have hq : 0 ≤ Real.log (n : ℝ)^((1 : ℝ)/4) := Real.rpow_nonneg hlog.le _
  have hgeom := source_lemma_3_2_pair hp hm hn hh hk
  change (horizontalSize (realify (h⁻¹ * k)) + sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)|) / 30000 ≤
      orbitDistance p n h k / sourceA n ∧ orbitDistance p n h k / sourceA n ≤
        8 * (horizontalSize (realify (h⁻¹ * k)) + sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)|) at hgeom
  have hPhiLo := upperMap_profile_lower hm2 hn h k hh hk
  have hPhiHi := upperMap_profile_upper hm2 hn h k
  constructor
  · have hg := (div_le_iff₀ hA).mp hgeom.2
    have hd : orbitDistance p n h k / (1120 * sourceA n) ≤ ‖upperMap n h - upperMap n k‖ := by
      apply (div_le_iff₀ (show 0 < 1120 * sourceA n by positivity)).mpr
      nlinarith
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hd
  · have hP := (div_le_iff₀ (by norm_num : (0 : ℝ) < 30000)).mp hgeom.1
    have hmul := mul_le_mul_of_nonneg_left hP
      (show 0 ≤ 12 * (1 + Real.log (n : ℝ)^((1 : ℝ)/4)) by positivity)
    calc
      _ ≤ 12 * (1 + Real.log (n : ℝ)^((1 : ℝ)/4)) *
          (orbitDistance p n h k / sourceA n * 30000) := hPhiHi.trans hmul
      _ = _ := by
        unfold hilbertUpperConstant
        field_simp [hA.ne']
        <;> ring

def configurationIndex {p m n : ℕ} (q : orbitConfiguration p m n) : Point m := Classical.choose q.property

theorem configurationIndex_mem {p m n : ℕ} (q : orbitConfiguration p m n) :
    configurationIndex q ∈ wordBall m n := (Classical.choose_spec q.property).1

theorem configurationIndex_point {p m n : ℕ} (q : orbitConfiguration p m n) :
    q.val = point (dilated n (configurationIndex q)) := (Classical.choose_spec q.property).2

def configurationMap {p m n : ℕ} (q : orbitConfiguration p m n) : UpperTarget m n :=
  upperMap n (configurationIndex q)

end
end RicciVerification.HilbertUpper
