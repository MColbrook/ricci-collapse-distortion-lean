module

public import RicciVerification.HilbertUpperFinite
public import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A concrete finite-dimensional real Euclidean embedding of every source
configuration, obtained from the finite image of the checked Gaussian map.
This verifies the sharp Hilbert upper component, not the general `L^s`
or the special `m=1,L^1` endpoint. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators ENNReal
open RicciVerification.HilbertVertical RicciVerification.Lattice RicciVerification.Cartesian RicciVerification.Cartesian.Orbit
namespace RicciVerification.HilbertUpper
noncomputable section

theorem configurationMap_bounds {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (x y : orbitConfiguration p m n) :
    (1 / (1120 * sourceA n)) * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val ≤
      ‖configurationMap y - configurationMap x‖ ∧
    ‖configurationMap y - configurationMap x‖ ≤
      (hilbertUpperConstant * (1 + Real.log (n : ℝ)^((1 : ℝ)/4))) *
        (1 / (1120 * sourceA n)) * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val := by
  have hb := upperMap_ambient_bounds hp hm hn (configurationIndex x) (configurationIndex y)
    (configurationIndex_mem x) (configurationIndex_mem y)
  rw [configurationIndex_point x, configurationIndex_point y]
  change (1 / (1120 * sourceA n)) * orbitDistance p n (configurationIndex x) (configurationIndex y) ≤
      ‖upperMap n (configurationIndex y) - upperMap n (configurationIndex x)‖ ∧
    ‖upperMap n (configurationIndex y) - upperMap n (configurationIndex x)‖ ≤
      (hilbertUpperConstant * (1 + Real.log (n : ℝ)^((1 : ℝ)/4))) *
        (1 / (1120 * sourceA n)) * orbitDistance p n (configurationIndex x) (configurationIndex y)
  rw [norm_sub_rev (upperMap n (configurationIndex y)) (upperMap n (configurationIndex x))]
  exact hb

theorem finite_real_euclidean_model {X H : Type*} [Finite X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (F : X → H) :
    ∃ (N : ℕ) (G : X → EuclideanSpace ℝ (Fin N)),
      ∀ x y, ‖G y - G x‖ = ‖F y - F x‖ := by
  classical
  letI : Fintype X := Fintype.ofFinite X
  let U : Submodule ℝ H := Submodule.span ℝ (Set.range F)
  letI : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range F)
  let b := stdOrthonormalBasis ℝ U
  let G : X → EuclideanSpace ℝ (Fin (Module.finrank ℝ U)) :=
    fun q => b.repr ⟨F q, Submodule.subset_span (Set.mem_range_self q)⟩
  refine ⟨Module.finrank ℝ U, G, ?_⟩
  intro x y
  dsimp [G]
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact (Submodule.norm_coe _).symm

/-- The source Hilbert upper bound, with an explicit absolute constant,
an actual finite-dimensional real target, and one positive scale for all
pairs. No wave-packet, norm, or metric estimate is a hypothesis. -/
theorem source_hilbert_upper_embedding {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n) :
    ∃ (N : ℕ) (f : orbitConfiguration p m n → EuclideanSpace ℝ (Fin N)) (s : ℝ), 0 < s ∧
      ∀ x y, s * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val ≤ ‖f y - f x‖ ∧
        ‖f y - f x‖ ≤ (hilbertUpperConstant * (1 + Real.log (n : ℝ)^((1 : ℝ)/4))) * s *
          @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val := by
  classical
  letI : InnerProductSpace ℝ (UpperTarget m n) := InnerProductSpace.rclikeToReal ℂ (UpperTarget m n)
  letI : Fintype (orbitConfiguration p m n) := (orbitConfiguration_finite p m n).fintype
  obtain ⟨N, G, hiso⟩ := finite_real_euclidean_model
    (configurationMap : orbitConfiguration p m n → UpperTarget m n)
  have hA := sourceA_pos hn
  refine ⟨N, G, 1 / (1120 * sourceA n), by positivity, ?_⟩
  intro x y
  rw [hiso]
  exact configurationMap_bounds hp hm hn x y

theorem quarter_log_ge_half {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ)/2 ≤ Real.log (n : ℝ)^((1 : ℝ)/4) := by
  have hb : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ)^((1 : ℝ)/4) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (x := (1 / 2 : ℝ)) (y := 1) (z := (1 : ℝ)/4) (by norm_num) (by norm_num) (by norm_num)
  exact hb.trans (Real.rpow_le_rpow (by norm_num) (log_nat_ge_half hn) (by norm_num))

/-- The matching source power, with the harmless additive one absorbed
uniformly for every `n≥2`. -/
theorem source_hilbert_upper_sharp {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n) :
    ∃ (N : ℕ) (f : orbitConfiguration p m n → EuclideanSpace ℝ (Fin N)) (s : ℝ), 0 < s ∧
      ∀ x y, s * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val ≤ ‖f y - f x‖ ∧
        ‖f y - f x‖ ≤ ((3 * hilbertUpperConstant) * Real.log (n : ℝ)^((1 : ℝ)/4)) * s *
          @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val := by
  obtain ⟨N, f, s, hs, hbound⟩ := source_hilbert_upper_embedding hp hm hn
  refine ⟨N, f, s, hs, ?_⟩
  intro x y
  refine ⟨(hbound x y).1, (hbound x y).2.trans ?_⟩
  have hd : 0 ≤ @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val :=
    @dist_nonneg (Space p m) (cartesianMetricSpace p m).toPseudoMetricSpace x.val y.val
  have hc : hilbertUpperConstant * (1 + Real.log (n : ℝ)^((1 : ℝ)/4)) ≤
      (3 * hilbertUpperConstant) * Real.log (n : ℝ)^((1 : ℝ)/4) := by
    nlinarith [quarter_log_ge_half hn, hilbertUpperConstant_pos]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hs.le) hd

#print axioms hilbertUpperConstant_pos
#print axioms configurationMap_bounds
#print axioms source_hilbert_upper_embedding
#print axioms source_hilbert_upper_sharp

end
end RicciVerification.HilbertUpper
