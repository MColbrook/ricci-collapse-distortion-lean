module

public import RicciVerification.HilbertDistortion
public import RicciVerification.QuasiIsometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Actual separation and the Hilbert quasi-isometric obstruction

The source configurations have ambient separation at least `sqrt n/30000`.
This estimate is proved from the actual source warps and the checked pair
distance comparison, without an assumed separation condition. It and the
proved Hilbert distortion lower bound discharge the hypotheses of the
previously checked abstract quasi-isometry obstruction.

The logarithmic and positive-power limits are Mathlib results reused under
Apache-2.0. All displayed ambient distances select the constructed actual
Riemannian metric explicitly.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open scoped BigOperators
open Filter

namespace RicciVerification.HilbertVertical

noncomputable section

open RicciVerification.Lattice Cartesian Cartesian.Orbit

theorem sqrt_nat_le_log_quotient {n : ℕ} (hn : 2 ≤ n) {e : ℝ}
    (he : 0 ≤ e) (hehalf : e ≤ 1/2) :
    Real.sqrt (n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ)^e := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog := log_nat_pos hn
  have hlogn : Real.log (n : ℝ) ≤ n := by linarith [Real.log_le_sub_one_of_pos hnpos]
  have hd : Real.log (n : ℝ)^e ≤ Real.sqrt (n : ℝ) := by
    calc
      _ ≤ (n : ℝ)^e := Real.rpow_le_rpow hlog.le hlogn he
      _ ≤ (n : ℝ)^((1 : ℝ)/2) := Real.rpow_le_rpow_of_exponent_le hn1 hehalf
      _ = _ := by rw [Real.sqrt_eq_rpow]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog e)).mpr
  have hm := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (n : ℝ))
  nlinarith [Real.sq_sqrt hnpos.le]

theorem sqrt_nat_le_sourceA {n : ℕ} (hn : 2 ≤ n) : Real.sqrt (n : ℝ) ≤ sourceA n :=
  sqrt_nat_le_log_quotient hn (by norm_num) (by norm_num)

theorem sqrt_nat_le_sourceA_epsilon {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (n : ℝ) ≤ sourceA n * sourceEpsilon n := by
  have he : sourceA n * sourceEpsilon n = (n : ℝ) / Real.log (n : ℝ)^((3 : ℝ)/8) := by
    rw [sourceA_mul_epsilon hn, show (-(3 : ℝ)/8) = -((3 : ℝ)/8) by ring,
      Real.rpow_neg (log_nat_pos hn).le]
    exact (div_eq_mul_inv _ _).symm
  rw [he]
  exact sqrt_nat_le_log_quotient hn (by norm_num) (by norm_num)

theorem integer_norm_ge_one {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  by_cases h0 : 0 ≤ z
  · rw [abs_of_nonneg (show (0 : ℝ) ≤ z by exact_mod_cast h0)]
    exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  · rw [abs_of_neg (show (z : ℝ) < 0 by exact_mod_cast (lt_of_not_ge h0))]
    exact_mod_cast (show (1 : ℤ) ≤ -z by omega)

theorem horizontalSize_ge_one_of_x {m : ℕ} (g : Point m) (j : Fin m) (hj : g.x j ≠ 0) :
    1 ≤ horizontalSize (realify g) := by
  have ha := integer_norm_ge_one hj
  have hb := abs_le_euclideanSize (fun i => (g.x i : ℝ)) j
  have hc := euclideanSize_nonneg (fun i => (g.y i : ℝ))
  change 1 ≤ euclideanSize (fun i => (g.x i : ℝ)) + euclideanSize (fun i => (g.y i : ℝ))
  linarith

theorem horizontalSize_ge_one_of_y {m : ℕ} (g : Point m) (j : Fin m) (hj : g.y j ≠ 0) :
    1 ≤ horizontalSize (realify g) := by
  have ha := integer_norm_ge_one hj
  have hb := abs_le_euclideanSize (fun i => (g.y i : ℝ)) j
  have hc := euclideanSize_nonneg (fun i => (g.x i : ℝ))
  change 1 ≤ euclideanSize (fun i => (g.x i : ℝ)) + euclideanSize (fun i => (g.y i : ℝ))
  linarith

theorem scaled_profile_ge_sqrt {m n : ℕ} (hn : 2 ≤ n) (g : Point m) (hg : g ≠ 1) :
    Real.sqrt (n : ℝ) ≤ sourceA n *
      (horizontalSize (realify g) + sourceEpsilon n * Real.sqrt |(g.z : ℝ)|) := by
  have hA := sourceA_pos hn
  have hE := sourceEpsilon_pos hn
  have hH : 0 ≤ horizontalSize (realify g) :=
    add_nonneg (euclideanSize_nonneg _) (euclideanSize_nonneg _)
  have hZ := Real.sqrt_nonneg |(g.z : ℝ)|
  by_cases hxy : ∃ j, g.x j ≠ 0 ∨ g.y j ≠ 0
  · obtain ⟨j, hj⟩ := hxy
    have hH1 : 1 ≤ horizontalSize (realify g) := by
      rcases hj with hj | hj
      · exact horizontalSize_ge_one_of_x g j hj
      · exact horizontalSize_ge_one_of_y g j hj
    have hmul := mul_le_mul_of_nonneg_left hH1 hA.le
    have hbase := sqrt_nat_le_sourceA hn
    nlinarith [mul_nonneg (mul_nonneg hA.le hE.le) hZ]
  · have hz : g.z ≠ 0 := by
      intro hz
      apply hg
      apply Point.ext
      · funext j
        change g.x j = 0
        by_contra hj
        exact hxy ⟨j, Or.inl hj⟩
      · funext j
        change g.y j = 0
        by_contra hj
        exact hxy ⟨j, Or.inr hj⟩
      · exact hz
    have hzroot : 1 ≤ Real.sqrt |(g.z : ℝ)| := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (integer_norm_ge_one hz)
    have hmul := mul_le_mul_of_nonneg_left hzroot (mul_nonneg hA.le hE.le)
    have hbase := sqrt_nat_le_sourceA_epsilon hn
    nlinarith [mul_nonneg hA.le hH]

theorem orbitDistance_separation {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (hn : 2 ≤ n) {h k : Point m} (hh : h ∈ wordBall m n) (hk : k ∈ wordBall m n)
    (hne : h ≠ k) : Real.sqrt (n : ℝ) / 30000 ≤ orbitDistance p n h k := by
  have hg : h⁻¹ * k ≠ 1 := by
    intro hg
    apply hne
    exact inv_mul_eq_one.mp hg
  have hprofile := scaled_profile_ge_sqrt hn (h⁻¹ * k) hg
  have hb := (source_lemma_3_2_pair hp hm hn hh hk).1
  change (horizontalSize (realify (h⁻¹ * k)) + sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)|) /
      30000 ≤ orbitDistance p n h k / sourceA n at hb
  have hmul := (le_div_iff₀ (sourceA_pos hn)).mp hb
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 30000)).mpr
  nlinarith

theorem orbitConfiguration_finite (p m n : ℕ) : (orbitConfiguration p m n).Finite := by
  have hf := (wordBall_finite m n).image (fun h => (point (dilated n h) : Space p m))
  convert hf using 1
  ext q
  simp only [orbitConfiguration, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨h, hh, he⟩
    exact ⟨h, hh, he.symm⟩
  · rintro ⟨h, hh, he⟩
    exact ⟨h, hh, he.symm⟩

theorem orbitConfiguration_separated {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (hn : 2 ≤ n) {x y : Space p m} (hx : x ∈ orbitConfiguration p m n)
    (hy : y ∈ orbitConfiguration p m n) (hxy : x ≠ y) :
    Real.sqrt (n : ℝ) / 30000 ≤ @dist (Space p m) (cartesianMetricSpace p m).toDist x y := by
  obtain ⟨h, hh, rfl⟩ := hx
  obtain ⟨k, hk, rfl⟩ := hy
  apply orbitDistance_separation hp hm hn hh hk
  intro he
  exact hxy (by rw [he])

/-- Full actual Hilbert nonembedding conclusion, for all source parameters.
Neither separation nor a finite distortion obstruction is an assumption. -/
theorem source_no_quasi_isometric_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    ¬ ∃ (f : Space p m → H) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      ∀ x y, @dist (Space p m) (cartesianMetricSpace p m).toDist x y / A - B ≤ ‖f y - f x‖ ∧
        ‖f y - f x‖ ≤ A * @dist (Space p m) (cartesianMetricSpace p m).toDist x y + B := by
  let E : ℕ → Set (Space p m) := fun n => orbitConfiguration p m (n + 2)
  let lower : ℕ → ℝ := fun n => hilbertObstructionConstant * Real.log ((n + 2 : ℕ) : ℝ)^((1 : ℝ)/4)
  have hnat : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hsepLimit : Tendsto (fun n : ℕ => Real.sqrt ((n + 2 : ℕ) : ℝ) / 30000) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) (Real.tendsto_sqrt_atTop.comp hnat)
  have hdiv : Tendsto lower atTop atTop :=
    Tendsto.const_mul_atTop hilbertObstructionConstant_pos
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp (Real.tendsto_log_atTop.comp hnat))
  have hsep : ∀ R : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ E n, ∀ y ∈ E n, x ≠ y →
        R ≤ @dist (Space p m) (cartesianMetricSpace p m).toDist x y := by
    intro R
    filter_upwards [hsepLimit.eventually (eventually_ge_atTop R)] with n hn
    intro x hx y hy hxy
    exact hn.trans (orbitConfiguration_separated hp hm (by omega : 2 ≤ n + 2) hx hy hxy)
  have hnorm (u v : H) : dist u v = ‖v - u‖ := by rw [dist_eq_norm, norm_sub_rev]
  have hlower : ∀ n (f : Space p m → H) (D : ℝ),
      @HasDistortionAtMostOn (Space p m) H (cartesianMetricSpace p m) inferInstance f (E n) D →
        lower n ≤ D := by
    intro n f D hdist
    obtain ⟨s, hs, hbd⟩ := hdist
    apply hilbert_distortion_lower_on_indices hp hm (by omega : 2 ≤ n + 2)
      (fun h => f (point (dilated (n + 2) h))) hs
    intro h hh k hk
    have he := hbd (point (dilated (n + 2) h)) (show point (dilated (n + 2) h) ∈ E n from ⟨h, hh, rfl⟩)
      (point (dilated (n + 2) k)) (show point (dilated (n + 2) k) ∈ E n from ⟨k, hk, rfl⟩)
    simpa only [orbitDistance, hnorm] using he
  have hcriterion := @separation_distortion_obstruction (Space p m) H
    (cartesianMetricSpace p m) inferInstance E lower hsep hdiv hlower
  rintro ⟨f, A, B, hA, hB, hqi⟩
  apply hcriterion
  refine ⟨f, A, B, hA, hB, ?_⟩
  intro x y
  simpa only [hnorm] using hqi x y

/-- Real or complex Hilbert targets, in arbitrary dimension. -/
theorem source_no_quasi_isometric_rclike_hilbert {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {p m : ℕ}
    (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    ¬ ∃ (f : Space p m → H) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      ∀ x y, @dist (Space p m) (cartesianMetricSpace p m).toDist x y / A - B ≤ ‖f y - f x‖ ∧
        ‖f y - f x‖ ≤ A * @dist (Space p m) (cartesianMetricSpace p m).toDist x y + B := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  exact source_no_quasi_isometric_hilbert hp hm

#print axioms sqrt_nat_le_sourceA
#print axioms sqrt_nat_le_sourceA_epsilon
#print axioms scaled_profile_ge_sqrt
#print axioms orbitDistance_separation
#print axioms orbitConfiguration_finite
#print axioms source_no_quasi_isometric_hilbert
#print axioms source_no_quasi_isometric_rclike_hilbert

end
end RicciVerification.HilbertVertical
