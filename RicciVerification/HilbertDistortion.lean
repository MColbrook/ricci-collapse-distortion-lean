module

public import RicciVerification.HilbertLocalizationEnergy
public import RicciVerification.LatticeDistance
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hilbert distortion of the actual finite orbit configurations

Every domain distance in this file explicitly selects the constructed
Cartesian Riemannian metric. The final statement quantifies arbitrary maps
on the actual finite configuration subtype. Such a map is extended by zero
on the lattice only to construct the checked cutoff map.

The harmonic lower bound is reused from Mathlib's
`NumberTheory/Harmonic/Bounds.lean` (Arend Mellendijk, Apache-2.0).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open scoped BigOperators

namespace RicciVerification.HilbertVertical

noncomputable section

open RicciVerification.Lattice Cartesian Cartesian.Orbit

def orbitDistance (p : ℕ) {m : ℕ} (n : ℕ) (h k : Point m) : ℝ :=
  @dist (Space p m) (cartesianMetricSpace p m).toDist (point (dilated n h)) (point (dilated n k))

theorem letter_profile {m : ℕ} (s : Letter m) :
    horizontalSize (realify s.value) = 1 ∧ s.value.z = 0 := by
  classical
  cases s <;> simp [Letter.value, realify, horizontalSize, euclideanSize, Pi.single_apply]

theorem orbitDistance_letter_le {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (hn : 2 ≤ n) (h : Point m) (s : Letter m) (hh : h ∈ wordBall m n)
    (hhs : h * s.value ∈ wordBall m n) :
    orbitDistance p n h (h * s.value) ≤ 8 * sourceA n := by
  have hb := (source_lemma_3_2_pair hp hm hn hh hhs).2
  have he := letter_profile s
  simp only [inv_mul_cancel_left, he.1, he.2, Int.cast_zero, abs_zero, Real.sqrt_zero,
    mul_zero, add_zero, mul_one] at hb
  exact (div_le_iff₀ (sourceA_pos hn)).mp hb

theorem orbitDistance_central_ge {p m n R k : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (hn : 2 ≤ n) (j : Fin m) (hR : 1 ≤ R) (hRn : 21 * R + 1 ≤ n)
    {h : Point m} (hh : h ∈ wordBall m R) (hk : k ≤ R^2) :
    sourceA n * sourceEpsilon n / 30000 * Real.sqrt (k : ℝ) ≤
      orbitDistance p n h (h * Z m (k : ℤ)) := by
  have hh' := wordBall_mono (show R ≤ n by omega) hh
  have hhk := wordBall_mono (show 11 * R ≤ n by omega) (central_pair_in_inner_ball j hR hh hk)
  have hb := (source_lemma_3_2_pair hp hm hn hh' hhk).1
  have hcentral : horizontalSize (realify (Z m (k : ℤ))) = 0 := by
    simp [horizontalSize, euclideanSize, realify, Z]
  have hz : ((Z m (k : ℤ)).z : ℝ) = (k : ℝ) := by simp [Z]
  simp only [inv_mul_cancel_left] at hb
  rw [hcentral, hz, abs_of_nonneg (show (0 : ℝ) ≤ k by positivity)] at hb
  simp only [zero_add] at hb
  have hmul := (le_div_iff₀ (sourceA_pos hn)).mp hb
  change _ ≤ orbitDistance p n h (h * Z m (k : ℤ))
  change _ ≤ orbitDistance p n h (h * Z m (k : ℤ)) at hmul
  nlinarith

def hilbertLocalizationConstant : ℝ := 147456 * 64 * 30000^2 * (ballRatioConstant : ℝ)

theorem hilbertLocalizationConstant_pos : 0 < hilbertLocalizationConstant := by
  norm_num [hilbertLocalizationConstant, ballRatioConstant]

theorem actual_embedding_harmonic_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p m n R : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (hR : 1 ≤ R) (hRn : 21 * R + 1 ≤ n) (F : Point m → H)
    {D s : ℝ} (hD : 0 ≤ D) (hs : 0 < s)
    (hmap : ∀ h ∈ wordBall m n, ∀ k ∈ wordBall m n,
      s * orbitDistance p n h k ≤ ‖F k - F h‖ ∧
        ‖F k - F h‖ ≤ D * s * orbitDistance p n h k) :
    (sourceEpsilon n)^2 * (∑ k ∈ Finset.Ioc 0 (R^2), 1 / (k : ℝ)) ≤
      hilbertLocalizationConstant * D^2 := by
  have hmpos : 0 < m := by rcases hm with rfl | rfl <;> omega
  let j : Fin m := ⟨0, hmpos⟩
  have hA := sourceA_pos hn
  have hE := sourceEpsilon_pos hn
  have hedge (h : Point m) (l : Letter m) (hh : h ∈ wordBall m n)
      (hhl : h * l.value ∈ wordBall m n) : ‖F (h * l.value) - F h‖ ≤ 8 * D * s * sourceA n := by
    have he := (hmap h hh (h * l.value) hhl).2
    have hd := mul_le_mul_of_nonneg_left (orbitDistance_letter_le hp hm hn h l hh hhl)
      (show 0 ≤ D * s by positivity)
    nlinarith
  have hsep (k : ℕ) (hk : k ∈ Finset.Ioc 0 (R^2)) (h : Point m) (hh : h ∈ wordBall m R) :
      (s * sourceA n * sourceEpsilon n / 30000) * Real.sqrt (k : ℝ) ≤
        ‖F (h * Z m (k : ℤ)) - F h‖ := by
    have hh' := wordBall_mono (show R ≤ n by omega) hh
    have hhk := wordBall_mono (show 11 * R ≤ n by omega)
      (central_pair_in_inner_ball j hR hh (Finset.mem_Ioc.mp hk).2)
    have he := (hmap h hh' (h * Z m (k : ℤ)) hhk).1
    have hd := mul_le_mul_of_nonneg_left
      (orbitDistance_central_ge hp hm hn j hR hRn hh (Finset.mem_Ioc.mp hk).2) hs.le
    nlinarith
  have hloc := finite_localization_inequality hm j hR hRn F
    (show 0 ≤ 8 * D * s * sourceA n by positivity)
    (show 0 ≤ s * sourceA n * sourceEpsilon n / 30000 by positivity) hedge hsep
  have hscaled := mul_le_mul_of_nonneg_left hloc (show (0 : ℝ) ≤ 30000^2 by norm_num)
  have hcancel : (s * sourceA n)^2 *
        ((sourceEpsilon n)^2 * (∑ k ∈ Finset.Ioc 0 (R^2), 1 / (k : ℝ))) ≤
      (s * sourceA n)^2 * (hilbertLocalizationConstant * D^2) := by
    convert hscaled using 1 <;> (try unfold hilbertLocalizationConstant) <;> ring
  exact le_of_mul_le_mul_left hcancel (sq_pos_of_pos (mul_pos hs hA))

theorem orbit_embedding_distortion_ge_one {H : Type*} [NormedAddCommGroup H]
    {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (F : Point m → H) {D s : ℝ} (hs : 0 < s)
    (hmap : ∀ h ∈ wordBall m n, ∀ k ∈ wordBall m n,
      s * orbitDistance p n h k ≤ ‖F k - F h‖ ∧
        ‖F k - F h‖ ≤ D * s * orbitDistance p n h k) : 1 ≤ D := by
  have hmpos : 0 < m := by rcases hm with rfl | rfl <;> omega
  let j : Fin m := ⟨0, hmpos⟩
  have h1 := one_mem_wordBall m n
  have hx : X j 1 ∈ wordBall m n :=
    wordBall_mono (show 1 ≤ n by omega) (letter_mem_wordBall (Letter.xPos j))
  have hb := (source_lemma_3_2_pair hp hm hn h1 hx).1
  have he := letter_profile (Letter.xPos j)
  change horizontalSize (realify (X j 1)) = 1 ∧ (X j 1).z = 0 at he
  simp only [inv_one, one_mul, he.1, he.2, Int.cast_zero, abs_zero, Real.sqrt_zero,
    mul_zero, add_zero] at hb
  have hpos : 0 < orbitDistance p n 1 (X j 1) := by
    by_contra h
    have hz : orbitDistance p n 1 (X j 1) / sourceA n ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (sourceA_pos hn).le
    change (1 : ℝ) / 30000 ≤ orbitDistance p n 1 (X j 1) / sourceA n at hb
    linarith
  have hpair := hmap 1 h1 (X j 1) hx
  apply le_of_mul_le_mul_left (a := s * orbitDistance p n 1 (X j 1)) ?_ (mul_pos hs hpos)
  nlinarith

theorem harmonic_floor_square_ge_log {n : ℕ} (hn : 4096 ≤ n) :
    Real.log (n : ℝ) ≤ ∑ k ∈ Finset.Ioc 0 ((n / 32)^2 : ℕ), 1 / (k : ℝ) := by
  let R := n / 32
  have hR : 64 ≤ R := by dsimp [R]; omega
  have hnupper : n < 32 * (R + 1) := by dsimp [R]; omega
  have hnR : n ≤ R^2 + 1 := by nlinarith
  have hlog := Real.log_le_log (show (0 : ℝ) < n by exact_mod_cast (show 0 < n by omega))
    (show (n : ℝ) ≤ ((R^2 + 1 : ℕ) : ℝ) by exact_mod_cast hnR)
  have hhar := log_add_one_le_harmonic (R^2)
  rw [harmonic_eq_sum_Icc] at hhar
  push_cast at hhar
  have hset : Finset.Icc 1 (R^2) = Finset.Ioc 0 (R^2) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hset] at hhar
  have hlog' : Real.log (n : ℝ) ≤ Real.log ((R : ℝ)^2 + 1) := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hlog
  simpa only [one_div] using hlog'.trans hhar

theorem source_epsilon_square_log {n : ℕ} (hn : 2 ≤ n) :
    (sourceEpsilon n)^2 * Real.log (n : ℝ) = Real.log (n : ℝ)^((1 : ℝ)/2) := by
  have hp := Real.rpow_mul_natCast (log_nat_pos hn).le (-(1 : ℝ)/4) 2
  norm_num at hp
  have ha := Real.rpow_add (log_nat_pos hn) (-(1 : ℝ)/2) 1
  norm_num at ha
  simpa only [sourceEpsilon, neg_div, hp] using ha.symm

def hilbertObstructionConstant : ℝ := 1 / (8 + Real.sqrt hilbertLocalizationConstant)

theorem hilbertObstructionConstant_pos : 0 < hilbertObstructionConstant := by
  unfold hilbertObstructionConstant
  positivity

theorem hilbert_distortion_lower_on_indices {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (F : Point m → H) {D s : ℝ} (hs : 0 < s)
    (hmap : ∀ h ∈ wordBall m n, ∀ k ∈ wordBall m n,
      s * orbitDistance p n h k ≤ ‖F k - F h‖ ∧
        ‖F k - F h‖ ≤ D * s * orbitDistance p n h k) :
    hilbertObstructionConstant * Real.log (n : ℝ)^((1 : ℝ)/4) ≤ D := by
  have hD1 := orbit_embedding_distortion_ge_one hp hm hn F hs hmap
  have hD : 0 ≤ D := by linarith
  have hlog := log_nat_pos hn
  have hroot := Real.sqrt_nonneg hilbertLocalizationConstant
  have hK : 0 < 8 + Real.sqrt hilbertLocalizationConstant := by positivity
  have hq : 0 ≤ Real.log (n : ℝ)^((1 : ℝ)/4) := Real.rpow_nonneg hlog.le _
  rw [hilbertObstructionConstant, one_div, mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hK).mpr
  by_cases hnlarge : 4096 ≤ n
  · have hR : 1 ≤ n / 32 := by omega
    have hRn : 21 * (n / 32) + 1 ≤ n := by omega
    have hbound := actual_embedding_harmonic_bound hp hm hn hR hRn F hD hs hmap
    have hharm := mul_le_mul_of_nonneg_left (harmonic_floor_square_ge_log hnlarge)
      (sq_nonneg (sourceEpsilon n))
    rw [source_epsilon_square_log hn] at hharm
    have hpower : (Real.log (n : ℝ)^((1 : ℝ)/4))^2 = Real.log (n : ℝ)^((1 : ℝ)/2) := by
      rw [← Real.rpow_mul_natCast hlog.le]
      norm_num
    have hsquare := Real.sq_sqrt hilbertLocalizationConstant_pos.le
    have hmul : 0 ≤ Real.sqrt hilbertLocalizationConstant * D := mul_nonneg hroot hD
    have hqbound : Real.log (n : ℝ)^((1 : ℝ)/4) ≤ Real.sqrt hilbertLocalizationConstant * D := by
      apply (sq_le_sq₀ hq hmul).mp
      rw [hpower, mul_pow, hsquare]
      exact hharm.trans hbound
    nlinarith
  · have hnsmall : (n : ℝ) ≤ 4096 := by exact_mod_cast (show n ≤ 4096 by omega)
    have hlogsmall : Real.log (n : ℝ) ≤ 4096 := by
      have hu := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast (show 0 < n by omega))
      linarith
    have hpow := Real.rpow_le_rpow hlog.le hlogsmall (by norm_num : (0 : ℝ) ≤ 1/4)
    have hfour : (4096 : ℝ)^((1 : ℝ)/4) = 8 := by
      convert Real.pow_rpow_inv_natCast (x := (8 : ℝ)) (n := 4) (by norm_num) (by decide) using 1 <;> norm_num
    rw [hfour] at hpow
    nlinarith

def orbitConfiguration (p m n : ℕ) : Set (Space p m) :=
  {q | ∃ h ∈ wordBall m n, q = point (dilated n h)}

def orbitElement {p m n : ℕ} (h : Point m) (hh : h ∈ wordBall m n) : orbitConfiguration p m n :=
  ⟨point (dilated n h), h, hh, rfl⟩

def configurationLift {H : Type*} [Zero H] {p m n : ℕ}
    (f : orbitConfiguration p m n → H) (h : Point m) : H := by
  classical
  exact if hh : h ∈ wordBall m n then f (orbitElement h hh) else 0

@[simp] theorem configurationLift_apply {H : Type*} [Zero H] {p m n : ℕ}
    (f : orbitConfiguration p m n → H) (h : Point m) (hh : h ∈ wordBall m n) :
    configurationLift f h = f (orbitElement h hh) := by simp [configurationLift, hh]

/-- Full Hilbert-target lower bound of the paper's finite obstruction, for
every map on the actual finite configuration and every admissible scale.
The positive constant is absolute and uniform in `p,m,n` and the target. -/
theorem source_hilbert_distortion_lower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (f : orbitConfiguration p m n → H) {D s : ℝ} (hs : 0 < s)
    (hmap : ∀ x y : orbitConfiguration p m n,
      s * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val ≤ ‖f y - f x‖ ∧
      ‖f y - f x‖ ≤ D * s * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val) :
    hilbertObstructionConstant * Real.log (n : ℝ)^((1 : ℝ)/4) ≤ D := by
  apply hilbert_distortion_lower_on_indices hp hm hn (configurationLift f) hs
  intro h hh k hk
  simpa only [configurationLift_apply f h hh, configurationLift_apply f k hk, orbitDistance,
    orbitElement] using hmap (orbitElement h hh) (orbitElement k hk)

/-- The same finite-subtype result for real or complex Hilbert targets. -/
theorem source_rclike_hilbert_distortion_lower {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {p m n : ℕ}
    (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (f : orbitConfiguration p m n → H) {D s : ℝ} (hs : 0 < s)
    (hmap : ∀ x y : orbitConfiguration p m n,
      s * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val ≤ ‖f y - f x‖ ∧
      ‖f y - f x‖ ≤ D * s * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val) :
    hilbertObstructionConstant * Real.log (n : ℝ)^((1 : ℝ)/4) ≤ D := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  exact source_hilbert_distortion_lower hp hm hn f hs hmap

#print axioms actual_embedding_harmonic_bound
#print axioms harmonic_floor_square_ge_log
#print axioms source_epsilon_square_log
#print axioms hilbert_distortion_lower_on_indices
#print axioms source_hilbert_distortion_lower
#print axioms source_rclike_hilbert_distortion_lower

end
end RicciVerification.HilbertVertical
