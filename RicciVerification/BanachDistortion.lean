module

public import RicciVerification.BanachLocalizationEnergy
public import RicciVerification.BanachLatticeLine
public import RicciVerification.HilbertDistortion

/-! Finite distortion obstruction for the paper's original power-convex
Banach targets. Distances explicitly select the constructed Riemannian
metric, and arbitrary maps on the actual finite configuration subtype are
retained. A genuine Γ₁ subgroup supplies the obstruction for both m=1,2. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open scoped BigOperators
namespace RicciVerification.BanachVertical
noncomputable section
open Lattice HilbertVertical Cartesian Cartesian.Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def banachMetricLocalizationConstant (q κ : ℝ) : ℝ :=
  banachLocalizationConstant q κ * (240000 : ℝ)^q

lemma banachMetricLocalizationConstant_pos {q κ : ℝ} (hκ : 0 < κ) :
    0 < banachMetricLocalizationConstant q κ := by
  have hC := banachLocalizationConstant_pos (q := q) hκ
  unfold banachMetricLocalizationConstant
  positivity

/-- Actual finite orbit distances imply the harmonic q-obstruction,
uniformly for both source Heisenberg dimensions. -/
theorem actual_banach_embedding_harmonic_bound {q κ : ℝ}
    (hq : 2 ≤ q) (hκ : 0 < κ) (h : HasPowerConvexity E q κ)
    {p m n R : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (hR : 1 ≤ R) (hRn : 21 * R + 1 ≤ n) (F : Point m → E)
    {D s : ℝ} (hD : 0 ≤ D) (hs : 0 < s)
    (hmap : ∀ g ∈ wordBall m n, ∀ k ∈ wordBall m n,
      s * orbitDistance p n g k ≤ ‖F k - F g‖ ∧
        ‖F k - F g‖ ≤ D * s * orbitDistance p n g k) :
    (sourceEpsilon n)^q * (∑ k ∈ Finset.Ioc 0 (R^2), 1 / (k : ℝ)) ≤
      banachMetricLocalizationConstant q κ * D^q := by
  have hmpos : 0 < m := by rcases hm with rfl | rfl <;> omega
  let j : Fin m := ⟨0, hmpos⟩
  let G : Point 1 → E := fun g => F (lineEmbedding j g)
  have hA := sourceA_pos hn
  have hE := sourceEpsilon_pos hn
  have hedge (g : Point 1) (l : Letter 1) (hg : g ∈ wordBall 1 n)
      (hgl : g * l.value ∈ wordBall 1 n) :
      ‖G (g * l.value) - G g‖ ≤ 8 * D * s * sourceA n := by
    have hg' := lineEmbedding_mem_wordBall j hg
    have hgl' := lineEmbedding_mem_wordBall j hgl
    rw [map_mul, lineEmbedding_letter] at hgl'
    have he := (hmap _ hg' _ hgl').2
    have hd := mul_le_mul_of_nonneg_left
      (orbitDistance_letter_le hp hm hn _ (lineLetter j l) hg' hgl')
      (show 0 ≤ D * s by positivity)
    change ‖F (lineEmbedding j (g * l.value)) - F (lineEmbedding j g)‖ ≤ _
    rw [map_mul, lineEmbedding_letter]
    nlinarith
  have hsep (k : ℕ) (hk : k ∈ Finset.Ioc 0 (R^2)) (g : Point 1)
      (hg : g ∈ wordBall 1 R) :
      (s * sourceA n * sourceEpsilon n / 30000) * Real.sqrt (k : ℝ) ≤
        ‖G (g * Z 1 (k : ℤ)) - G g‖ := by
    have hgR := lineEmbedding_mem_wordBall j hg
    have hg' := wordBall_mono (show R ≤ n by omega) hgR
    have hgz := wordBall_mono (show 11 * R ≤ n by omega)
      (central_pair_in_inner_ball j hR hgR (Finset.mem_Ioc.mp hk).2)
    have he := (hmap _ hg' _ hgz).1
    have hd := mul_le_mul_of_nonneg_left
      (orbitDistance_central_ge hp hm hn j hR hRn hgR (Finset.mem_Ioc.mp hk).2) hs.le
    have hz : lineEmbedding j (Z 1 (k : ℤ)) = Z m (k : ℤ) := lineEmbedding_central j _
    change _ ≤ ‖F (lineEmbedding j (g * Z 1 (k : ℤ))) - F (lineEmbedding j g)‖
    rw [map_mul, hz]
    nlinarith
  have hloc := finite_banach_localization hq hκ h hR hRn G
    (show 0 ≤ 8 * D * s * sourceA n by positivity)
    (show 0 ≤ s * sourceA n * sourceEpsilon n / 30000 by positivity) hedge hsep
  have haEq : (s * sourceA n * sourceEpsilon n / 30000)^q =
      (s * sourceA n)^q * (sourceEpsilon n)^q / (30000 : ℝ)^q := by
    rw [Real.div_rpow (by positivity) (by norm_num),
      Real.mul_rpow (by positivity) hE.le]
  have hLEq : (8 * D * s * sourceA n)^q =
      (8 : ℝ)^q * D^q * (s * sourceA n)^q := by
    have heq : 8 * D * s * sourceA n = (8 * D) * (s * sourceA n) := by ring
    rw [heq, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) hD]
  have hbig : (30000 : ℝ)^q * (8 : ℝ)^q = (240000 : ℝ)^q := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h30 : 0 < (30000 : ℝ)^q := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hloc h30.le
  have hcancel : (s * sourceA n)^q *
      ((sourceEpsilon n)^q * (∑ k ∈ Finset.Ioc 0 (R^2), 1 / (k : ℝ))) ≤
      (s * sourceA n)^q * (banachMetricLocalizationConstant q κ * D^q) := by
    calc
      _ = (30000 : ℝ)^q *
          ((s * sourceA n * sourceEpsilon n / 30000)^q *
            (∑ k ∈ Finset.Ioc 0 (R^2), 1 / (k : ℝ))) := by
        rw [haEq]
        field_simp [h30.ne']
      _ ≤ (30000 : ℝ)^q *
          (banachLocalizationConstant q κ * (8 * D * s * sourceA n)^q) := hscaled
      _ = _ := by
        rw [hLEq]
        unfold banachMetricLocalizationConstant
        calc
          _ = ((30000 : ℝ)^q * (8 : ℝ)^q) * banachLocalizationConstant q κ *
              D^q * (s * sourceA n)^q := by ring
          _ = _ := by rw [hbig]; ring
  exact le_of_mul_le_mul_left hcancel (Real.rpow_pos_of_pos (mul_pos hs hA) q)

lemma source_epsilon_power_log {q : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    (sourceEpsilon n)^q * Real.log (n : ℝ) = Real.log (n : ℝ)^(1 - q / 4) := by
  have hx := log_nat_pos hn
  unfold sourceEpsilon
  calc
    (Real.log (n : ℝ)^(-(1 : ℝ)/4))^q * Real.log (n : ℝ) =
        Real.log (n : ℝ)^((-(1 : ℝ)/4)*q) * Real.log (n : ℝ) := by
      rw [← Real.rpow_mul hx.le]
    _ = Real.log (n : ℝ)^((-(1 : ℝ)/4)*q) * Real.log (n : ℝ)^(1 : ℝ) := by
      rw [Real.rpow_one]
    _ = Real.log (n : ℝ)^((-(1 : ℝ)/4)*q + 1) := (Real.rpow_add hx _ _).symm
    _ = _ := by congr 1; ring

def banachObstructionConstant (q κ : ℝ) : ℝ :=
  1 / (4096 + (banachMetricLocalizationConstant q κ)^(1 / q))

lemma banachObstructionConstant_pos {q κ : ℝ} (hκ : 0 < κ) :
    0 < banachObstructionConstant q κ := by
  have hC := banachMetricLocalizationConstant_pos (q := q) hκ
  unfold banachObstructionConstant
  positivity

/-- Source exponent 1/q-1/4, with one constant depending only on the
original q,κ. All finite indices n>=2, both m=1,2 and all p>=9 are retained. -/
theorem banach_distortion_lower_on_indices {q κ : ℝ}
    (hq : 2 ≤ q) (hq4 : q < 4) (hκ : 0 < κ) (h : HasPowerConvexity E q κ)
    {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (F : Point m → E) {D s : ℝ} (hs : 0 < s)
    (hmap : ∀ g ∈ wordBall m n, ∀ k ∈ wordBall m n,
      s * orbitDistance p n g k ≤ ‖F k - F g‖ ∧
        ‖F k - F g‖ ≤ D * s * orbitDistance p n g k) :
    banachObstructionConstant q κ * Real.log (n : ℝ)^(1 / q - 1 / 4) ≤ D := by
  have hD1 := orbit_embedding_distortion_ge_one hp hm hn F hs hmap
  have hD : 0 ≤ D := by linarith
  have hq0 : 0 < q := by linarith
  have hlog := log_nat_pos hn
  have hC := banachMetricLocalizationConstant_pos (q := q) hκ
  have hCroot : 0 < (banachMetricLocalizationConstant q κ)^(1 / q) :=
    Real.rpow_pos_of_pos hC _
  have hK : 0 < 4096 + (banachMetricLocalizationConstant q κ)^(1 / q) := by positivity
  have hβ : 0 ≤ 1 / q - 1 / 4 := by
    have : 1 / 4 ≤ (1 : ℝ) / q := (div_le_div_iff₀ (by norm_num) hq0).mpr (by linarith)
    linarith
  have hβ1 : 1 / q - 1 / 4 ≤ 1 := by
    have : (1 : ℝ) / q ≤ 1 := (div_le_iff₀ hq0).mpr (by linarith)
    linarith
  rw [banachObstructionConstant, one_div, mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hK).mpr
  by_cases hnlarge : 4096 ≤ n
  · have hR : 1 ≤ n / 32 := by omega
    have hRn : 21 * (n / 32) + 1 ≤ n := by omega
    have hbound := actual_banach_embedding_harmonic_bound hq hκ h hp hm hn hR hRn F hD hs hmap
    have hharm := mul_le_mul_of_nonneg_left (harmonic_floor_square_ge_log hnlarge)
      (Real.rpow_nonneg (sourceEpsilon_pos hn).le q)
    rw [source_epsilon_power_log hn] at hharm
    have hb := Real.rpow_le_rpow (Real.rpow_nonneg hlog.le _) (hharm.trans hbound)
      (show 0 ≤ 1 / q by positivity)
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hD _),
      ← Real.rpow_mul hlog.le, ← Real.rpow_mul hD] at hb
    have he : (1 - q / 4) * (1 / q) = 1 / q - 1 / 4 := by field_simp <;> ring
    have hqq : q * (1 / q) = 1 := by field_simp
    rw [he, hqq, Real.rpow_one] at hb
    have ht : 0 ≤ (4096 : ℝ) * D := by positivity
    nlinarith
  · have hnsmall : (n : ℝ) ≤ 4096 := by exact_mod_cast (show n ≤ 4096 by omega)
    have hlogsmall : Real.log (n : ℝ) ≤ 4096 := by
      have hu := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast (show 0 < n by omega))
      linarith
    have hpow := Real.rpow_le_rpow hlog.le hlogsmall hβ
    have ht : (4096 : ℝ)^(1 / q - 1 / 4) ≤ 4096 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4096) hβ1
    have hCD : 0 ≤ (banachMetricLocalizationConstant q κ)^(1 / q) * D := by positivity
    nlinarith

/-- Arbitrary maps on the actual finite configuration subtype, with
explicit actual Riemannian distances and the exact source unit-pair modulus (also covering trivial targets). -/
theorem source_banach_distortion_lower_pointwise {q κ : ℝ}
    (hq : 2 ≤ q) (hq4 : q < 4) (hκ : 0 < κ)
    (h : HasPowerConvexity E q κ)
    {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (f : orbitConfiguration p m n → E) {D s : ℝ} (hs : 0 < s)
    (hmap : ∀ x y : orbitConfiguration p m n,
      s * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val ≤ ‖f y - f x‖ ∧
      ‖f y - f x‖ ≤ D * s * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val) :
    banachObstructionConstant q κ * Real.log (n : ℝ)^(1 / q - 1 / 4) ≤ D := by
  apply banach_distortion_lower_on_indices hq hq4 hκ h hp hm hn (configurationLift f) hs
  intro g hg k hk
  simpa only [configurationLift_apply f g hg, configurationLift_apply f k hk, orbitDistance,
    orbitElement] using hmap (orbitElement g hg) (orbitElement k hk)


/-- Arbitrary maps on the actual finite configuration subtype, with
explicit actual Riemannian distances and the paper's literal sphere modulus. -/
theorem source_banach_distortion_lower {q κ : ℝ}
    (hq : 2 ≤ q) (hq4 : q < 4) (hκ : 0 < κ)
    (hmod : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → κ * t^q ≤ paperSphereModulus E t)
    {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (f : orbitConfiguration p m n → E) {D s : ℝ} (hs : 0 < s)
    (hmap : ∀ x y : orbitConfiguration p m n,
      s * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val ≤ ‖f y - f x‖ ∧
      ‖f y - f x‖ ≤ D * s * @dist (Space p m) (cartesianMetricSpace p m).toDist x.val y.val) :
    banachObstructionConstant q κ * Real.log (n : ℝ)^(1 / q - 1 / 4) ≤ D := by
  apply banach_distortion_lower_on_indices hq hq4 hκ
    (hasPowerConvexity_of_sphere_modulus hmod) hp hm hn (configurationLift f) hs
  intro g hg k hk
  simpa only [configurationLift_apply f g hg, configurationLift_apply f k hk, orbitDistance,
    orbitElement] using hmap (orbitElement g hg) (orbitElement k hk)

#print axioms actual_banach_embedding_harmonic_bound
#print axioms source_epsilon_power_log
#print axioms banach_distortion_lower_on_indices
#print axioms source_banach_distortion_lower_pointwise
#print axioms source_banach_distortion_lower

end
end RicciVerification.BanachVertical
