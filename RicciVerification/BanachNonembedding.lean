module

public import RicciVerification.BanachDistortion
public import RicciVerification.HilbertNonembedding

/-! Actual quasi-isometric obstruction for arbitrary source power-convex
Banach targets with 2<=q<4. The already checked actual separation is
reused, and the finite q-obstruction supplies the divergent lower bound.
Every domain metric is the constructed source Riemannian metric. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Filter
namespace RicciVerification.BanachVertical
noncomputable section
open Lattice HilbertVertical Cartesian Cartesian.Orbit

theorem source_no_quasi_isometric_banach {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {q κ : ℝ} (hq : 2 ≤ q) (hq4 : q < 4) (hκ : 0 < κ)
    (h : HasPowerConvexity H q κ)
    {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    ¬ ∃ (f : Space p m → H) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      ∀ x y, @dist (Space p m) (cartesianMetricSpace p m).toDist x y / A - B ≤ ‖f y - f x‖ ∧
        ‖f y - f x‖ ≤ A * @dist (Space p m) (cartesianMetricSpace p m).toDist x y + B := by
  let E : ℕ → Set (Space p m) := fun n => orbitConfiguration p m (n + 2)
  let lower : ℕ → ℝ := fun n => banachObstructionConstant q κ * Real.log ((n + 2 : ℕ) : ℝ)^(1 / q - 1 / 4)
  have hnat : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hsepLimit : Tendsto (fun n : ℕ => Real.sqrt ((n + 2 : ℕ) : ℝ) / 30000) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) (Real.tendsto_sqrt_atTop.comp hnat)
  have hdiv : Tendsto lower atTop atTop :=
    Tendsto.const_mul_atTop (banachObstructionConstant_pos (q := q) hκ)
      ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / q - 1 / 4 from by
        have hq0 : 0 < q := by linarith
        have ht : (1 : ℝ) / 4 < 1 / q := (div_lt_div_iff₀ (by norm_num) hq0).mpr (by linarith)
        linarith)).comp (Real.tendsto_log_atTop.comp hnat))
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
    apply banach_distortion_lower_on_indices hq hq4 hκ h hp hm (by omega : 2 ≤ n + 2)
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


/-- The same actual no-quasi-isometry conclusion with the literal source
unit-sphere modulus lower bound. -/
theorem source_no_quasi_isometric_banach_of_modulus {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {q κ : ℝ} (hq : 2 ≤ q) (hq4 : q < 4) (hκ : 0 < κ)
    (hmod : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → κ * t^q ≤ paperSphereModulus H t)
    {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    ¬ ∃ (f : Space p m → H) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      ∀ x y, @dist (Space p m) (cartesianMetricSpace p m).toDist x y / A - B ≤ ‖f y - f x‖ ∧
        ‖f y - f x‖ ≤ A * @dist (Space p m) (cartesianMetricSpace p m).toDist x y + B :=
  source_no_quasi_isometric_banach hq hq4 hκ (hasPowerConvexity_of_sphere_modulus hmod) hp hm

#print axioms source_no_quasi_isometric_banach
#print axioms source_no_quasi_isometric_banach_of_modulus

end
end RicciVerification.BanachVertical
