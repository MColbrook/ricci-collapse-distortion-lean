module

public import RicciVerification.BanachVerticalGlobal

/-! Literal unit-SPHERE modulus from source TeX lines 335--342. This is
not Tau Ceti's closed-unit-ball modulus. The source lower bound implies
our pointwise sphere hypothesis by evaluating the infimum at the given
unit pair; boundedness below is proved by the triangle inequality. No
nontriviality or finite-dimensional target assumption is added. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped ENNReal
namespace RicciVerification.BanachVertical
noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def paperSphereModulus (t : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ t ≤ ‖u - v‖ ∧
    d = 1 - ‖(1 / 2 : ℝ) • (u + v)‖}

variable {E}

lemma paperSphereModulus_le_deficit {t : ℝ} {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : t ≤ ‖x - y‖) :
    paperSphereModulus E t ≤ 1 - ‖(1 / 2 : ℝ) • (x + y)‖ := by
  unfold paperSphereModulus
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro d ⟨u, v, hu, hv, ht, hd⟩
    rw [hd, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hn := norm_add_le u v
    rw [hu, hv] at hn
    linarith
  · exact ⟨x, y, hx, hy, hxy, rfl⟩

/-- The original real unit-sphere modulus lower bound yields the exact
pointwise source modulus used by the completed analytic proof. -/
theorem hasPowerConvexity_of_sphere_modulus {q κ : ℝ}
    (hmod : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → κ * t^q ≤ paperSphereModulus E t) :
    HasPowerConvexity E q κ := by
  intro x y hx hy
  have hD0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hD2 : ‖x - y‖ ≤ 2 := by
    have hn := norm_sub_le x y
    rw [hx, hy] at hn
    linarith
  have hδ := hmod ‖x - y‖ hD0 hD2
  have hpair := paperSphereModulus_le_deficit hx hy (le_refl ‖x - y‖)
  have he : 1 - ‖(1 / 2 : ℝ) • (x + y)‖ = 1 - ‖x + y‖ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  rw [he] at hpair
  exact hδ.trans hpair

/-- Full genuine global vertical inequality with the paper's literal
unit-sphere modulus hypothesis and exact fractional central weight. -/
theorem source_banach_vertical_of_modulus [CompleteSpace E] {q κ : ℝ}
    (hq : 2 ≤ q) (hκ : 0 < κ)
    (hmod : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → κ * t^q ≤ paperSphereModulus E t)
    (f : Lattice.Point 1 →₀ E) :
    Summable (fun k : ℕ =>
      (∑' g : Lattice.Point 1, ‖f (g * Lattice.central 1 ((k + 1 : ℕ) : ℤ)) - f g‖^q) /
        ((k + 1 : ℕ) : ℝ)^(1 + q / 2)) ∧
    (∑' k : ℕ,
      (∑' g : Lattice.Point 1, ‖f (g * Lattice.central 1 ((k + 1 : ℕ) : ℤ)) - f g‖^q) /
        ((k + 1 : ℕ) : ℝ)^(1 + q / 2)) ≤ verticalPowerConstant q κ *
      ((∑' g : Lattice.Point 1, ‖f (g * (Lattice.Letter.xPos (0 : Fin 1)).value) - f g‖^q) +
        (∑' g : Lattice.Point 1, ‖f (g * (Lattice.Letter.yPos (0 : Fin 1)).value) - f g‖^q)) :=
  source_banach_vertical_inequality hq hκ (hasPowerConvexity_of_sphere_modulus hmod) f

#print axioms paperSphereModulus_le_deficit
#print axioms hasPowerConvexity_of_sphere_modulus
#print axioms source_banach_vertical_of_modulus

end
end RicciVerification.BanachVertical
