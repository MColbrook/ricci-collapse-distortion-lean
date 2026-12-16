module

public import RicciVerification.BanachSphereModulus
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Exact equivalence with the source unit-sphere infimum in every
nontrivial real normed target. In a trivial target Lean's real sInf of the
empty set is zero; the primary pointwise source hypothesis covers that
case vacuously. No extended-real empty-infimum convention is silently used. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.BanachVertical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma paperSphereDeficit_nonempty [Nontrivial E] {t : ℝ} (ht : t ≤ 2) :
    Set.Nonempty {d : ℝ | ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ t ≤ ‖u-v‖ ∧
      d = 1 - ‖(1 / 2 : ℝ) • (u+v)‖} := by
  obtain ⟨u, hu⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 1)
  have hd : ‖u - (-u)‖ = 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ u, norm_smul, hu]
    norm_num
  exact ⟨1, u, -u, hu, by simpa using hu, by rwa [hd], by simp⟩

/-- The nonempty source infimum exactly equals the pointwise sphere
threshold lower-bound formulation, with no change of norm or constants. -/
theorem hasPowerConvexity_iff_sphere_modulus [Nontrivial E] {q κ : ℝ}
    (hq : 0 ≤ q) (hκ : 0 ≤ κ) :
    HasPowerConvexity E q κ ↔
      ∀ t : ℝ, 0 ≤ t → t ≤ 2 → κ*t^q ≤ paperSphereModulus E t := by
  constructor
  · intro h t ht ht2
    apply le_csInf (paperSphereDeficit_nonempty (E := E) ht2)
    rintro d ⟨u,v,hu,hv,htuv,hd⟩
    rw [hd, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    have hb := (hasPowerConvexity_iff_thresholds E hq hκ).mp h t ht ht2 u v hu hv htuv
    nlinarith
  · exact hasPowerConvexity_of_sphere_modulus

/-- Trivial targets satisfy the primary source pair formulation vacuously. -/
theorem hasPowerConvexity_of_subsingleton [Subsingleton E] (q κ : ℝ) :
    HasPowerConvexity E q κ := by
  intro x y hx hy
  have hz : x = 0 := Subsingleton.elim _ _
  simp [hz] at hx

#print axioms paperSphereDeficit_nonempty
#print axioms hasPowerConvexity_iff_sphere_modulus
#print axioms hasPowerConvexity_of_subsingleton

end
end RicciVerification.BanachVertical
