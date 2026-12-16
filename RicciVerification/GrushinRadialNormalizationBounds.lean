module

public import RicciVerification.GrushinRadialRatioFamilyBounds
public import Mathlib.Analysis.Normed.Module.Normalize

/-! True quantitative radial normalization away from zero. The canonical
NormedSpace.normalize is reused from Mathlib, Ilmārs Cīrulis and Alex Meiburg
(2025), Apache-2.0. The lower norm margin is explicit at BOTH endpoints.
No global Lipschitz bound at zero or comparison of endpoint norms is used. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

 theorem normalize_reciprocal_formula (x : E) :
    NormedSpace.normalize x=(1/‖x‖) • x := by rw [NormedSpace.normalize,one_div]

 theorem normalize_norm_difference {ρ : ℝ} (hρ : 0<ρ) (x y : E)
    (hx : ρ≤‖x‖) (hy : ρ≤‖y‖) :
    ‖NormedSpace.normalize x-NormedSpace.normalize y‖≤(2/ρ)*‖x-y‖ := by
  have hnx : 0<‖x‖ := hρ.trans_le hx
  have hny : 0<‖y‖ := hρ.trans_le hy
  let D := ‖x-y‖
  have he : 1/‖x‖-1/‖y‖=(‖y‖-‖x‖)/(‖x‖*‖y‖) := by
    field_simp [hnx.ne',hny.ne'] <;> ring
  have hsecond : |1/‖x‖-1/‖y‖| * ‖y‖=|‖y‖-‖x‖|/‖x‖ := by
    rw [he,abs_div,abs_of_pos (mul_pos hnx hny)]
    field_simp [hnx.ne',hny.ne'] <;> ring
  have hnorm : |‖y‖-‖x‖|≤D := by
    simpa only [D,norm_sub_rev y x] using abs_norm_sub_norm_le y x
  have hdiv : D/‖x‖≤D/ρ := div_le_div_of_nonneg_left (norm_nonneg _) hρ hx
  rw [normalize_reciprocal_formula,normalize_reciprocal_formula]
  rw [show (1/‖x‖) • x-(1/‖y‖) • y=
      (1/‖x‖) • (x-y)+(1/‖x‖-1/‖y‖) • y by rw [smul_sub,sub_smul];abel]
  calc
    _ ≤ ‖(1/‖x‖) • (x-y)‖+‖(1/‖x‖-1/‖y‖) • y‖ := norm_add_le _ _
    _ = D/‖x‖+|‖y‖-‖x‖|/‖x‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos (div_pos (by norm_num) hnx),hsecond]
      dsimp only [D]
      ring
    _ ≤ D/‖x‖+D/‖x‖ := add_le_add (le_refl _) (div_le_div_of_nonneg_right hnorm hnx.le)
    _ ≤ D/ρ+D/ρ := add_le_add hdiv hdiv
    _ = _ := by ring

 theorem normalize_dist_bound {ρ : ℝ} (hρ : 0<ρ) (x y : E)
    (hx : ρ≤‖x‖) (hy : ρ≤‖y‖) :
    dist (NormedSpace.normalize x) (NormedSpace.normalize y)≤(2/ρ)*dist x y := by
  simpa only [dist_eq_norm] using normalize_norm_difference hρ x y hx hy

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.normalize_reciprocal_formula
#print axioms RicciVerification.Grushin.Wu.normalize_norm_difference
#print axioms RicciVerification.Grushin.Wu.normalize_dist_bound
