module

public import RicciVerification.BanachScalarQuadratic

/-! The exact scale-invariant scalar quadratic gain for 1<s<=2.
The weight (norm(u)+norm(v))^(s-2) is retained, including the zero pair;
no unproved scalar or Lp convexity inequality is among the hypotheses. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.BanachVertical
noncomputable section

/-- Genuine weighted midpoint gain, applicable pointwise to real or
complex Ls functions. Its subsequent integral lower bound needs Hölder. -/
theorem scalar_weighted_quadratic_gain {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) (u v : V) :
    (s*(s-1)/8)*‖u-v‖^2*(‖u‖+‖v‖)^(s-2) ≤
      (‖u‖^s+‖v‖^s)/2 - (‖u+v‖/2)^s := by
  let R := ‖u‖+‖v‖
  have hR0 : 0 ≤ R := add_nonneg (norm_nonneg _) (norm_nonneg _)
  by_cases hz : R = 0
  · have hu0 : u = 0 := norm_eq_zero.mp (by dsimp [R] at hz; linarith [norm_nonneg u,norm_nonneg v])
    have hv0 : v = 0 := norm_eq_zero.mp (by dsimp [R] at hz; linarith [norm_nonneg u,norm_nonneg v])
    simp [hu0,hv0,Real.zero_rpow (show s ≠ 0 by linarith)]
  have hR : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hz)
  have hnorm (w : V) : ‖R⁻¹ • w‖ = ‖w‖/R := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    ring
  have hu : ‖R⁻¹ • u‖ ≤ 1 := by
    rw [hnorm]
    apply (div_le_one hR).mpr
    dsimp [R]
    linarith [norm_nonneg v]
  have hv : ‖R⁻¹ • v‖ ≤ 1 := by
    rw [hnorm]
    apply (div_le_one hR).mpr
    dsimp [R]
    linarith [norm_nonneg u]
  have hg := scalar_unit_quadratic_gain hs hs2 (R⁻¹ • u) (R⁻¹ • v) hu hv
  rw [← smul_sub,← smul_add,hnorm,hnorm,hnorm,hnorm] at hg
  have hp : 0 < R^s := Real.rpow_pos_of_pos hR s
  have hscaled := mul_le_mul_of_nonneg_right hg hp.le
  have hdiff : R^(s-2) = R^s/R^2 := by
    rw [Real.rpow_sub hR]
    norm_num
  have hmid : (‖u+v‖/R/2)^s = (‖u+v‖/2)^s/R^s := by
    have he : ‖u+v‖/R/2 = (‖u+v‖/2)/R := by ring
    rw [he,Real.div_rpow (by positivity) hR.le]
  rw [Real.div_rpow (norm_nonneg _) hR.le,
    Real.div_rpow (norm_nonneg _) hR.le,hmid,div_pow] at hscaled
  change (s*(s-1)/8)*‖u-v‖^2*R^(s-2) ≤ _
  calc
    _ = ((s*(s-1)/8)*(‖u-v‖^2/R^2))*R^s := by rw [hdiff]; ring
    _ ≤ _ := hscaled
    _ = _ := by field_simp [hp.ne'] <;> ring

#print axioms scalar_weighted_quadratic_gain

end
end RicciVerification.BanachVertical
