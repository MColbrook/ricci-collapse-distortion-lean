module

public import RicciVerification.UniformConvexityGlobal
public import TauCeti.Analysis.Normed.Lp.Finsupp

/-! The exact derived midpoint q-power potential lifts to the actual Banach
sequence space lp by summing the pointwise inequality. The lp norm-power
identity and summability are reused from pinned Mathlib/Tau Ceti. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped ENNReal
namespace RicciVerification.BanachVertical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def HasMidpointPowerGain (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q c : ℝ) : Prop :=
  ∀ x y : V, (‖x + y‖ / 2)^q + c * ‖x - y‖^q ≤ (‖x‖^q + ‖y‖^q) / 2

theorem source_midpointPowerGain {q κ : ℝ} (hq : 2 ≤ q) (hκ : 0 < κ)
    (h : HasPowerConvexity E q κ) : HasMidpointPowerGain E q (powerConvexityConstant q κ) :=
  powerConvexity_global_midpoint hq hκ h

/-- The actual lp norm inherits the same midpoint potential coefficient;
no equivalent norm or conclusion-record field is introduced. -/
theorem midpointPowerGain_lp {I : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {q c : ℝ} (hq : 0 < q) (hp : p.toReal = q) (h : HasMidpointPowerGain E q c) :
    HasMidpointPowerGain (lp (fun _ : I => E) p) q c := by
  intro u v
  have hpr : 0 < p.toReal := by simpa only [hp] using hq
  have hsum (w : lp (fun _ : I => E) p) : Summable (fun i => ‖w i‖^q) := by
    simpa only [hp] using (lp.memℓp w).summable hpr
  have hnorm (w : lp (fun _ : I => E) p) : (∑' i, ‖w i‖^q) = ‖w‖^q := by
    simpa only [hp] using (lp.norm_rpow_eq_tsum hpr w).symm
  let w : lp (fun _ : I => E) p := (1 / 2 : ℝ) • (u + v)
  have hw : ‖w‖ = ‖u + v‖ / 2 := by
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  have hpoint (i : I) : ‖w i‖^q + c * ‖(u - v) i‖^q ≤ (‖u i‖^q + ‖v i‖^q) / 2 := by
    have hi := h (u i) (v i)
    have hwi : ‖w i‖ = ‖u i + v i‖ / 2 := by
      change ‖(1 / 2 : ℝ) • (u i + v i)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    simpa only [hwi, lp.coeFn_sub, Pi.sub_apply] using hi
  have hs := Summable.tsum_le_tsum hpoint
    ((hsum w).add ((hsum (u - v)).mul_left c)) (((hsum u).add (hsum v)).div_const 2)
  rw [(hsum w).tsum_add ((hsum (u - v)).mul_left c), (hsum (u - v)).tsum_mul_left c,
    tsum_div_const, (hsum u).tsum_add (hsum v), hnorm w, hnorm (u - v), hnorm u, hnorm v, hw] at hs
  exact hs

theorem source_midpointPowerGain_lp {I : Type*} {q κ : ℝ}
    (hq : 2 ≤ q) (hκ : 0 < κ) (h : HasPowerConvexity E q κ)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    HasMidpointPowerGain (lp (fun _ : I => E) (ENNReal.ofReal q)) q (powerConvexityConstant q κ) := by
  exact midpointPowerGain_lp (by linarith) (ENNReal.toReal_ofReal (by linarith))
    (source_midpointPowerGain hq hκ h)

#print axioms midpointPowerGain_lp
#print axioms source_midpointPowerGain_lp

end
end RicciVerification.BanachVertical
