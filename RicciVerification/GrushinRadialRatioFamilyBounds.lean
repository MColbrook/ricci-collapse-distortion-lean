module

public import RicciVerification.GrushinRadialRatioBounds

/-! Quantitative parameter dependence of radial ratio maps. The same-vector
bound retains norm(x), and the combined space/parameter bound retains
norm(y). Uniform positive scalar lower bounds pay every denominator.
No global joint Lipschitz bound on an unbounded product is inferred. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace Z]

 theorem radialRatioRescale_parameter_difference (f g : Z→E→ℝ) {U l P Q : ℝ}
    (hU : 0≤U) (hl : 0<l) (hP : 0≤P) (hQ : 0≤Q)
    (hf : ∀z x,|f z x|≤U*‖x‖) (hg : ∀z x,l*‖x‖≤g z x)
    (hfm : ∀z w x,|f z x-f w x|≤P*dist z w*‖x‖)
    (hgm : ∀z w x,|g z x-g w x|≤Q*dist z w*‖x‖)
    (z w : Z) (x : E) :
    ‖radialRatioRescale (f z) (g z) x-radialRatioRescale (f w) (g w) x‖≤
      (P/l+(U/l)*(Q/l))*dist z w*‖x‖ := by
  by_cases hx : x=0
  · subst x
    simp [radialRatioRescale]
  · let az := f z x/g z x
    let aw := f w x/g w x
    let D := dist z w
    have hgz : 0<g z x := (mul_pos hl (norm_pos_iff.mpr hx)).trans_le (hg z x)
    have hgw : 0<g w x := (mul_pos hl (norm_pos_iff.mpr hx)).trans_le (hg w x)
    have haw : |aw|≤U/l := radialRatio_abs_bound hU hl (norm_pos_iff.mpr hx) (hf w x) (hg w x)
    have hrx : ‖x‖/g z x≤1/l := by
      apply (div_le_div_iff₀ hgz hl).2
      nlinarith only [hg z x]
    have hfD : |f z x-f w x|≤P*D*‖x‖ := hfm z w x
    have hgD : |g w x-g z x|≤Q*D*‖x‖ := by
      simpa only [D,dist_comm w z] using hgm w z x
    have he : az-aw=(f z x-f w x+aw*(g w x-g z x))/g z x := by
      dsimp only [az,aw]
      field_simp [hgz.ne',hgw.ne'] <;> ring
    have ha : |az-aw|≤(|f z x-f w x|+|aw| * |g w x-g z x|)/g z x := by
      rw [he,abs_div,abs_of_pos hgz]
      apply div_le_div_of_nonneg_right _ hgz.le
      simpa only [abs_mul] using abs_add_le (f z x-f w x) (aw*(g w x-g z x))
    have hsum : |f z x-f w x|+|aw| * |g w x-g z x|≤P*D*‖x‖+(U/l)*(Q*D*‖x‖) :=
      add_le_add hfD (mul_le_mul haw hgD (abs_nonneg _) (div_nonneg hU hl.le))
    change ‖az • x-aw • x‖≤(P/l+(U/l)*(Q/l))*D*‖x‖
    rw [←sub_smul,norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ ((|f z x-f w x|+|aw| * |g w x-g z x|)/g z x)*‖x‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg x)
      _ = (|f z x-f w x|+|aw| * |g w x-g z x|)*(‖x‖/g z x) := by ring
      _ ≤ (P*D*‖x‖+(U/l)*(Q*D*‖x‖))*(1/l) := mul_le_mul hsum hrx
        (div_nonneg (norm_nonneg x) hgz.le) (by dsimp only [D];positivity)
      _ = _ := by ring

 theorem radialRatioRescale_joint_difference (f g : Z→E→ℝ) {U V l P Q : ℝ}
    (hU : 0≤U) (hV : 0≤V) (hl : 0<l) (hP : 0≤P) (hQ : 0≤Q)
    (hf0 : ∀z,f z 0=0) (hg : ∀z x,l*‖x‖≤g z x)
    (hfd : ∀z x y,|f z x-f z y|≤U*‖x-y‖) (hgd : ∀z x y,|g z x-g z y|≤V*‖x-y‖)
    (hfm : ∀z w x,|f z x-f w x|≤P*dist z w*‖x‖)
    (hgm : ∀z w x,|g z x-g w x|≤Q*dist z w*‖x‖)
    (z w : Z) (x y : E) :
    ‖radialRatioRescale (f z) (g z) x-radialRatioRescale (f w) (g w) y‖≤
      (2*(U/l)+(U/l)*(V/l))*‖x-y‖+(P/l+(U/l)*(Q/l))*dist z w*‖y‖ := by
  have hf (p : Z) (u : E) : |f p u|≤U*‖u‖ := by
    have h := hfd p u 0
    simpa only [hf0 p,sub_zero] using h
  have hspace := radialRatioRescale_difference (f z) (g z) hU hV hl (hf0 z) (hg z) (hfd z) (hgd z) x y
  have hheight := radialRatioRescale_parameter_difference f g hU hl hP hQ hf hg hfm hgm z w y
  calc
    _ = ‖(radialRatioRescale (f z) (g z) x-radialRatioRescale (f z) (g z) y)+
        (radialRatioRescale (f z) (g z) y-radialRatioRescale (f w) (g w) y)‖ := by congr 1;abel
    _ ≤ ‖radialRatioRescale (f z) (g z) x-radialRatioRescale (f z) (g z) y‖+
      ‖radialRatioRescale (f z) (g z) y-radialRatioRescale (f w) (g w) y‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hspace hheight

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.radialRatioRescale_parameter_difference
#print axioms RicciVerification.Grushin.Wu.radialRatioRescale_joint_difference
