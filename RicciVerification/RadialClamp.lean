module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A genuinely smooth approximation of r ↦ max(delta,abs r).
Its derivative has absolute value at most one, and its values dominate
both abs r and delta. This is pure scalar calculus for the later actual
radial retraction; no metric or distance conclusion is assumed. -/
@[expose] public section
open Filter
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.RadialSmoothing
noncomputable section

 def clampGap (ε δ r : ℝ) : ℝ := Real.sqrt ((r^2-δ^2)^2+ε)
 def clampSquare (ε δ r : ℝ) : ℝ := (r^2+δ^2+clampGap ε δ r)/2
 def clampRadius (ε δ r : ℝ) : ℝ := Real.sqrt (clampSquare ε δ r)
 def clampDerivative (ε δ r : ℝ) : ℝ :=
    r*(1+(r^2-δ^2)/clampGap ε δ r)/(2*clampRadius ε δ r)

 theorem clampGap_pos {ε : ℝ} (hε : 0 < ε) (δ r : ℝ) : 0 < clampGap ε δ r :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hε)

 theorem clampGap_abs_le {ε : ℝ} (hε : 0 ≤ ε) (δ r : ℝ) :
    |r^2-δ^2|≤clampGap ε δ r := by
  rw [←Real.sqrt_sq_eq_abs (r^2-δ^2)]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hε)

 theorem clampSquare_bounds {ε : ℝ} (hε : 0 ≤ ε) (δ r : ℝ) :
    r^2≤clampSquare ε δ r ∧ δ^2≤clampSquare ε δ r := by
  have h := clampGap_abs_le hε δ r
  have h1 := (le_abs_self (r^2-δ^2)).trans h
  have h2 := (neg_le_abs (r^2-δ^2)).trans h
  dsimp only [clampSquare]
  constructor <;> linarith

 theorem clampSquare_pos {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (r : ℝ) :
    0 < clampSquare ε δ r :=
    (sq_pos_of_pos hδ).trans_le (clampSquare_bounds hε δ r).2

 theorem clampRadius_pos {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (r : ℝ) :
    0 < clampRadius ε δ r := Real.sqrt_pos.mpr (clampSquare_pos hε hδ r)

 theorem clampRadius_ge_abs {ε : ℝ} (hε : 0 ≤ ε) (δ r : ℝ) :
    |r|≤clampRadius ε δ r := by
  rw [←Real.sqrt_sq_eq_abs r]
  exact Real.sqrt_le_sqrt (clampSquare_bounds hε δ r).1

 theorem clampRadius_ge_delta {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (r : ℝ) :
    δ≤clampRadius ε δ r := by
  calc
    δ = Real.sqrt (δ^2) := (Real.sqrt_sq hδ).symm
    _ ≤ _ := Real.sqrt_le_sqrt (clampSquare_bounds hε δ r).2

 theorem clampGap_abs_lt {ε : ℝ} (hε : 0 < ε) (δ r : ℝ) :
    |r^2-δ^2|<clampGap ε δ r := by
  calc
    _ = Real.sqrt ((r^2-δ^2)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ < _ := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

 theorem clampRadius_gt_delta {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (r : ℝ) :
    δ<clampRadius ε δ r := by
  have hG := clampGap_abs_lt hε δ r
  have hN := neg_le_abs (r^2-δ^2)
  have hS : δ^2<clampSquare ε δ r := by dsimp only [clampSquare];linarith
  calc
    δ = Real.sqrt (δ^2) := (Real.sqrt_sq hδ.le).symm
    _ < _ := Real.sqrt_lt_sqrt (sq_nonneg δ) hS
 theorem clampGap_hasDerivAt {ε : ℝ} (hε : 0 < ε) (δ r : ℝ) :
    HasDerivAt (clampGap ε δ) (2*r*(r^2-δ^2)/clampGap ε δ r) r := by
  have h := (((((hasDerivAt_id r).pow 2).sub_const (δ^2)).pow 2).add_const ε).sqrt
    (show (r^2-δ^2)^2+ε ≠ 0 from (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne')
  simp only [Pi.pow_apply,Pi.add_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at h
  convert h using 1
  · rfl
  · dsimp only [clampGap]
    field_simp

 theorem clampRadius_hasDerivAt {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (r : ℝ) :
    HasDerivAt (clampRadius ε δ) (clampDerivative ε δ r) r := by
  have h := (((((hasDerivAt_id r).pow 2).add_const (δ^2)).add
    (clampGap_hasDerivAt hε δ r)).div_const 2).sqrt
      (show clampSquare ε δ r ≠ 0 from (clampSquare_pos hε.le hδ r).ne')
  simp only [Pi.pow_apply,Pi.add_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at h
  convert h using 1
  · rfl
  · dsimp only [clampDerivative,clampRadius,clampSquare]
    field_simp

 theorem clampDerivative_abs_le_one {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (r : ℝ) :
    |clampDerivative ε δ r|≤1 := by
  have hD := clampGap_pos hε δ r
  have hP := clampRadius_pos hε.le hδ r
  have ha := clampGap_abs_le hε.le δ r
  have ht0 : 0≤1+(r^2-δ^2)/clampGap ε δ r := by
    have hl := (neg_le_abs (r^2-δ^2)).trans ha
    have h := (le_div_iff₀ hD).mpr (show -1*clampGap ε δ r≤r^2-δ^2 by linarith)
    linarith
  have ht2 : 1+(r^2-δ^2)/clampGap ε δ r≤2 := by
    have hu := (le_abs_self (r^2-δ^2)).trans ha
    have h := (div_le_iff₀ hD).mpr (show r^2-δ^2≤1*clampGap ε δ r by simpa using hu)
    linarith
  have hprod := mul_le_mul_of_nonneg_left ht2 (abs_nonneg r)
  have hbound := clampRadius_ge_abs hε.le δ r
  unfold clampDerivative
  rw [abs_div,abs_mul,abs_of_nonneg ht0,abs_of_pos (mul_pos (by norm_num) hP)]
  apply (div_le_one (mul_pos (by norm_num) hP)).mpr
  nlinarith only [hprod,hbound]

 theorem clampRadius_contDiff {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (clampRadius ε δ) := by
  have h1 : ContDiff ℝ ∞ (fun r : ℝ => (r^2-δ^2)^2+ε) :=
    (((contDiff_id.pow 2).sub contDiff_const).pow 2).add contDiff_const
  have h2 : ContDiff ℝ ∞ (clampGap ε δ) :=
    h1.sqrt (fun r => (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne')
  have h3 : ContDiff ℝ ∞ (clampSquare ε δ) :=
    ((((contDiff_id.pow 2).add contDiff_const).add h2).div_const 2)
  exact h3.sqrt (fun r => (clampSquare_pos hε.le hδ r).ne')

 theorem clampRadius_zero {δ : ℝ} (hδ : 0 ≤ δ) (r : ℝ) :
    clampRadius 0 δ r=max δ |r| := by
  have hg : clampGap 0 δ r=|r^2-δ^2| := by simp [clampGap,Real.sqrt_sq_eq_abs]
  rcases le_total δ |r| with h | h
  · have hs : δ^2≤r^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ hδ (abs_nonneg r)).mpr h
    rw [clampRadius,clampSquare,hg,abs_of_nonneg (sub_nonneg.mpr hs),max_eq_right h]
    rw [show (r^2+δ^2+(r^2-δ^2))/2=r^2 by ring,Real.sqrt_sq_eq_abs]
  · have hs : r^2≤δ^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg r) hδ).mpr h
    rw [clampRadius,clampSquare,hg,abs_of_nonpos (sub_nonpos.mpr hs),max_eq_left h]
    rw [show (r^2+δ^2+ -(r^2-δ^2))/2=δ^2 by ring,Real.sqrt_sq hδ]

 theorem clampRadius_tendsto {δ : ℝ} (hδ : 0 ≤ δ) (r : ℝ) :
    Tendsto (fun ε : ℝ => clampRadius ε δ r) (𝓝 0) (𝓝 (max δ |r|)) := by
  have hc : Continuous (fun ε : ℝ => clampRadius ε δ r) := by
    unfold clampRadius clampSquare clampGap
    fun_prop
  simpa only [clampRadius_zero hδ] using hc.tendsto 0

#print axioms clampSquare_bounds
#print axioms clampRadius_gt_delta
#print axioms clampRadius_hasDerivAt
#print axioms clampDerivative_abs_le_one
#print axioms clampRadius_contDiff
#print axioms clampRadius_tendsto

end
end RicciVerification.RadialSmoothing