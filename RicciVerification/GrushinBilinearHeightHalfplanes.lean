module

public import RicciVerification.GrushinBendAlgebra

/-! Exact linear half-plane descriptions of the ORIGINAL inverse height.
On the literal reference L the actual scalar order is equivalent to the
sign of one affine function. A height band is therefore preserved by any
convex combination that remains inside L. Remaining-inside-L is explicitly
required: the L itself is not claimed convex, and no global tube section or
framed shell follows from these local scalar identities. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace RicciVerification.Grushin.Wu

def referenceHeightSide (t y z : ℝ) : ℝ :=
  if t≤7/2 then (7/2)*z-t*(7/2-y) else (7-t)*z-(7/2)*(7/2-y)

/-- Both weak orders, including exact threshold equality and the corner seam. -/
theorem unbendS_side_comparisons {y z t : ℝ} (h : InLRectangle y z)
    (ht0 : 0≤t) (ht7 : t≤7) :
    (unbendS y z≤t ↔ referenceHeightSide t y z≤0) ∧
      (t≤unbendS y z ↔ 0≤referenceHeightSide t y z) := by
  have hz0 : 0≤z := by rcases h with h | h <;> linarith [h.2.2.1]
  have hyH : y≤7/2 := by rcases h with h | h <;> linarith [h.2.1]
  have hD := (unbendA_bounds h).2.2
  by_cases ht : t≤7/2
  · rw [referenceHeightSide,if_pos ht]
    by_cases hrel : y+z≤7/2
    · have hA : unbendA y z=y := min_eq_left (by linarith)
      rw [hA] at hD
      have hd : 0<7/2-y := by linarith
      rw [unbendS,hA,max_eq_right (by linarith : y+z-7/2≤0),add_zero]
      constructor
      · rw [div_le_iff₀ hd]
        constructor <;> intro hh <;> linarith
      · rw [le_div_iff₀ hd]
        constructor <;> intro hh <;> linarith
    · have hA : unbendA y z=7/2-z := min_eq_right (by linarith)
      have hz : 0<z := by linarith
      have hm0 := mul_nonneg (show 0≤7/2-t by linarith) hz0
      have hm1 := mul_nonneg (show 0≤7/2-t by linarith) (show 0≤7/2-y by linarith)
      have hS : t<unbendS y z := by
        rw [unbendS,hA,max_eq_left (by linarith : 0≤y+z-7/2),
          show (7/2 : ℝ)-(7/2-z)=z by ring,lt_div_iff₀ hz]
        nlinarith
      have hF : 0<(7/2)*z-t*(7/2-y) := by nlinarith
      constructor <;> constructor <;> intro hh <;> linarith
  · rw [referenceHeightSide,if_neg ht]
    by_cases hrel : y+z≤7/2
    · have hA : unbendA y z=y := min_eq_left (by linarith)
      rw [hA] at hD
      have hd : 0<7/2-y := by linarith
      have hm0 := mul_nonneg (show 0≤t-7/2 by linarith) hd.le
      have hm1 := mul_nonneg (show 0≤t-7/2 by linarith) hz0
      have hS : unbendS y z<t := by
        rw [unbendS,hA,max_eq_right (by linarith : y+z-7/2≤0),add_zero,div_lt_iff₀ hd]
        nlinarith
      have hF : (7-t)*z-(7/2)*(7/2-y)<0 := by
        have hs : 0<t-7/2 := by linarith
        have hprod := mul_pos hs hd
        nlinarith [mul_nonneg (sub_nonneg.mpr hrel) (by norm_num : (0 : ℝ)≤7/2)]
      constructor <;> constructor <;> intro hh <;> linarith
    · have hA : unbendA y z=7/2-z := min_eq_right (by linarith)
      have hz : 0<z := by linarith
      rw [unbendS,hA,max_eq_left (by linarith : 0≤y+z-7/2),
        show (7/2 : ℝ)-(7/2-z)=z by ring]
      constructor
      · rw [div_le_iff₀ hz]
        constructor <;> intro hh <;> nlinarith
      · rw [le_div_iff₀ hz]
        constructor <;> intro hh <;> nlinarith

 theorem referenceHeightSide_affine (t y z y' z' a b : ℝ) (hab : a+b=1) :
    referenceHeightSide t (a*y+b*y') (a*z+b*z')=
      a*referenceHeightSide t y z+b*referenceHeightSide t y' z' := by
  unfold referenceHeightSide
  by_cases ht : t≤7/2
  · simp only [if_pos ht]
    calc
      _ = a*((7/2)*z-t*(7/2-y))+b*((7/2)*z'-t*(7/2-y'))+
          ((7/2)*t)*(a+b-1) := by ring
      _ = _ := by rw [hab];ring
  · simp only [if_neg ht]
    calc
      _ = a*((7-t)*z-(7/2)*(7/2-y))+b*((7-t)*z'-(7/2)*(7/2-y'))+
          ((7/2)*(7/2))*(a+b-1) := by ring
      _ = _ := by rw [hab];ring

/-- Height bands impose only two affine sign constraints INSIDE the actual
L domain. This does not discard the essential domain-membership premise. -/
theorem unbendS_band_convex_within_L {y z y' z' lo hi a b : ℝ}
    (h : InLRectangle y z) (h' : InLRectangle y' z')
    (hm : InLRectangle (a*y+b*y') (a*z+b*z'))
    (hlo : lo∈Icc (0 : ℝ) 7) (hhi : hi∈Icc (0 : ℝ) 7)
    (hS : unbendS y z∈Icc lo hi) (hS' : unbendS y' z'∈Icc lo hi)
    (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    unbendS (a*y+b*y') (a*z+b*z')∈Icc lo hi := by
  have hlo0 := (unbendS_side_comparisons h hlo.1 hlo.2).2.mp hS.1
  have hlo1 := (unbendS_side_comparisons h' hlo.1 hlo.2).2.mp hS'.1
  have hhi0 := (unbendS_side_comparisons h hhi.1 hhi.2).1.mp hS.2
  have hhi1 := (unbendS_side_comparisons h' hhi.1 hhi.2).1.mp hS'.2
  constructor
  · apply (unbendS_side_comparisons hm hlo.1 hlo.2).2.mpr
    rw [referenceHeightSide_affine lo y z y' z' a b hab]
    exact add_nonneg (mul_nonneg ha hlo0) (mul_nonneg hb hlo1)
  · apply (unbendS_side_comparisons hm hhi.1 hhi.2).1.mpr
    rw [referenceHeightSide_affine hi y z y' z' a b hab]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hhi0) (mul_nonpos_of_nonneg_of_nonpos hb hhi1)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.unbendS_side_comparisons
#print axioms RicciVerification.Grushin.Wu.referenceHeightSide_affine
#print axioms RicciVerification.Grushin.Wu.unbendS_band_convex_within_L
