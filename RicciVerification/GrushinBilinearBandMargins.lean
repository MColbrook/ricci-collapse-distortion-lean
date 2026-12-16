module

public import RicciVerification.GrushinBilinearBandStarshape

/-! Quantitative affine height-band margins for the ORIGINAL reference bend.
The side function is antisymmetric on axis inputs and has a positive
secant gap7/4 on the full source height interval. Coordinate perturbations
cost at most7D. This pays a uniform eta margin at every point within eta/100
in each reference coordinate, away from clipped endpoint bands.
No physical child-interface, full radial or framed-shell claim is made. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace RicciVerification.Grushin.Wu

 theorem referenceHeightSide_axis_swap (t s : ℝ) :
    referenceHeightSide t (referenceAxisPoint s).1 (referenceAxisPoint s).2=
      -referenceHeightSide s (referenceAxisPoint t).1 (referenceAxisPoint t).2 := by
  by_cases ht : t≤7/2
  · by_cases hs : s≤7/2
    · rw [referenceAxisPoint_lower hs,referenceAxisPoint_lower ht]
      simp only [Prod.fst,Prod.snd,referenceHeightSide,if_pos ht,if_pos hs]
      ring
    · rw [referenceAxisPoint_upper (le_of_not_ge hs),referenceAxisPoint_lower ht]
      simp only [Prod.fst,Prod.snd,referenceHeightSide,if_pos ht,if_neg hs]
      ring
  · by_cases hs : s≤7/2
    · rw [referenceAxisPoint_lower hs,referenceAxisPoint_upper (le_of_not_ge ht)]
      simp only [Prod.fst,Prod.snd,referenceHeightSide,if_neg ht,if_pos hs]
      ring
    · rw [referenceAxisPoint_upper (le_of_not_ge hs),referenceAxisPoint_upper (le_of_not_ge ht)]
      simp only [Prod.fst,Prod.snd,referenceHeightSide,if_neg ht,if_neg hs]
      ring

 theorem referenceHeightSide_axis_gap_lower {t s : ℝ} (ht0 : 0≤t) (hts : t≤s) (hs7 : s≤7) :
    (7/4)*(s-t)≤referenceHeightSide t (referenceAxisPoint s).1 (referenceAxisPoint s).2 := by
  by_cases ht : t≤7/2
  · by_cases hs : s≤7/2
    · rw [referenceAxisPoint_lower hs]
      simp only [referenceHeightSide,if_pos ht,Prod.fst,Prod.snd]
      nlinarith
    · rw [referenceAxisPoint_upper (le_of_not_ge hs)]
      simp only [referenceHeightSide,if_pos ht,Prod.fst,Prod.snd]
      have h1 := mul_nonneg ht0 (show 0≤s-7/2 by linarith)
      have h2 := mul_nonneg (show 0≤7/2-t by linarith) (show 0≤7-s by linarith)
      nlinarith
  · rw [referenceAxisPoint_upper (by linarith : 7/2≤s)]
    simp only [referenceHeightSide,if_neg ht,Prod.fst,Prod.snd]
    nlinarith

 theorem referenceHeightSide_axis_gap_upper {t s : ℝ} (hs0 : 0≤s) (hst : s≤t) (ht7 : t≤7) :
    referenceHeightSide t (referenceAxisPoint s).1 (referenceAxisPoint s).2≤ -(7/4)*(t-s) := by
  rw [referenceHeightSide_axis_swap t s]
  linarith [referenceHeightSide_axis_gap_lower hs0 hst ht7]

 theorem referenceHeightSide_difference {t y z y' z' D : ℝ}
    (ht0 : 0≤t) (ht7 : t≤7) (hD : 0≤D) (hy : |y-y'|≤D) (hz : |z-z'|≤D) :
    |referenceHeightSide t y z-referenceHeightSide t y' z'|≤7*D := by
  by_cases ht : t≤7/2
  · have he : referenceHeightSide t y z-referenceHeightSide t y' z'=
        (7/2)*(z-z')+t*(y-y') := by
      simp only [referenceHeightSide,if_pos ht]
      ring
    rw [he]
    calc
      _ ≤ |(7/2)*(z-z')|+|t*(y-y')| := abs_add_le _ _
      _ = (7/2)*|z-z'|+t*|y-y'| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ)≤7/2),abs_of_nonneg ht0]
      _ ≤ 7*D := by
        have h1 := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ)≤7/2)
        have h2 := mul_le_mul_of_nonneg_left hy ht0
        nlinarith [mul_nonneg (show 0≤7/2-t by linarith) hD]
  · have hC : 0≤7-t := by linarith
    have he : referenceHeightSide t y z-referenceHeightSide t y' z'=
        (7-t)*(z-z')+(7/2)*(y-y') := by
      simp only [referenceHeightSide,if_neg ht]
      ring
    rw [he]
    calc
      _ ≤ |(7-t)*(z-z')|+|(7/2)*(y-y')| := abs_add_le _ _
      _ = (7-t)*|z-z'|+(7/2)*|y-y'| := by
        rw [abs_mul,abs_mul,abs_of_nonneg hC,abs_of_nonneg (by norm_num : (0 : ℝ)≤7/2)]
      _ ≤ 7*D := by
        have h1 := mul_le_mul_of_nonneg_left hz hC
        have h2 := mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ)≤7/2)
        nlinarith [mul_nonneg (show 0≤t-7/2 by linarith) hD]

/-- A positive-height band has quantitative slack in both affine sides,
not merely qualitative containment of its central axis point. -/
theorem referenceHeightSide_band_margins {η s : ℝ} {c : ℝ×ℝ}
    (hη : 0≤η) (hs0 : η≤s) (hs7 : s+η≤7)
    (hc0 : |c.1-(referenceAxisPoint s).1|≤η/100)
    (hc1 : |c.2-(referenceAxisPoint s).2|≤η/100) :
    η≤referenceHeightSide (s-η) c.1 c.2 ∧
      referenceHeightSide (s+η) c.1 c.2≤ -η := by
  have hlo0 : 0≤s-η := by linarith
  have hlo7 : s-η≤7 := by linarith
  have hhi0 : 0≤s+η := by linarith
  have hgap0 := referenceHeightSide_axis_gap_lower hlo0 (by linarith : s-η≤s) (by linarith : s≤7)
  have hgap1 := referenceHeightSide_axis_gap_upper (by linarith : 0≤s) (by linarith : s≤s+η) hs7
  have hdiff0 := abs_le.mp (referenceHeightSide_difference hlo0 hlo7
    (by positivity : 0≤η/100) hc0 hc1)
  have hdiff1 := abs_le.mp (referenceHeightSide_difference hhi0 hs7
    (by positivity : 0≤η/100) hc0 hc1)
  constructor <;> linarith [hdiff0.1,hdiff0.2,hdiff1.1,hdiff1.2]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.referenceHeightSide_axis_swap
#print axioms RicciVerification.Grushin.Wu.referenceHeightSide_axis_gap_lower
#print axioms RicciVerification.Grushin.Wu.referenceHeightSide_axis_gap_upper
#print axioms RicciVerification.Grushin.Wu.referenceHeightSide_difference
#print axioms RicciVerification.Grushin.Wu.referenceHeightSide_band_margins
