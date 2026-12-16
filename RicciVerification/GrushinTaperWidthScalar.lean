module

public import RicciVerification.GrushinStubHorizontalSections
public import RicciVerification.GrushinTaperedBounds

/-! Explicit original-source and physical-height taper widths. The true
straight-stub height is53/350; the physical profile is linear there, constant
in the middle, reflected above. Its global Lipschitz bound3 is exact rational
algebra. These scalar facts do not by themselves identify a contracted tube
image. The original collar target uses its retained72/175 normalization. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def iPhysicalTaperWeight (z : ℝ) : ℝ := min 1 (min z (7-z)/iOriginalStubPhysicalHeight)
 def iTaperedSourceWidth (η t : ℝ) : ℝ := 3/7-(3/7-η)*collarTaperWeight t
 def iTaperedPhysicalWidth (η z : ℝ) : ℝ := 3/7-(3/7-η)*iPhysicalTaperWeight z

 theorem iPhysicalTaperWeight_bounds {z : ℝ} (hz : z∈Icc (0 : ℝ) 7) :
    0≤ iPhysicalTaperWeight z ∧ iPhysicalTaperWeight z≤1 := by
  have hc : 0< iOriginalStubPhysicalHeight := by norm_num [iOriginalStubPhysicalHeight]
  exact ⟨le_min (by norm_num) (div_nonneg (le_min hz.1 (by linarith only [hz.2])) hc.le),min_le_left _ _⟩

 theorem iPhysicalTaperWeight_first {z : ℝ} (hz : z≤ iOriginalStubPhysicalHeight) :
    iPhysicalTaperWeight z=z/iOriginalStubPhysicalHeight := by
  have hc : 0< iOriginalStubPhysicalHeight := by norm_num [iOriginalStubPhysicalHeight]
  have hm : z≤7-z := by norm_num [iOriginalStubPhysicalHeight] at hz;linarith only [hz]
  unfold iPhysicalTaperWeight
  rw [min_eq_left hm,min_eq_right ((div_le_iff₀ hc).2 (by simpa only [one_mul] using hz))]

 theorem iPhysicalTaperWeight_last {z : ℝ} (hz : 7-iOriginalStubPhysicalHeight≤z) :
    iPhysicalTaperWeight z=(7-z)/iOriginalStubPhysicalHeight := by
  have hc : 0< iOriginalStubPhysicalHeight := by norm_num [iOriginalStubPhysicalHeight]
  have hm : 7-z≤z := by norm_num [iOriginalStubPhysicalHeight] at hz;linarith only [hz]
  unfold iPhysicalTaperWeight
  rw [min_eq_right hm,min_eq_right ((div_le_iff₀ hc).2 (by linarith only [hz]))]

 theorem iPhysicalTaperWeight_middle {z : ℝ}
    (hl : iOriginalStubPhysicalHeight≤z) (hu : z≤7-iOriginalStubPhysicalHeight) :
    iPhysicalTaperWeight z=1 := by
  have hc : 0< iOriginalStubPhysicalHeight := by norm_num [iOriginalStubPhysicalHeight]
  unfold iPhysicalTaperWeight
  apply min_eq_left
  apply (le_div_iff₀ hc).2
  exact le_min (by linarith only [hl]) (by linarith only [hu])

 theorem iPhysicalTaperWeight_reflection (z : ℝ) : iPhysicalTaperWeight (7-z)=iPhysicalTaperWeight z := by
  unfold iPhysicalTaperWeight
  rw [show (7 : ℝ)-(7-z)=z by ring,min_comm (7-z) z]

 theorem iPhysicalTaperWeight_abs_sub_le (z w : ℝ) :
    |iPhysicalTaperWeight z-iPhysicalTaperWeight w|≤|z-w|/iOriginalStubPhysicalHeight := by
  have hc : 0< iOriginalStubPhysicalHeight := by norm_num [iOriginalStubPhysicalHeight]
  have hi := abs_min_sub_min_le_max z (7-z) w (7-w)
  have href : |(7-z)-(7-w)|=|z-w| := by rw [show (7-z)-(7-w)=-(z-w) by ring,abs_neg]
  rw [href,max_self] at hi
  have ho := abs_min_sub_min_le_max (1 : ℝ) (min z (7-z)/iOriginalStubPhysicalHeight)
    1 (min w (7-w)/iOriginalStubPhysicalHeight)
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)] at ho
  have hd : |min z (7-z)/iOriginalStubPhysicalHeight-min w (7-w)/iOriginalStubPhysicalHeight|≤
      |z-w|/iOriginalStubPhysicalHeight := by
    rw [←sub_div,abs_div,abs_of_pos hc]
    exact div_le_div_of_nonneg_right hi hc.le
  exact ho.trans hd

 theorem iTaperedSourceWidth_bounds {η t : ℝ} (hη : η≤3/7) (ht : t∈Icc (0 : ℝ) 49) :
    η≤ iTaperedSourceWidth η t ∧ iTaperedSourceWidth η t≤3/7 := by
  have hw := collarTaperWeight_bounds ht
  unfold iTaperedSourceWidth
  constructor <;> nlinarith only [mul_nonneg (sub_nonneg.mpr hη) hw.1,
    mul_nonneg (sub_nonneg.mpr hη) (sub_nonneg.mpr hw.2)]

 theorem iTaperedPhysicalWidth_bounds {η z : ℝ} (hη : η≤3/7) (hz : z∈Icc (0 : ℝ) 7) :
    η≤ iTaperedPhysicalWidth η z ∧ iTaperedPhysicalWidth η z≤3/7 := by
  have hw := iPhysicalTaperWeight_bounds hz
  unfold iTaperedPhysicalWidth
  constructor <;> nlinarith only [mul_nonneg (sub_nonneg.mpr hη) hw.1,
    mul_nonneg (sub_nonneg.mpr hη) (sub_nonneg.mpr hw.2)]

 theorem iTaperedPhysicalWidth_reflection (η z : ℝ) :
    iTaperedPhysicalWidth η (7-z)=iTaperedPhysicalWidth η z := by
  unfold iTaperedPhysicalWidth
  rw [iPhysicalTaperWeight_reflection]

 theorem iTaperedPhysicalWidth_abs_sub_le {η : ℝ} (hη0 : 0≤η) (hη : η≤3/7) (z w : ℝ) :
    |iTaperedPhysicalWidth η z-iTaperedPhysicalWidth η w|≤3*|z-w| := by
  have hc : 0< iOriginalStubPhysicalHeight := by norm_num [iOriginalStubPhysicalHeight]
  rw [show iTaperedPhysicalWidth η z-iTaperedPhysicalWidth η w=
      -(3/7-η)*(iPhysicalTaperWeight z-iPhysicalTaperWeight w) by unfold iTaperedPhysicalWidth;ring,
    abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hη)]
  calc
    _ ≤ (3/7-η)*(|z-w|/iOriginalStubPhysicalHeight) :=
      mul_le_mul_of_nonneg_left (iPhysicalTaperWeight_abs_sub_le z w) (sub_nonneg.mpr hη)
    _ ≤ (3/7)*(|z-w|/iOriginalStubPhysicalHeight) :=
      mul_le_mul_of_nonneg_right (by linarith only [hη0]) (div_nonneg (abs_nonneg _) hc.le)
    _ ≤ _ := by norm_num [iOriginalStubPhysicalHeight];nlinarith only [abs_nonneg (z-w)]

 theorem iTaperedSourceWidth_collar_target (ε t : ℝ) :
    iTaperedSourceWidth ((25/24)*ε) t=(25/24)*collarTaperTarget ε t := by
  unfold iTaperedSourceWidth collarTaperTarget collarInnerRadius
  ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iPhysicalTaperWeight_bounds
#print axioms RicciVerification.Grushin.Wu.iPhysicalTaperWeight_first
#print axioms RicciVerification.Grushin.Wu.iPhysicalTaperWeight_last
#print axioms RicciVerification.Grushin.Wu.iPhysicalTaperWeight_middle
#print axioms RicciVerification.Grushin.Wu.iPhysicalTaperWeight_reflection
#print axioms RicciVerification.Grushin.Wu.iPhysicalTaperWeight_abs_sub_le
#print axioms RicciVerification.Grushin.Wu.iTaperedSourceWidth_bounds
#print axioms RicciVerification.Grushin.Wu.iTaperedPhysicalWidth_bounds
#print axioms RicciVerification.Grushin.Wu.iTaperedPhysicalWidth_reflection
#print axioms RicciVerification.Grushin.Wu.iTaperedPhysicalWidth_abs_sub_le
#print axioms RicciVerification.Grushin.Wu.iTaperedSourceWidth_collar_target
