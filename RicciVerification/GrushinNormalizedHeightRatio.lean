module

public import RicciVerification.GrushinBendAlgebra

/-! Controlled normalized height differences for the original bilinear reference.
The denominator is separated from zero globally. Quotient order and
quantitative difference estimates are proved by real inequalities, not
numerical execution or a solver assumption. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

def heightRatioDenom (a b : ℝ) : ℝ := max (1/2) (max a b)
def heightRatio (a b : ℝ) : ℝ := (a-b)/heightRatioDenom a b

 theorem heightRatioDenom_pos (a b : ℝ) : 0<heightRatioDenom a b := by
  have h : (1/2 : ℝ)≤heightRatioDenom a b := le_max_left _ _
  linarith

 theorem heightRatioDenom_difference {a b a' b' D : ℝ} (hD : 0≤D)
    (ha : |a-a'|≤D) (hb : |b-b'|≤D) :
    |heightRatioDenom a b-heightRatioDenom a' b'|≤D := by
  have hm := (abs_max_sub_max_le_max a b a' b').trans (max_le ha hb)
  have h := abs_max_sub_max_le_max (1/2 : ℝ) (max a b) (1/2) (max a' b')
  simp only [sub_self,abs_zero] at h
  exact h.trans (max_le hD hm)

 theorem heightRatio_abs_le_one {a b : ℝ} (ha : 0≤a) (hb : 0≤b) : |heightRatio a b|≤1 := by
  have hda : a≤heightRatioDenom a b := (le_max_left _ _).trans (le_max_right _ _)
  have hdb : b≤heightRatioDenom a b := (le_max_right _ _).trans (le_max_right _ _)
  rw [heightRatio,abs_div,abs_of_pos (heightRatioDenom_pos a b)]
  apply (div_le_iff₀ (heightRatioDenom_pos a b)).2
  rw [one_mul]
  apply abs_le.mpr
  constructor <;> linarith

 theorem heightRatio_swap (a b : ℝ) : heightRatio a b= -heightRatio b a := by
  unfold heightRatio heightRatioDenom
  rw [max_comm b a]
  ring

 theorem heightRatio_mono_first {a a' b : ℝ} (hb : 0≤b) (haa' : a≤a') :
    heightRatio a b≤heightRatio a' b := by
  have hd := heightRatioDenom_pos a b
  have he := heightRatioDenom_pos a' b
  have hmono : heightRatioDenom a b≤heightRatioDenom a' b :=
    max_le_max (le_refl _) (max_le_max haa' (le_refl _))
  have hdiff := heightRatioDenom_difference (a:=a') (b:=b) (a':=a) (b':=b)
    (sub_nonneg.mpr haa') (by rw [abs_of_nonneg (sub_nonneg.mpr haa')])
    (by simpa only [sub_self,abs_zero] using sub_nonneg.mpr haa')
  have hdelta := (abs_le.mp hdiff).2
  have hnum : a-b≤heightRatioDenom a b := by
    have hda : a≤heightRatioDenom a b := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  unfold heightRatio
  apply (div_le_div_iff₀ hd he).2
  have h1 := mul_nonneg (show 0≤(a'-a)-(heightRatioDenom a' b-heightRatioDenom a b) by linarith) hd.le
  have h2 := mul_nonneg (sub_nonneg.mpr hmono) (sub_nonneg.mpr hnum)
  nlinarith

 theorem heightRatio_antitone_second {a b b' : ℝ} (ha : 0≤a) (hbb' : b≤b') :
    heightRatio a b'≤heightRatio a b := by
  rw [heightRatio_swap a b',heightRatio_swap a b]
  exact neg_le_neg (heightRatio_mono_first ha hbb')

/-- A uniform two-input difference bound on the nonnegative quadrant. -/
theorem heightRatio_difference {a b a' b' D : ℝ} (hD : 0≤D)
    (ha : 0≤a) (hb : 0≤b) (ha' : 0≤a') (hb' : 0≤b')
    (hA : |a-a'|≤D) (hB : |b-b'|≤D) :
    |heightRatio a b-heightRatio a' b'|≤6*D := by
  have hd := heightRatioDenom_pos a b
  have he := heightRatioDenom_pos a' b'
  have hdhalf : (1/2 : ℝ)≤heightRatioDenom a b := le_max_left _ _
  have hnum : |(a-b)-(a'-b')|≤2*D := by
    rw [show (a-b)-(a'-b')=(a-a')-(b-b') by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hden := heightRatioDenom_difference hD hA hB
  have h1 : |((a-b)-(a'-b'))/heightRatioDenom a b|≤4*D := by
    rw [abs_div,abs_of_pos hd]
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hD (sub_nonneg.mpr hdhalf)]
  have h2 : |(heightRatioDenom a' b'-heightRatioDenom a b)/heightRatioDenom a b|≤2*D := by
    rw [abs_div,abs_of_pos hd,abs_sub_comm]
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hD (sub_nonneg.mpr hdhalf)]
  have hid : heightRatio a b-heightRatio a' b'=
      ((a-b)-(a'-b'))/heightRatioDenom a b+
        heightRatio a' b'*((heightRatioDenom a' b'-heightRatioDenom a b)/heightRatioDenom a b) := by
    unfold heightRatio
    field_simp [hd.ne',he.ne'] <;> ring
  rw [hid]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hm := mul_le_mul (heightRatio_abs_le_one ha' hb') h2 (abs_nonneg _)
    (by norm_num : (0 : ℝ)≤1)
  linarith

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.heightRatioDenom_pos
#print axioms RicciVerification.Grushin.Wu.heightRatioDenom_difference
#print axioms RicciVerification.Grushin.Wu.heightRatio_abs_le_one
#print axioms RicciVerification.Grushin.Wu.heightRatio_swap
#print axioms RicciVerification.Grushin.Wu.heightRatio_mono_first
#print axioms RicciVerification.Grushin.Wu.heightRatio_antitone_second
#print axioms RicciVerification.Grushin.Wu.heightRatio_difference
