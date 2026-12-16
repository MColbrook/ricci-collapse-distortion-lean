module

public import RicciVerification.GrushinBilinearBandMargins

/-! A quantitative kernel neighborhood for ORIGINAL reference bend bands.
Every point within eta/100 in BOTH reference coordinates belongs to the
band and sees its entire band by straight line segments. The height band
is not clipped: eta<=axisheight and axisheight+eta<=7. This condition is
needed for a positive interior margin. Radius0 and eta0 remain permitted;
a positive neighborhood additionally requires eta>0.
No physical interface, moving radial family or framed-shell assertion. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace RicciVerification.Grushin.Wu

 theorem referenceBendBand_near_axis_mem {r η s : ℝ} {c : ℝ×ℝ}
    (hr : r≤3) (hη : 0≤η) (hηr : η≤r/4) (hs0 : η≤s) (hs7 : s+η≤7)
    (hc0 : |c.1-(referenceAxisPoint s).1|≤η/100)
    (hc1 : |c.2-(referenceAxisPoint s).2|≤η/100) :
    c∈referenceBendBand r (s-η) (s+η) := by
  have hr0 : 0≤r := by linarith
  have hthin : c∈thinReferenceL r := by
    by_cases hsH : s≤7/2
    · have h0 := hc0
      have h1 := hc1
      rw [referenceAxisPoint_lower hsH] at h0 h1
      simp only [Prod.fst,Prod.snd,sub_zero] at h0 h1
      have h0b := abs_le.mp h0
      have h1b := abs_le.mp h1
      exact Or.inl ⟨⟨by linarith [h0b.1],by linarith [h0b.2]⟩,
        ⟨by linarith [h1b.1],by linarith [h1b.2]⟩⟩
    · have h0 := hc0
      have h1 := hc1
      rw [referenceAxisPoint_upper (by linarith : 7/2≤s)] at h0 h1
      simp only [Prod.fst,Prod.snd] at h0 h1
      have h0b := abs_le.mp h0
      have h1b := abs_le.mp h1
      exact Or.inr ⟨⟨by linarith [h0b.1],by linarith [h0b.2]⟩,
        ⟨by linarith [h1b.1],by linarith [h1b.2]⟩⟩
  have hL := thinReferenceL_mem_reference hr hthin
  have hM := referenceHeightSide_band_margins hη hs0 hs7 hc0 hc1
  refine ⟨hthin,?_,?_⟩
  · apply (unbendS_side_comparisons hL (by linarith : 0≤s-η) (by linarith : s-η≤7)).2.mpr
    linarith [hM.1]
  · apply (unbendS_side_comparisons hL (by linarith : 0≤s+η) hs7).1.mpr
    linarith [hM.2]

/-- A complete coordinate rectangle of centers belongs to the kernel of
an original bend band. Positive eta gives a genuine positive neighborhood;
this statement is explicit about the reference coordinates and domains. -/
theorem referenceBendBand_kernel_near_axis {r η s : ℝ} {c : ℝ×ℝ}
    (hr : r≤3) (hη : 0≤η) (hηr : η≤r/4) (hs0 : η≤s) (hs7 : s+η≤7)
    (hc0 : |c.1-(referenceAxisPoint s).1|≤η/100)
    (hc1 : |c.2-(referenceAxisPoint s).2|≤η/100) :
    c∈referenceBendBand r (s-η) (s+η) ∧
      StarConvex ℝ c (referenceBendBand r (s-η) (s+η)) := by
  have hr0 : 0≤r := by linarith
  have hc := referenceBendBand_near_axis_mem hr hη hηr hs0 hs7 hc0 hc1
  have hlo : s-η∈Icc (0 : ℝ) 7 := ⟨by linarith,by linarith⟩
  have hhi : s+η∈Icc (0 : ℝ) 7 := ⟨by linarith,hs7⟩
  refine ⟨hc,?_⟩
  by_cases hlow : s≤7/2-r/2
  · exact referenceBendBand_star_below hr hlo hhi hc (by linarith)
  · by_cases hupp : 7/2+r/2≤s
    · exact referenceBendBand_star_above hr hlo hhi hc (by linarith)
    · apply referenceBendBand_star_overlap hr hlo hhi hc
      · have h0 := hc0
        by_cases hsH : s≤7/2
        · rw [referenceAxisPoint_lower hsH] at h0
          simp only [Prod.fst,sub_zero] at h0
          have hb := abs_le.mp h0
          constructor <;> linarith [hb.1,hb.2]
        · rw [referenceAxisPoint_upper (by linarith : 7/2≤s)] at h0
          simp only [Prod.fst] at h0
          have hb := abs_le.mp h0
          constructor <;> linarith [hb.1,hb.2]
      · have h1 := hc1
        by_cases hsH : s≤7/2
        · rw [referenceAxisPoint_lower hsH] at h1
          simp only [Prod.snd] at h1
          have hb := abs_le.mp h1
          constructor <;> linarith [hb.1,hb.2]
        · rw [referenceAxisPoint_upper (by linarith : 7/2≤s)] at h1
          simp only [Prod.snd] at h1
          have hb := abs_le.mp h1
          constructor <;> linarith [hb.1,hb.2]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.referenceBendBand_near_axis_mem
#print axioms RicciVerification.Grushin.Wu.referenceBendBand_kernel_near_axis
