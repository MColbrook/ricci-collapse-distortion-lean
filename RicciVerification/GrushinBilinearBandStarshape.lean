module

public import RicciVerification.GrushinBilinearBandSets

/-! Genuine starshape of complete ORIGINAL thin reference bend bands.
The axis parameter is in[0,7], the transverse radius is0<=r<=3 and the
clipped band half-width is0<=eta<=r. Reference bands are exact original
bend images by the preceding module. Domain visibility is proved using
convex rectangles, with all corner/seam cases included.
This is reference(Y,Z)-plane geometry. No global physical child-interface,
uniform kernel ball, framing, complementary shell or embedding is asserted.
Reuses canonical Mathlib convex products and StarConvex (Bentkamp,
Kudryashov, Dillies and Mathlib contributors, Apache-2.0). -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace RicciVerification.Grushin.Wu

 theorem referenceAxisPoint_lower {s : ℝ} (hs : s≤7/2) : referenceAxisPoint s=(0,s) := by
  unfold referenceAxisPoint referenceBendPair bendY bendZ
  rw [max_eq_right (by linarith : s-7/2≤0),min_eq_left hs]
  apply Prod.ext <;> dsimp <;> ring

 theorem referenceAxisPoint_upper {s : ℝ} (hs : 7/2≤s) : referenceAxisPoint s=(s-7/2,7/2) := by
  unfold referenceAxisPoint referenceBendPair bendY bendZ
  rw [max_eq_left (by linarith : 0≤s-7/2),min_eq_right hs]
  apply Prod.ext <;> dsimp <;> ring

 theorem referenceBendBand_below_mem_first {r lo hi : ℝ} (hr : r≤3) (hhi : hi≤7/2)
    {q : ℝ×ℝ} (hq : q∈referenceBendBand r lo hi) :
    q∈Icc (-r) r ×ˢ Icc (0 : ℝ) (7/2+r) := by
  have hL := thinReferenceL_mem_reference hr hq.1
  have hs : unbendS q.1 q.2≤7/2 := hq.2.2.trans hhi
  have hF := (unbendS_side_comparisons hL (by norm_num : (0 : ℝ)≤7/2) (by norm_num)).1.mp hs
  norm_num [referenceHeightSide] at hF
  have hsum : q.1+q.2≤7/2 := by nlinarith
  rcases hq.1 with hq | hq
  · exact hq
  · exact ⟨⟨hq.1.1,by linarith [hq.2.1]⟩,⟨by linarith [hq.2.1],hq.2.2⟩⟩

 theorem referenceBendBand_above_mem_second {r lo hi : ℝ} (hr : r≤3) (hlo : 7/2≤lo)
    {q : ℝ×ℝ} (hq : q∈referenceBendBand r lo hi) :
    q∈Icc (-r) (7/2 : ℝ) ×ˢ Icc (7/2-r) (7/2+r) := by
  have hL := thinReferenceL_mem_reference hr hq.1
  have hs : 7/2≤unbendS q.1 q.2 := hlo.trans hq.2.1
  have hF := (unbendS_side_comparisons hL (by norm_num : (0 : ℝ)≤7/2) (by norm_num)).2.mp hs
  norm_num [referenceHeightSide] at hF
  have hsum : 7/2≤q.1+q.2 := by nlinarith
  rcases hq.1 with hq | hq
  · exact ⟨⟨hq.1.1,by linarith [hq.1.2]⟩,⟨by linarith [hq.1.2],hq.2.2⟩⟩
  · exact hq

/-- The two original thin rectangles are genuinely star-convex from every
point in their complete overlap rectangle. -/
theorem thinReferenceL_star_overlap {r : ℝ} (hr : r≤3) {c : ℝ×ℝ}
    (hc0 : c.1∈Icc (-r) r) (hc1 : c.2∈Icc (7/2-r) (7/2+r)) :
    StarConvex ℝ c (thinReferenceL r) := by
  have hR0 : Convex ℝ (Icc (-r) r ×ˢ Icc (0 : ℝ) (7/2+r)) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  have hR1 : Convex ℝ (Icc (-r) (7/2 : ℝ) ×ˢ Icc (7/2-r) (7/2+r)) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  exact (hR0.starConvex ⟨hc0,⟨by linarith [hc1.1],hc1.2⟩⟩).union
    (hR1.starConvex ⟨⟨hc0.1,by linarith [hc0.2]⟩,hc1⟩)

/-- Height-band convexity is applied only after actual domain visibility
has been proved. The visibility premise is paid below in every final case. -/
theorem referenceBendBand_star_of_visibility {r lo hi : ℝ} {c : ℝ×ℝ}
    (hr : r≤3) (hlo : lo∈Icc (0 : ℝ) 7) (hhi : hi∈Icc (0 : ℝ) 7)
    (hc : c∈referenceBendBand r lo hi)
    (hvis : ∀q∈referenceBendBand r lo hi,∀a b : ℝ,0≤a → 0≤b → a+b=1 →
      a • c+b • q∈thinReferenceL r) : StarConvex ℝ c (referenceBendBand r lo hi) := by
  intro q hq a b ha hb hab
  have hm := hvis q hq a b ha hb hab
  refine ⟨hm,?_⟩
  change unbendS (a*c.1+b*q.1) (a*c.2+b*q.2)∈Icc lo hi
  exact unbendS_band_convex_within_L (thinReferenceL_mem_reference hr hc.1)
    (thinReferenceL_mem_reference hr hq.1) (thinReferenceL_mem_reference hr hm)
    hlo hhi hc.2 hq.2 ha hb hab

 theorem referenceBendBand_star_overlap {r lo hi : ℝ} {c : ℝ×ℝ}
    (hr : r≤3) (hlo : lo∈Icc (0 : ℝ) 7) (hhi : hi∈Icc (0 : ℝ) 7)
    (hc : c∈referenceBendBand r lo hi)
    (hc0 : c.1∈Icc (-r) r) (hc1 : c.2∈Icc (7/2-r) (7/2+r)) :
    StarConvex ℝ c (referenceBendBand r lo hi) := by
  apply referenceBendBand_star_of_visibility hr hlo hhi hc
  intro q hq a b ha hb hab
  exact thinReferenceL_star_overlap hr hc0 hc1 hq.1 ha hb hab

 theorem referenceBendBand_star_below {r lo hi : ℝ} {c : ℝ×ℝ}
    (hr : r≤3) (hlo : lo∈Icc (0 : ℝ) 7) (hhi : hi∈Icc (0 : ℝ) 7)
    (hc : c∈referenceBendBand r lo hi) (hband : hi≤7/2) :
    StarConvex ℝ c (referenceBendBand r lo hi) := by
  apply referenceBendBand_star_of_visibility hr hlo hhi hc
  intro q hq a b ha hb hab
  have hR : Convex ℝ (Icc (-r) r ×ˢ Icc (0 : ℝ) (7/2+r)) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  exact Or.inl (hR (referenceBendBand_below_mem_first hr hband hc)
    (referenceBendBand_below_mem_first hr hband hq) ha hb hab)

 theorem referenceBendBand_star_above {r lo hi : ℝ} {c : ℝ×ℝ}
    (hr : r≤3) (hlo : lo∈Icc (0 : ℝ) 7) (hhi : hi∈Icc (0 : ℝ) 7)
    (hc : c∈referenceBendBand r lo hi) (hband : 7/2≤lo) :
    StarConvex ℝ c (referenceBendBand r lo hi) := by
  apply referenceBendBand_star_of_visibility hr hlo hhi hc
  intro q hq a b ha hb hab
  have hR : Convex ℝ (Icc (-r) (7/2 : ℝ) ×ˢ Icc (7/2-r) (7/2+r)) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  exact Or.inr (hR (referenceBendBand_above_mem_second hr hband hc)
    (referenceBendBand_above_mem_second hr hband hq) ha hb hab)

/-- Actual closed original bend bands of half-width at most their transverse
radius are star-shaped at the corresponding original axis point. All three
geometric cases are paid: below, above, and overlapping the bend corner. -/
theorem referenceBendBand_star_center {r η s : ℝ} (hr0 : 0≤r) (hr : r≤3)
    (hη0 : 0≤η) (hηr : η≤r) (hs0 : 0≤s) (hs7 : s≤7) :
    StarConvex ℝ (referenceAxisPoint s)
      (referenceBendBand r (max 0 (s-η)) (min 7 (s+η))) := by
  let lo := max 0 (s-η)
  let hi := min 7 (s+η)
  have hlo : lo∈Icc (0 : ℝ) 7 :=
    ⟨le_max_left _ _,max_le (by norm_num) (by linarith)⟩
  have hhi : hi∈Icc (0 : ℝ) 7 :=
    ⟨le_min (by norm_num) (by linarith),min_le_left _ _⟩
  have hs : s∈Icc lo hi := ⟨max_le hs0 (by linarith),le_min hs7 (by linarith)⟩
  have hc := referenceAxisPoint_mem_band hr0 hr hlo.1 hhi.2 hs
  by_cases hlow : s≤7/2-r
  · apply referenceBendBand_star_below hr hlo hhi hc
    exact (min_le_right _ _).trans (by linarith)
  · by_cases hupp : 7/2+r≤s
    · apply referenceBendBand_star_above hr hlo hhi hc
      exact (show (7/2 : ℝ)≤s-η by linarith).trans (le_max_right _ _)
    · apply referenceBendBand_star_overlap hr hlo hhi hc
      · by_cases hsH : s≤7/2
        · rw [referenceAxisPoint_lower hsH]
          change (0 : ℝ)∈Icc (-r) r
          constructor <;> linarith
        · rw [referenceAxisPoint_upper (by linarith : 7/2≤s)]
          change s-7/2∈Icc (-r) r
          constructor <;> linarith
      · by_cases hsH : s≤7/2
        · rw [referenceAxisPoint_lower hsH]
          change s∈Icc (7/2-r) (7/2+r)
          constructor <;> linarith
        · rw [referenceAxisPoint_upper (by linarith : 7/2≤s)]
          change (7/2 : ℝ)∈Icc (7/2-r) (7/2+r)
          constructor <;> linarith

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.referenceAxisPoint_lower
#print axioms RicciVerification.Grushin.Wu.referenceAxisPoint_upper
#print axioms RicciVerification.Grushin.Wu.referenceBendBand_below_mem_first
#print axioms RicciVerification.Grushin.Wu.referenceBendBand_above_mem_second
#print axioms RicciVerification.Grushin.Wu.thinReferenceL_star_overlap
#print axioms RicciVerification.Grushin.Wu.referenceBendBand_star_of_visibility
#print axioms RicciVerification.Grushin.Wu.referenceBendBand_star_overlap
#print axioms RicciVerification.Grushin.Wu.referenceBendBand_star_below
#print axioms RicciVerification.Grushin.Wu.referenceBendBand_star_above
#print axioms RicciVerification.Grushin.Wu.referenceBendBand_star_center
