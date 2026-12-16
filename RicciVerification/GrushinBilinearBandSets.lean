module

public import RicciVerification.GrushinBilinearHeightHalfplanes
public import Mathlib.Analysis.Convex.Basic

/-! Exact thin reference L and ORIGINAL bilinear parameter-band image.
The two-dimensional coordinates here are the reference bend coordinates
(Y,Z), not a newly assumed physical tube or deformed horizontal section.
The set is proved equal to the original bend image with its complete
transverse and longitudinal domains. No starshape is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

def thinReferenceL (r : ℝ) : Set (ℝ×ℝ) :=
  (Icc (-r) r ×ˢ Icc (0 : ℝ) (7/2+r))∪
    (Icc (-r) (7/2 : ℝ) ×ˢ Icc (7/2-r) (7/2+r))

def referenceBendBand (r lo hi : ℝ) : Set (ℝ×ℝ) :=
  {q | q∈thinReferenceL r ∧ unbendS q.1 q.2∈Icc lo hi}

def referenceBendPair (p : ℝ×ℝ) : ℝ×ℝ := (bendY p.1 p.2,bendZ p.1 p.2)

def referenceAxisPoint (s : ℝ) : ℝ×ℝ := referenceBendPair (0,s)

 theorem thinReferenceL_mem_reference {r : ℝ} (hr : r≤3) {q : ℝ×ℝ}
    (hq : q∈thinReferenceL r) : InLRectangle q.1 q.2 := by
  rcases hq with ⟨hy,hz⟩ | ⟨hy,hz⟩
  · exact Or.inl ⟨by linarith [hy.1],by linarith [hy.2],hz.1,by linarith [hz.2]⟩
  · exact Or.inr ⟨by linarith [hy.1],hy.2,by linarith [hz.1],by linarith [hz.2]⟩

/-- The full thin L is recognized by the ORIGINAL inverse transverse
coordinate, with the original L-domain condition retained explicitly. -/
theorem thinReferenceL_iff_unbendA {r : ℝ} (hr : r≤3) (q : ℝ×ℝ) :
    q∈thinReferenceL r ↔ InLRectangle q.1 q.2 ∧ |unbendA q.1 q.2|≤r := by
  constructor
  · intro hq
    refine ⟨thinReferenceL_mem_reference hr hq,?_⟩
    apply abs_le.mpr
    rcases hq with ⟨hy,hz⟩ | ⟨hy,hz⟩
    · exact ⟨le_min hy.1 (by linarith [hz.2]),(min_le_left _ _).trans hy.2⟩
    · exact ⟨le_min hy.1 (by linarith [hz.2]),(min_le_right _ _).trans (by linarith [hz.1])⟩
  · rintro ⟨hL,hA⟩
    have hz0 : 0≤q.2 := by rcases hL with hL | hL <;> linarith [hL.2.2.1]
    have hyH : q.1≤7/2 := by rcases hL with hL | hL <;> linarith [hL.2.1]
    have hlow := le_min_iff.mp (abs_le.mp hA).1
    have hupper := (abs_le.mp hA).2
    by_cases hY : q.1≤r
    · exact Or.inl ⟨⟨hlow.1,hY⟩,⟨hz0,by linarith [hlow.2]⟩⟩
    · have hZ : 7/2-q.2≤r := by
        by_contra hn
        have hh : r<min q.1 (7/2-q.2) := lt_min (lt_of_not_ge hY) (lt_of_not_ge hn)
        exact (not_lt_of_ge hupper) hh
      exact Or.inr ⟨⟨hlow.1,hyH⟩,⟨by linarith,by linarith [hlow.2]⟩⟩

/-- Exact image equality, including every closed side and height seam. -/
theorem referenceBendBand_eq_image {r lo hi : ℝ} (hr : r≤3) (hlo : 0≤lo) (hhi : hi≤7) :
    referenceBendBand r lo hi=
      referenceBendPair '' {p : ℝ×ℝ | |p.1|≤r ∧ p.2∈Icc lo hi} := by
  ext q
  constructor
  · intro hq
    have h := (thinReferenceL_iff_unbendA hr q).mp hq.1
    refine ⟨(unbendA q.1 q.2,unbendS q.1 q.2),⟨h.2,hq.2⟩,?_⟩
    exact Prod.ext (bend_unbend h.1).1 (bend_unbend h.1).2
  · rintro ⟨p,hp,rfl⟩
    have ha := abs_le.mp hp.1
    have ha0 : -3≤p.1 := by linarith [ha.1]
    have ha1 : p.1≤3 := ha.2.trans hr
    have hs0 : 0≤p.2 := hlo.trans hp.2.1
    have hs1 : p.2≤7 := hp.2.2.trans hhi
    have hL := bend_mem_L ha0 ha1 hs0 hs1
    have hinv := unbend_bend ha0 ha1 hs0 hs1
    constructor
    · apply (thinReferenceL_iff_unbendA hr (referenceBendPair p)).mpr
      refine ⟨hL,?_⟩
      change |unbendA (bendY p.1 p.2) (bendZ p.1 p.2)|≤r
      rw [hinv.1]
      exact hp.1
    · change unbendS (bendY p.1 p.2) (bendZ p.1 p.2)∈Icc lo hi
      rw [hinv.2]
      exact hp.2

 theorem referenceAxisPoint_mem_band {r lo hi s : ℝ} (hr0 : 0≤r) (hr : r≤3)
    (hlo : 0≤lo) (hhi : hi≤7) (hs : s∈Icc lo hi) :
    referenceAxisPoint s∈referenceBendBand r lo hi := by
  rw [referenceBendBand_eq_image hr hlo hhi]
  exact ⟨(0,s),⟨by simpa only [abs_zero] using hr0,hs⟩,rfl⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.thinReferenceL_mem_reference
#print axioms RicciVerification.Grushin.Wu.thinReferenceL_iff_unbendA
#print axioms RicciVerification.Grushin.Wu.referenceBendBand_eq_image
#print axioms RicciVerification.Grushin.Wu.referenceAxisPoint_mem_band
