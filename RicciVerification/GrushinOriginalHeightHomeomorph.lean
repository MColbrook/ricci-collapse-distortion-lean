module

public import RicciVerification.GrushinMonotoneMixHomeomorph
public import RicciVerification.GrushinOriginalMonotoneHeight

/-! Concrete ambient height deformations of the ORIGINAL physical I tube.
Every coefficient0<=delta<1 gives an actual globally bilipschitz ambient
homeomorphism, fixed on the whole parent exterior and preserving the parent.
On the ENTIRE original closed thick core its height is exactly
(1-delta)*physicalZ+delta*(original inverse parameter/7).
No transverse-section starshape, radial transversality, marked framing,
complementary-shell extension or infinite embedding is asserted. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

def iOriginalHeightHomeomorph {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) : ThreeSpace≃ₜThreeSpace :=
  monotoneVerticalMixHomeomorph (K:=128) (L:=256) iOriginalMonotoneHeight_lipschitz
    iOriginalMonotoneHeight_directed (fun _ hq => iOriginalMonotoneHeight_exterior hq) hδ0 hδ1

@[simp] theorem iOriginalHeightHomeomorph_apply {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (q : ThreeSpace) :
    iOriginalHeightHomeomorph hδ0 hδ1 q=monotoneVerticalMix iOriginalMonotoneHeight δ q := rfl

 theorem iOriginalHeightHomeomorph_cross {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (q : ThreeSpace) :
    crossCoordinates (iOriginalHeightHomeomorph hδ0 hδ1 q)=crossCoordinates q :=
  monotoneVerticalMix_cross _ _ _

/-- Exact agreement with the ORIGINAL full tubular parameter, on every
closed child point and shared face, not only on its central arc. -/
theorem iOriginalHeightHomeomorph_tube_height {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (q : iThickCore) :
    iOriginalHeightHomeomorph hδ0 hδ1 q 2=(1-δ)*(q : ThreeSpace) 2+δ*iOriginalTubeParameter q/7 := by
  rw [iOriginalHeightHomeomorph_apply,monotoneVerticalMix_height,iOriginalMonotoneHeight_on]
  unfold iOriginalHeight
  ring

 theorem iOriginalHeightHomeomorph_upper {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (x y : ThreeSpace) :
    dist (iOriginalHeightHomeomorph hδ0 hδ1 x) (iOriginalHeightHomeomorph hδ0 hδ1 y)≤258*dist x y := by
  simpa only [iOriginalHeightHomeomorph_apply,NNReal.coe_ofNat,show (2 : ℝ)+256=258 by norm_num] using
    monotoneVerticalMix_upper iOriginalMonotoneHeight_lipschitz hδ0 hδ1.le x y

 theorem iOriginalHeightHomeomorph_lower {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) (x y : ThreeSpace) :
    dist x y≤(1+(1+128*δ)/(1-δ))*
      dist (iOriginalHeightHomeomorph hδ0 hδ1 x) (iOriginalHeightHomeomorph hδ0 hδ1 y) := by
  simpa only [iOriginalHeightHomeomorph_apply,NNReal.coe_ofNat,mul_comm δ (128 : ℝ)] using
    monotoneVerticalMix_lower (K:=128) iOriginalMonotoneHeight_directed hδ0 hδ1 x y

 theorem iOriginalHeightHomeomorph_fixed {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    {q : ThreeSpace} (hq : q∉interior iBlock) : iOriginalHeightHomeomorph hδ0 hδ1 q=q :=
  monotoneVerticalMix_fixed (fun _ hx => iOriginalMonotoneHeight_exterior hx) hq

 theorem iOriginalHeightHomeomorph_image_parent {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) :
    iOriginalHeightHomeomorph hδ0 hδ1 '' iBlock=iBlock :=
  monotoneVerticalMixHomeomorph_image_parent (K:=128) (L:=256) iOriginalMonotoneHeight_lipschitz
    iOriginalMonotoneHeight_directed (fun _ hq => iOriginalMonotoneHeight_exterior hq) hδ0 hδ1

 theorem iOriginalHeightHomeomorph_strict_vertical {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1)
    {x y : ThreeSpace} (hxy : crossCoordinates x=crossCoordinates y) (hz : x 2<y 2) :
    iOriginalHeightHomeomorph hδ0 hδ1 x 2 < iOriginalHeightHomeomorph hδ0 hδ1 y 2 :=
  monotoneVerticalMix_strict_vertical (K:=128) iOriginalMonotoneHeight_directed hδ0 hδ1 hxy hz

/-- A single actual constant is chosen before all ambient point pairs. -/
theorem iOriginalHeightHomeomorph_bilateral {δ : ℝ} (hδ0 : 0≤δ) (hδ1 : δ<1) :
    ∃C : ℝ,1≤C ∧ ∀x y : ThreeSpace,
      dist (iOriginalHeightHomeomorph hδ0 hδ1 x) (iOriginalHeightHomeomorph hδ0 hδ1 y)≤C*dist x y ∧
      dist x y≤C*dist (iOriginalHeightHomeomorph hδ0 hδ1 x) (iOriginalHeightHomeomorph hδ0 hδ1 y) := by
  let C : ℝ := max 258 (1+(1+128*δ)/(1-δ))
  refine ⟨C,by dsimp [C];linarith [le_max_left (258 : ℝ) (1+(1+128*δ)/(1-δ))],?_⟩
  intro x y
  constructor
  · exact (iOriginalHeightHomeomorph_upper hδ0 hδ1 x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · exact (iOriginalHeightHomeomorph_lower hδ0 hδ1 x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

/-- An explicit nondegenerate near-straightening choice. This theorem only
reports the ambient metric constants, not any shape claim about its sections. -/
theorem iOriginalHeightHomeomorph_99_100_bounds (x y : ThreeSpace) :
    dist (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) x)
      (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) y)≤258*dist x y ∧
    dist x y≤12773*dist (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) x)
      (iOriginalHeightHomeomorph (δ:=99/100) (by norm_num) (by norm_num) y) := by
  constructor
  · exact iOriginalHeightHomeomorph_upper (by norm_num) (by norm_num) x y
  · have h := iOriginalHeightHomeomorph_lower (δ:=99/100) (by norm_num) (by norm_num) x y
    norm_num at h
    exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_cross
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_tube_height
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_upper
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_lower
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_fixed
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_image_parent
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_strict_vertical
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_bilateral
#print axioms RicciVerification.Grushin.Wu.iOriginalHeightHomeomorph_99_100_bounds
