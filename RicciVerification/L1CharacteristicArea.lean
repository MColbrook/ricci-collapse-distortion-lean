module

public import RicciVerification.L1CentralHeightShift
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! True Euclidean area of actual characteristic rectangles. Horizontal
fibres are actual monotone flow images of real intervals. Canonical
Fubini and proved finite inverse-flow displacement bound their actual
area below; no Jacobian-area formula is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped NNReal ContDiff ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section

def characteristicRectangle (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (x a b c d : ℝ) : Set (ℝ × ℝ) :=
  intrinsicChart ψ hψ (x,0) '' (Ioo a b ×ˢ Ioo c d)

lemma characteristicRectangle_isOpen (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (x a b c d : ℝ) : IsOpen (characteristicRectangle ψ hψ x a b c d) :=
  (intrinsicChartHomeomorph ψ hψ (x,0)).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)

/-- Actual vertical fibre of the actual open flow rectangle. -/
lemma characteristicRectangle_fibre (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (x a b c d r : ℝ) :
    Prod.mk r ⁻¹' characteristicRectangle ψ hψ x a b c d =
      if r ∈ Ioo (x+a) (x+b) then
        Ioo (verticalFlow ψ hψ x (r-x) c) (verticalFlow ψ hψ x (r-x) d) else ∅ := by
  classical
  by_cases hr : r ∈ Ioo (x+a) (x+b)
  · rw [if_pos hr]
    ext z
    constructor
    · rintro ⟨st,hst,he⟩
      have hx := congrArg Prod.fst he
      rw [intrinsicChart_fst] at hx
      have hs : st.1 = r-x := by linarith
      have hz := congrArg Prod.snd he
      change verticalFlow ψ hψ x st.1 (0+st.2) = z at hz
      rw [zero_add,hs] at hz
      rw [←hz]
      exact ⟨intrinsicFlow_vertical_strictMono ψ hψ x (r-x) hst.2.1,
        intrinsicFlow_vertical_strictMono ψ hψ x (r-x) hst.2.2⟩
    · intro hz
      have him := (verticalFlow_lipschitz ψ hψ x (r-x)).continuous.image_Ioo_of_strictMono
        (intrinsicFlow_vertical_strictMono ψ hψ x (r-x)) (a := c) (b := d)
      rw [←him] at hz
      obtain ⟨t,ht,he⟩ := hz
      refine ⟨(r-x,t),⟨⟨by linarith [hr.1],by linarith [hr.2]⟩,ht⟩,?_⟩
      apply Prod.ext
      · rw [intrinsicChart_fst]
        ring
      · simpa only [intrinsicChart,zero_add,verticalFlow] using he
  · rw [if_neg hr]
    apply Set.eq_empty_iff_forall_notMem.2
    intro z hz
    obtain ⟨st,hst,he⟩ := hz
    have hx := congrArg Prod.fst he
    rw [intrinsicChart_fst] at hx
    exact hr ⟨by linarith [hst.1.1],by linarith [hst.1.2]⟩

/-- Genuine lower area of an actual small-time characteristic rectangle,
including arbitrary initial vertical location. -/
theorem characteristicRectangle_area_lower (ψ : ℝ × ℝ → ℝ) {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (x a b c d W : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ W) (hcd : c < d) (hsize : (K : ℝ)*W ≤ Real.log 2) :
    ENNReal.ofReal ((b-a)*(d-c)/2) ≤ (volume : Measure (ℝ × ℝ)) (characteristicRectangle ψ hψ x a b c d) := by
  classical
  let S := characteristicRectangle ψ hψ x a b c d
  let I := Ioo (x+a) (x+b)
  let C : ℝ≥0∞ := ENNReal.ofReal ((d-c)/2)
  have hS : MeasurableSet S := (characteristicRectangle_isOpen ψ hψ x a b c d).measurableSet
  have hf (r : ℝ) : I.indicator (fun _ => C) r ≤ (volume : Measure ℝ) (Prod.mk r ⁻¹' S) := by
    by_cases hr : r ∈ I
    · rw [Set.indicator_of_mem hr]
      change C ≤ volume (Prod.mk r ⁻¹' characteristicRectangle ψ hψ x a b c d)
      rw [characteristicRectangle_fibre,if_pos hr,Real.volume_Ioo]
      have ht : |r-x| ≤ W := by
        rw [abs_of_nonneg (by dsimp [I] at hr;linarith [hr.1])]
        dsimp [I] at hr
        linarith [hr.2]
      have hsmall : (K : ℝ)*|r-x| ≤ Real.log 2 :=
        (mul_le_mul_of_nonneg_left ht K.coe_nonneg).trans hsize
      have hh := (verticalFlow_shift_factor ψ hψ x (r-x) c (d-c) (by linarith)
        (by norm_num : (0 : ℝ) < 2) hsmall).1
      have he : c+(d-c) = d := by ring
      rw [he] at hh
      apply ENNReal.ofReal_le_ofReal
      linarith
    · rw [Set.indicator_of_notMem hr]
      exact zero_le
  have harea : C*(volume : Measure ℝ) I ≤ (volume : Measure (ℝ × ℝ)) S := by
    rw [Measure.volume_eq_prod,Measure.prod_apply hS]
    have hh := lintegral_mono (μ := (volume : Measure ℝ)) hf
    rw [lintegral_indicator measurableSet_Ioo,lintegral_const,Measure.restrict_apply_univ] at hh
    exact hh
  have he : C*(volume : Measure ℝ) I = ENNReal.ofReal ((b-a)*(d-c)/2) := by
    dsimp [C,I]
    rw [Real.volume_Ioo]
    have hi : x+b-(x+a) = b-a := by ring
    rw [hi,←ENNReal.ofReal_mul (by linarith : 0 ≤ (d-c)/2)]
    congr 1
    ring
  exact he.symm.trans_le harea

#print axioms characteristicRectangle_fibre
#print axioms characteristicRectangle_area_lower

end
end RicciVerification.L1Endpoint
