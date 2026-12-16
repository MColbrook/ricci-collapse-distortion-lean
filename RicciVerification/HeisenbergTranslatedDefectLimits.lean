module

public import RicciVerification.TriangleDefectStability
public import RicciVerification.HeisenbergLocalL1Translations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.Basic

/-! Stability of actual sampled triangle defects under local L1 limits.
Primary GPT-6 assembly reuses the owned kernel-proved perturbation coefficient
two, fixed-translation comparison and canonical Bochner norm/integrability,
metric convergence, uniqueness of limits and nonnegative-integral-zero APIs.
Original Apache2 attribution is retained, including Zhouhang Zhou, Yury
Kudryashov, Johannes Holzl, Sebastien Gouezel and Remy Degenne. All owned
translation/cut suppliers retain their separately recorded provenance.

The generic result keeps all six integrability assumptions and the three
actual L1 error convergences. Actual right translations are fixed before the
index. Their larger-box integrability and convergence premises are proved
from the local suppliers. Vanishing defects pass to the limit only when the
vanishing integral premise is supplied. No discrete sampling identity,
varying-map approximation, horizontal monotonicity, classification, corona
or NY endpoint is asserted. These are stability tools for those later steps. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
open Set Filter MeasureTheory
open scoped Topology
namespace RicciVerification.HeisenbergTranslatedDefectLimits
noncomputable section
open TriangleDefectStability HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergLocalL1Translations

 theorem tendsto_integral_norm_sub_triangleDefect
    {ι X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (l : Filter ι) (f0 f1 f2 : ι→X→E) (g0 g1 g2 : X→E)
    (hf0 : ∀i,Integrable (f0 i) μ) (hf1 : ∀i,Integrable (f1 i) μ)
    (hf2 : ∀i,Integrable (f2 i) μ)
    (hg0 : Integrable g0 μ) (hg1 : Integrable g1 μ) (hg2 : Integrable g2 μ)
    (h0 : Tendsto (fun i => ∫x,‖f0 i x-g0 x‖ ∂μ) l (𝓝 0))
    (h1 : Tendsto (fun i => ∫x,‖f1 i x-g1 x‖ ∂μ) l (𝓝 0))
    (h2 : Tendsto (fun i => ∫x,‖f2 i x-g2 x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫x,‖triangleDefect (f0 i x) (f1 i x) (f2 i x)-
      triangleDefect (g0 x) (g1 x) (g2 x)‖ ∂μ) l (𝓝 0) := by
  have htwo : Tendsto (fun _ : ι => (2 : ℝ)) l (𝓝 2) := tendsto_const_nhds
  have hsum : Tendsto (fun i => 2*((∫x,‖f0 i x-g0 x‖ ∂μ)+
      (∫x,‖f1 i x-g1 x‖ ∂μ)+(∫x,‖f2 i x-g2 x‖ ∂μ))) l (𝓝 0) := by
    simpa only [zero_add,mul_zero] using htwo.mul ((h0.add h1).add h2)
  exact squeeze_zero'
    (Eventually.of_forall (fun i => integral_nonneg (fun _ => norm_nonneg _)))
    (Eventually.of_forall (fun i => integral_norm_sub_triangleDefect_le μ
      (f0 i) (f1 i) (f2 i) g0 g1 g2 (hf0 i) (hf1 i) (hf2 i) hg0 hg1 hg2)) hsum

 theorem tendsto_integral_triangleDefect
    {ι X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (l : Filter ι) (f0 f1 f2 : ι→X→E) (g0 g1 g2 : X→E)
    (hf0 : ∀i,Integrable (f0 i) μ) (hf1 : ∀i,Integrable (f1 i) μ)
    (hf2 : ∀i,Integrable (f2 i) μ)
    (hg0 : Integrable g0 μ) (hg1 : Integrable g1 μ) (hg2 : Integrable g2 μ)
    (h0 : Tendsto (fun i => ∫x,‖f0 i x-g0 x‖ ∂μ) l (𝓝 0))
    (h1 : Tendsto (fun i => ∫x,‖f1 i x-g1 x‖ ∂μ) l (𝓝 0))
    (h2 : Tendsto (fun i => ∫x,‖f2 i x-g2 x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫x,triangleDefect (f0 i x) (f1 i x) (f2 i x) ∂μ) l
      (𝓝 (∫x,triangleDefect (g0 x) (g1 x) (g2 x) ∂μ)) := by
  have hg := integrable_triangleDefect μ g0 g1 g2 hg0 hg1 hg2
  have hnorm := tendsto_integral_norm_sub_triangleDefect μ l f0 f1 f2 g0 g1 g2
    hf0 hf1 hf2 hg0 hg1 hg2 h0 h1 h2
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun i => dist_nonneg)) ?_ hnorm
  exact Eventually.of_forall (fun i => by
    have hf := integrable_triangleDefect μ (f0 i) (f1 i) (f2 i) (hf0 i) (hf1 i) (hf2 i)
    rw [dist_eq_norm,←integral_sub hf hg]
    exact norm_integral_le_integral_norm _)

 theorem ae_triangleDefect_eq_zero_of_tendsto_integral_zero
    {ι X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (l : Filter ι) [NeBot l]
    (f0 f1 f2 : ι→X→E) (g0 g1 g2 : X→E)
    (hf0 : ∀i,Integrable (f0 i) μ) (hf1 : ∀i,Integrable (f1 i) μ)
    (hf2 : ∀i,Integrable (f2 i) μ)
    (hg0 : Integrable g0 μ) (hg1 : Integrable g1 μ) (hg2 : Integrable g2 μ)
    (h0 : Tendsto (fun i => ∫x,‖f0 i x-g0 x‖ ∂μ) l (𝓝 0))
    (h1 : Tendsto (fun i => ∫x,‖f1 i x-g1 x‖ ∂μ) l (𝓝 0))
    (h2 : Tendsto (fun i => ∫x,‖f2 i x-g2 x‖ ∂μ) l (𝓝 0))
    (hzero : Tendsto (fun i => ∫x,triangleDefect (f0 i x) (f1 i x) (f2 i x) ∂μ)
      l (𝓝 0)) :
    ∀ᵐ x ∂μ,triangleDefect (g0 x) (g1 x) (g2 x)=0 := by
  have hlimit := tendsto_integral_triangleDefect μ l f0 f1 f2 g0 g1 g2
    hf0 hf1 hf2 hg0 hg1 hg2 h0 h1 h2
  have hvalue : (∫x,triangleDefect (g0 x) (g1 x) (g2 x) ∂μ)=0 :=
    tendsto_nhds_unique hlimit hzero
  exact (integral_eq_zero_iff_of_nonneg
    (fun x => triangleDefect_nonneg (g0 x) (g1 x) (g2 x))
    (integrable_triangleDefect μ g0 g1 g2 hg0 hg1 hg2)).mp hvalue

 theorem ae_no_binary_alternation_of_defect_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (g0 g1 g2 : X→ℝ)
    (h0 : ∀ᵐ x ∂μ,g0 x=0∨g0 x=1) (h1 : ∀ᵐ x ∂μ,g1 x=0∨g1 x=1)
    (h2 : ∀ᵐ x ∂μ,g2 x=0∨g2 x=1)
    (hzero : ∀ᵐ x ∂μ,triangleDefect (g0 x) (g1 x) (g2 x)=0) :
    ∀ᵐ x ∂μ,¬(g0 x=g2 x∧g0 x≠g1 x) := by
  filter_upwards [h0,h1,h2,hzero] with x hx0 hx1 hx2 hz
  intro hbad
  have hb := triangleDefect_binary (g0 x) (g1 x) (g2 x) hx0 hx1 hx2
  rw [if_pos hbad,hz] at hb
  exact (zero_ne_one : (0 : ℝ)≠1) (by linarith only [hb])

 theorem tendsto_right_translated_triangleDefect
    {m : ℕ} {ι E : Type*} [NormedAddCommGroup E] (l : Filter ι)
    (f : ι→CoordinateSpace m→E) (g : CoordinateSpace m→E)
    (hf : ∀i,∀H : ℕ,IntegrableOn (f i) (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hg : ∀H : ℕ,IntegrableOn g (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hconv : ∀H : ℕ,Tendsto (fun i => ∫x in coordinateBox m H,‖f i x-g x‖ ∂volume)
      l (𝓝 0)) (a0 a1 a2 : CoordinateSpace m) (H : ℕ) :
    Tendsto (fun i => ∫x in coordinateBox m H,triangleDefect
      (f i (coordinateRightTranslation a0 x))
      (f i (coordinateRightTranslation a1 x))
      (f i (coordinateRightTranslation a2 x)) ∂volume) l
      (𝓝 (∫x in coordinateBox m H,triangleDefect
        (g (coordinateRightTranslation a0 x))
        (g (coordinateRightTranslation a1 x))
        (g (coordinateRightTranslation a2 x)) ∂volume)) := by
  exact tendsto_integral_triangleDefect (volume.restrict (coordinateBox m H)) l
    (fun i x => f i (coordinateRightTranslation a0 x))
    (fun i x => f i (coordinateRightTranslation a1 x))
    (fun i x => f i (coordinateRightTranslation a2 x))
    (fun x => g (coordinateRightTranslation a0 x))
    (fun x => g (coordinateRightTranslation a1 x))
    (fun x => g (coordinateRightTranslation a2 x))
    (fun i => locally_integrable_comp_right a0 (f i) (hf i) H)
    (fun i => locally_integrable_comp_right a1 (f i) (hf i) H)
    (fun i => locally_integrable_comp_right a2 (f i) (hf i) H)
    (locally_integrable_comp_right a0 g hg H)
    (locally_integrable_comp_right a1 g hg H)
    (locally_integrable_comp_right a2 g hg H)
    (tendsto_localL1_comp_right f g hf hg hconv a0 H)
    (tendsto_localL1_comp_right f g hf hg hconv a1 H)
    (tendsto_localL1_comp_right f g hf hg hconv a2 H)

 theorem ae_right_translated_defect_zero_of_tendsto_zero
    {m : ℕ} {ι E : Type*} [NormedAddCommGroup E] (l : Filter ι) [NeBot l]
    (f : ι→CoordinateSpace m→E) (g : CoordinateSpace m→E)
    (hf : ∀i,∀H : ℕ,IntegrableOn (f i) (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hg : ∀H : ℕ,IntegrableOn g (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hconv : ∀H : ℕ,Tendsto (fun i => ∫x in coordinateBox m H,‖f i x-g x‖ ∂volume)
      l (𝓝 0)) (a0 a1 a2 : CoordinateSpace m) (H : ℕ)
    (hzero : Tendsto (fun i => ∫x in coordinateBox m H,triangleDefect
      (f i (coordinateRightTranslation a0 x))
      (f i (coordinateRightTranslation a1 x))
      (f i (coordinateRightTranslation a2 x)) ∂volume) l (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict (coordinateBox m H),triangleDefect
      (g (coordinateRightTranslation a0 x))
      (g (coordinateRightTranslation a1 x))
      (g (coordinateRightTranslation a2 x))=0 := by
  have hlimit := tendsto_right_translated_triangleDefect l f g hf hg hconv a0 a1 a2 H
  have hvalue : (∫x in coordinateBox m H,triangleDefect
      (g (coordinateRightTranslation a0 x))
      (g (coordinateRightTranslation a1 x))
      (g (coordinateRightTranslation a2 x)) ∂volume)=0 := tendsto_nhds_unique hlimit hzero
  exact (integral_eq_zero_iff_of_nonneg
    (fun x => triangleDefect_nonneg _ _ _)
    (integrable_triangleDefect (volume.restrict (coordinateBox m H)) _ _ _
      (locally_integrable_comp_right a0 g hg H)
      (locally_integrable_comp_right a1 g hg H)
      (locally_integrable_comp_right a2 g hg H))).mp hvalue

end
end RicciVerification.HeisenbergTranslatedDefectLimits

#print axioms RicciVerification.HeisenbergTranslatedDefectLimits.tendsto_integral_norm_sub_triangleDefect
#print axioms RicciVerification.HeisenbergTranslatedDefectLimits.tendsto_integral_triangleDefect
#print axioms RicciVerification.HeisenbergTranslatedDefectLimits.ae_triangleDefect_eq_zero_of_tendsto_integral_zero
#print axioms RicciVerification.HeisenbergTranslatedDefectLimits.ae_no_binary_alternation_of_defect_zero
#print axioms RicciVerification.HeisenbergTranslatedDefectLimits.tendsto_right_translated_triangleDefect
#print axioms RicciVerification.HeisenbergTranslatedDefectLimits.ae_right_translated_defect_zero_of_tendsto_zero
