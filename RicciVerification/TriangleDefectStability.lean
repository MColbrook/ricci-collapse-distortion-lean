module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Kernel-proved triangle-defect stability for sampled cut values.
Primary GPT-6 assembly reuses the canonical norm triangle inequality and
Bochner integrability, monotonicity and linearity. Original pinned Mathlib
Apache2 attribution is retained, including Jeremy Avigad, Mario Carneiro,
Johannes Holzl, Yury Kudryashov, Zhouhang Zhou and Remy Degenne.

The nonnegative defect is norm(a-b)+norm(b-c)-norm(a-c). For real binary
values it is exactly two at patterns 010 and 101 and zero otherwise.
The explicit perturbation constant is two for each of the three sampled
values. Its integral version keeps all six integrability hypotheses.
This is an analytic supplier; it asserts no discrete-to-continuum sampling
identity, horizontal monotonicity, classification or NY endpoint. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open MeasureTheory
namespace RicciVerification.TriangleDefectStability
universe u v
variable {E : Type u} [NormedAddCommGroup E]

 def triangleDefect (a b c : E) : ℝ := ‖a-b‖+‖b-c‖-‖a-c‖

 theorem four_point_norm_le (a b a' b' : E) :
    ‖a-b‖≤‖a-a'‖+‖a'-b'‖+‖b-b'‖ := by
  calc
    _≤‖a-a'‖+‖a'-b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤‖a-a'‖+(‖a'-b'‖+‖b'-b‖) :=
      add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _=_ := by rw [norm_sub_rev b' b]; ring

 theorem triangleDefect_nonneg (a b c : E) : 0≤triangleDefect a b c := by
  unfold triangleDefect
  linarith only [norm_sub_le_norm_sub_add_norm_sub a b c]

 theorem triangleDefect_sub_le (a b c a' b' c' : E) :
    triangleDefect a b c-triangleDefect a' b' c'≤
      2*(‖a-a'‖+‖b-b'‖+‖c-c'‖) := by
  have h1 := four_point_norm_le a b a' b'
  have h2 := four_point_norm_le b c b' c'
  have h3 := four_point_norm_le a' c' a c
  rw [norm_sub_rev a' a,norm_sub_rev c' c] at h3
  unfold triangleDefect
  linarith only [h1,h2,h3]

 theorem triangleDefect_lipschitz (a b c a' b' c' : E) :
    |triangleDefect a b c-triangleDefect a' b' c'|≤
      2*(‖a-a'‖+‖b-b'‖+‖c-c'‖) := by
  apply abs_le.mpr
  constructor
  · have h := triangleDefect_sub_le a' b' c' a b c
    rw [norm_sub_rev a' a,norm_sub_rev b' b,norm_sub_rev c' c] at h
    linarith only [h]
  · exact triangleDefect_sub_le a b c a' b' c'

 theorem triangleDefect_binary (a b c : ℝ)
    (ha : a=0∨a=1) (hb : b=0∨b=1) (hc : c=0∨c=1) :
    triangleDefect a b c=if a=c∧a≠b then (2 : ℝ) else 0 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> norm_num [triangleDefect]

 theorem integrable_triangleDefect {X : Type v} [MeasurableSpace X]
    (μ : Measure X) (f0 f1 f2 : X→E)
    (h0 : Integrable f0 μ) (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) :
    Integrable (fun x => triangleDefect (f0 x) (f1 x) (f2 x)) μ := by
  unfold triangleDefect
  exact ((h0.sub h1).norm.add (h1.sub h2).norm).sub (h0.sub h2).norm

 theorem integral_norm_sub_triangleDefect_le {X : Type v} [MeasurableSpace X]
    (μ : Measure X) (f0 f1 f2 g0 g1 g2 : X→E)
    (hf0 : Integrable f0 μ) (hf1 : Integrable f1 μ) (hf2 : Integrable f2 μ)
    (hg0 : Integrable g0 μ) (hg1 : Integrable g1 μ) (hg2 : Integrable g2 μ) :
    (∫x : X,‖triangleDefect (f0 x) (f1 x) (f2 x)-
      triangleDefect (g0 x) (g1 x) (g2 x)‖ ∂μ)≤
      2*((∫x : X,‖f0 x-g0 x‖ ∂μ)+(∫x : X,‖f1 x-g1 x‖ ∂μ)+
        (∫x : X,‖f2 x-g2 x‖ ∂μ)) := by
  have hi0 : Integrable (fun x => ‖f0 x-g0 x‖) μ := (hf0.sub hg0).norm
  have hi1 : Integrable (fun x => ‖f1 x-g1 x‖) μ := (hf1.sub hg1).norm
  have hi2 : Integrable (fun x => ‖f2 x-g2 x‖) μ := (hf2.sub hg2).norm
  have his : Integrable (fun x => ‖f0 x-g0 x‖+‖f1 x-g1 x‖) μ := hi0.add hi1
  have hir : Integrable (fun x => 2*(‖f0 x-g0 x‖+‖f1 x-g1 x‖+‖f2 x-g2 x‖)) μ :=
    (his.add hi2).const_mul (2 : ℝ)
  have hil : Integrable (fun x => ‖triangleDefect (f0 x) (f1 x) (f2 x)-
      triangleDefect (g0 x) (g1 x) (g2 x)‖) μ :=
    ((integrable_triangleDefect μ f0 f1 f2 hf0 hf1 hf2).sub
      (integrable_triangleDefect μ g0 g1 g2 hg0 hg1 hg2)).norm
  calc
    _≤(∫x : X,2*(‖f0 x-g0 x‖+‖f1 x-g1 x‖+‖f2 x-g2 x‖) ∂μ) :=
      integral_mono hil hir (fun x => by
        simpa only [Real.norm_eq_abs] using
          triangleDefect_lipschitz (f0 x) (f1 x) (f2 x) (g0 x) (g1 x) (g2 x))
    _=_ := by rw [integral_const_mul,integral_add his hi2,integral_add hi0 hi1]

end RicciVerification.TriangleDefectStability

#print axioms RicciVerification.TriangleDefectStability.triangleDefect
#print axioms RicciVerification.TriangleDefectStability.four_point_norm_le
#print axioms RicciVerification.TriangleDefectStability.triangleDefect_nonneg
#print axioms RicciVerification.TriangleDefectStability.triangleDefect_sub_le
#print axioms RicciVerification.TriangleDefectStability.triangleDefect_lipschitz
#print axioms RicciVerification.TriangleDefectStability.triangleDefect_binary
#print axioms RicciVerification.TriangleDefectStability.integrable_triangleDefect
#print axioms RicciVerification.TriangleDefectStability.integral_norm_sub_triangleDefect_le
