module

public import RicciVerification.HeisenbergLatticeSamplingLimit
public import RicciVerification.HeisenbergTileIndexLocalization
public import RicciVerification.HeisenbergFiniteRegionLift
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual bad-start counts control integrals of sampled binary triangle defects.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream exact finite lifts, tile-index localization,
sampled limits and triangle-defect planning, and is excluded from
independent complete-body reviews of this implementation. The author
ran no Lean, SSH, native checks, logs or Comparator.

badStarts is an actual finite filter of P. It selects exactly the binary
patterns 010 and 101 at the ordered right samples p*a0,p*a1,p*a2.
Whenever the actual scaled tile index lies in P, the defect is POINTWISE
twice the actual scaled cut function of that finite bad-start set. The
binary identity is algebraic for every real scale; integral and
integrability statements retain r>0.

The actual global mass of a scaled finite cut is card/r^(2m+2), obtained
from the owned exact finite-region norm integral and pointwise
nonnegativity. The local upper bound assumes only the displayed actual
index coverage of its measurable region. It does not assume the desired
integral estimate. The H5 box application supplies the coverage from the
proved signed-index localization in leftWordBall 1 (14*(H+4)*r), for
natural r>=1 and every natural H, including zero.

An optional finite global support is explicitly constructed as the union
of the three right-shifted copies A*a_i inverse. Outside that support all
three samples vanish. This gives a pointwise GLOBAL identity and the
exact global defect integral twice its actual bad-start cardinality
divided by r^(2m+2). The right shift/inverse order is the actual
noncommutative source order.

Every natural rank, including zero, and arbitrary signed lattice sample
parameters are included in the general results. No source regularity,
vanishing defects, bad-triple count asymptotics, monotonicity,
classification or Naor--Young endpoint is assumed or concluded.
The binary triangle truth table retains primary TriangleDefectStability
authorship. The exact lift, finite-region mass, localization and sampling
suppliers retain their separately credited provenance. Canonical finite
filters/images/unions, Bochner integrals and nonnegative set-integral
comparison retain the pinned Lean/Mathlib original Apache2 attribution,
including Johannes Holzl, Mario Carneiro, Jeremy Avigad, Zhouhang Zhou,
Yury Kudryashov, Sebastien Gouezel and Remy Degenne. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false

open Set Filter MeasureTheory
open scoped BigOperators

namespace RicciVerification.HeisenbergSampledDefectIntegral
noncomputable section
open L1Perimeter TriangleDefectStability
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergCoordinateBoxes HeisenbergCoordinateBoxApproximation
open HeisenbergTileLift HeisenbergFiniteRegionLift
open HeisenbergTileRightAction HeisenbergLatticeSamplingLimit
open HeisenbergTileIndexLocalization

def badStarts {m : ℕ} (A P : Finset (Lattice.Point m))
    (a0 a1 a2 : Lattice.Point m) : Finset (Lattice.Point m) := by
  classical
  exact P.filter (fun p =>
    cutIndicator A (p*a0)=cutIndicator A (p*a2) ∧
      cutIndicator A (p*a0)≠cutIndicator A (p*a1))

theorem mem_badStarts {m : ℕ} (A P : Finset (Lattice.Point m))
    (a0 a1 a2 p : Lattice.Point m) :
    p∈badStarts A P a0 a1 a2 ↔ p∈P ∧
      cutIndicator A (p*a0)=cutIndicator A (p*a2) ∧
        cutIndicator A (p*a0)≠cutIndicator A (p*a1) := by
  classical
  exact Finset.mem_filter

theorem cutIndicator_binary {m : ℕ} (A : Finset (Lattice.Point m))
    (p : Lattice.Point m) :
    cutIndicator A p=0 ∨ cutIndicator A p=1 := by
  classical
  unfold cutIndicator
  split_ifs <;> simp

theorem scaledCutFunction_nonneg {m : ℕ} (r : ℝ)
    (A : Finset (Lattice.Point m)) (x : CoordinateSpace m) :
    0≤scaledCutFunction r A x := by
  classical
  rw [scaledCutFunction_eq_cutIndicator_scaledTileIndex]
  unfold cutIndicator
  split_ifs <;> norm_num

theorem integrable_sampledTriangleDefect {m : ℕ} {r : ℝ} (hr : 0<r)
    (A : Finset (Lattice.Point m)) (a0 a1 a2 : Lattice.Point m) :
    Integrable (fun x : CoordinateSpace m => triangleDefect
      (latticeSample r a0 A x) (latticeSample r a1 A x) (latticeSample r a2 A x))
      (volume : Measure (CoordinateSpace m)) :=
  integrable_triangleDefect volume (latticeSample r a0 A)
    (latticeSample r a1 A) (latticeSample r a2 A)
    (integrable_latticeSample hr A a0)
    (integrable_latticeSample hr A a1)
    (integrable_latticeSample hr A a2)

theorem sampledTriangleDefect_eq_badStarts {m : ℕ} (r : ℝ)
    (A P : Finset (Lattice.Point m)) (a0 a1 a2 : Lattice.Point m)
    (x : CoordinateSpace m) (hx : scaledTileIndex r x∈P) :
    triangleDefect (latticeSample r a0 A x) (latticeSample r a1 A x)
      (latticeSample r a2 A x)=2*scaledCutFunction r (badStarts A P a0 a1 a2) x := by
  classical
  unfold latticeSample
  rw [triangleDefect_binary _ _ _
    (cutIndicator_binary A _) (cutIndicator_binary A _) (cutIndicator_binary A _),
    scaledCutFunction_eq_cutIndicator_scaledTileIndex]
  by_cases hbad :
      cutIndicator A (scaledTileIndex r x*a0)=cutIndicator A (scaledTileIndex r x*a2) ∧
        cutIndicator A (scaledTileIndex r x*a0)≠cutIndicator A (scaledTileIndex r x*a1)
  · have hm : scaledTileIndex r x∈badStarts A P a0 a1 a2 :=
      (mem_badStarts A P a0 a1 a2 _).mpr ⟨hx,hbad⟩
    rw [if_pos hbad]
    simp only [cutIndicator,if_pos hm,mul_one]
  · have hm : scaledTileIndex r x∉badStarts A P a0 a1 a2 := by
      intro hh
      exact hbad ((mem_badStarts A P a0 a1 a2 _).mp hh).2
    rw [if_neg hbad]
    simp only [cutIndicator,if_neg hm,mul_zero]

theorem integral_scaledCutFunction {m : ℕ} {r : ℝ} (hr : 0<r)
    (A : Finset (Lattice.Point m)) :
    (∫x : CoordinateSpace m,scaledCutFunction r A x ∂volume)=
      (A.card : ℝ)/r^(2*m+2) := by
  calc
    _=(∫x : CoordinateSpace m,‖scaledCutFunction r A x‖ ∂volume) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        change scaledCutFunction r A x=‖scaledCutFunction r A x‖
        rw [Real.norm_eq_abs,abs_of_nonneg (scaledCutFunction_nonneg r A x)])
    _=(r^(2*m+2))⁻¹*(∑_q∈A,|(1 : ℝ)|) :=
      integral_norm_scaledRegionLift hr A (fun _ => (1 : ℝ))
    _=_ := by
      simp only [abs_one,Finset.sum_const,nsmul_eq_mul,mul_one]
      rw [div_eq_mul_inv]
      ring

theorem integral_sampledTriangleDefect_le {m : ℕ} {r : ℝ} (hr : 0<r)
    (A P : Finset (Lattice.Point m)) (a0 a1 a2 : Lattice.Point m)
    (S : Set (CoordinateSpace m)) (hS : MeasurableSet S)
    (hcover : ∀x∈S,scaledTileIndex r x∈P) :
    (∫x in S,triangleDefect
      (latticeSample r a0 A x) (latticeSample r a1 A x) (latticeSample r a2 A x) ∂volume)≤
      2*(badStarts A P a0 a1 a2).card/r^(2*m+2) := by
  have he :
      (∫x in S,triangleDefect
        (latticeSample r a0 A x) (latticeSample r a1 A x) (latticeSample r a2 A x) ∂volume)=
      (∫x in S,2*scaledCutFunction r (badStarts A P a0 a1 a2) x ∂volume) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hS] with x hx
    exact sampledTriangleDefect_eq_badStarts r A P a0 a1 a2 x (hcover x hx)
  calc
    _=2*(∫x in S,scaledCutFunction r (badStarts A P a0 a1 a2) x ∂volume) := by
      rw [he,integral_const_mul]
    _≤2*(∫x : CoordinateSpace m,scaledCutFunction r (badStarts A P a0 a1 a2) x ∂volume) :=
      mul_le_mul_of_nonneg_left
        (setIntegral_le_integral
          (integrable_scaledCutFunction hr (badStarts A P a0 a1 a2))
          (Eventually.of_forall (fun x =>
            scaledCutFunction_nonneg r (badStarts A P a0 a1 a2) x)))
        (by norm_num)
    _=_ := by
      rw [integral_scaledCutFunction hr]
      ring

theorem coordinateBox_scaledTileIndex_mem_leftWordBall {r : ℕ} (hr : 1≤r)
    (H : ℕ) (x : CoordinateSpace 2) (hx : x∈coordinateBox 2 H) :
    scaledTileIndex (r : ℝ) x∈leftWordBall (1 : Lattice.Point 2) (14*(H+4)*r) := by
  have hc := (mem_coordinateBox x).mp hx
  change coordinateTileIndex (coordinateDilation (r : ℝ) x)∈_
  exact coordinateTileIndex_mem_identity_leftWordBall hr H x hc.1 hc.2.1 hc.2.2

theorem integral_sampledTriangleDefect_coordinateBox_le {m H : ℕ} {r : ℝ}
    (hr : 0<r) (A P : Finset (Lattice.Point m)) (a0 a1 a2 : Lattice.Point m)
    (hcover : ∀x∈coordinateBox m H,scaledTileIndex r x∈P) :
    (∫x in coordinateBox m H,triangleDefect
      (latticeSample r a0 A x) (latticeSample r a1 A x) (latticeSample r a2 A x) ∂volume)≤
      2*(badStarts A P a0 a1 a2).card/r^(2*m+2) :=
  integral_sampledTriangleDefect_le hr A P a0 a1 a2 (coordinateBox m H)
    (measurableSet_coordinateBox m H) hcover

theorem integral_sampledTriangleDefect_H5_le {r : ℕ} (hr : 1≤r)
    (H : ℕ) (A : Finset (Lattice.Point 2)) (a0 a1 a2 : Lattice.Point 2) :
    (∫x in coordinateBox 2 H,triangleDefect
      (latticeSample (r : ℝ) a0 A x) (latticeSample (r : ℝ) a1 A x)
      (latticeSample (r : ℝ) a2 A x) ∂volume)≤
      2*(badStarts A (leftWordBall (1 : Lattice.Point 2) (14*(H+4)*r)) a0 a1 a2).card/
        (r : ℝ)^6 := by
  have hrR : 0<(r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  exact integral_sampledTriangleDefect_coordinateBox_le hrR A
    (leftWordBall (1 : Lattice.Point 2) (14*(H+4)*r)) a0 a1 a2
    (fun x hx => coordinateBox_scaledTileIndex_mem_leftWordBall hr H x hx)

/-- Explicit finite support of every possible nonzero sample. -/
def samplingSupport {m : ℕ} (A : Finset (Lattice.Point m))
    (a0 a1 a2 : Lattice.Point m) : Finset (Lattice.Point m) := by
  classical
  exact ((A.image (fun p => p*a0⁻¹)) ∪ (A.image (fun p => p*a1⁻¹))) ∪
    (A.image (fun p => p*a2⁻¹))

theorem cutIndicator_zero_of_not_mem_samplingSupport {m : ℕ}
    (A : Finset (Lattice.Point m)) (a0 a1 a2 p : Lattice.Point m)
    (hp : p∉samplingSupport A a0 a1 a2) :
    cutIndicator A (p*a0)=0 ∧ cutIndicator A (p*a1)=0 ∧ cutIndicator A (p*a2)=0 := by
  classical
  have h0 : p*a0∉A := by
    intro hm
    apply hp
    change p∈((A.image (fun q => q*a0⁻¹)) ∪ (A.image (fun q => q*a1⁻¹))) ∪
      (A.image (fun q => q*a2⁻¹))
    exact Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨p*a0,hm,by simp⟩))))
  have h1 : p*a1∉A := by
    intro hm
    apply hp
    change p∈((A.image (fun q => q*a0⁻¹)) ∪ (A.image (fun q => q*a1⁻¹))) ∪
      (A.image (fun q => q*a2⁻¹))
    exact Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨p*a1,hm,by simp⟩))))
  have h2 : p*a2∉A := by
    intro hm
    apply hp
    change p∈((A.image (fun q => q*a0⁻¹)) ∪ (A.image (fun q => q*a1⁻¹))) ∪
      (A.image (fun q => q*a2⁻¹))
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨p*a2,hm,by simp⟩))
  simp only [cutIndicator,if_neg h0,if_neg h1,if_neg h2,and_self]

theorem sampledTriangleDefect_eq_global_badStarts {m : ℕ} (r : ℝ)
    (A : Finset (Lattice.Point m)) (a0 a1 a2 : Lattice.Point m)
    (x : CoordinateSpace m) :
    triangleDefect (latticeSample r a0 A x) (latticeSample r a1 A x)
      (latticeSample r a2 A x)=
      2*scaledCutFunction r (badStarts A (samplingSupport A a0 a1 a2) a0 a1 a2) x := by
  classical
  by_cases hx : scaledTileIndex r x∈samplingSupport A a0 a1 a2
  · exact sampledTriangleDefect_eq_badStarts r A (samplingSupport A a0 a1 a2) a0 a1 a2 x hx
  · obtain ⟨h0,h1,h2⟩ :=
      cutIndicator_zero_of_not_mem_samplingSupport A a0 a1 a2 (scaledTileIndex r x) hx
    have hbad : scaledTileIndex r x∉
        badStarts A (samplingSupport A a0 a1 a2) a0 a1 a2 := by
      intro hh
      exact hx ((mem_badStarts A (samplingSupport A a0 a1 a2) a0 a1 a2 _).mp hh).1
    rw [scaledCutFunction_eq_cutIndicator_scaledTileIndex]
    change triangleDefect
      (cutIndicator A (scaledTileIndex r x*a0))
      (cutIndicator A (scaledTileIndex r x*a1))
      (cutIndicator A (scaledTileIndex r x*a2))=_
    rw [h0,h1,h2]
    simp only [triangleDefect,sub_self,norm_zero,zero_add,cutIndicator,if_neg hbad,mul_zero]

theorem integral_sampledTriangleDefect_global {m : ℕ} {r : ℝ} (hr : 0<r)
    (A : Finset (Lattice.Point m)) (a0 a1 a2 : Lattice.Point m) :
    (∫x : CoordinateSpace m,triangleDefect
      (latticeSample r a0 A x) (latticeSample r a1 A x) (latticeSample r a2 A x) ∂volume)=
      2*(badStarts A (samplingSupport A a0 a1 a2) a0 a1 a2).card/r^(2*m+2) := by
  calc
    _=(∫x : CoordinateSpace m,2*scaledCutFunction r
        (badStarts A (samplingSupport A a0 a1 a2) a0 a1 a2) x ∂volume) :=
      integral_congr_ae (Eventually.of_forall (fun x =>
        sampledTriangleDefect_eq_global_badStarts r A a0 a1 a2 x))
    _=_ := by
      rw [integral_const_mul,integral_scaledCutFunction hr]
      ring

end
end RicciVerification.HeisenbergSampledDefectIntegral

#print axioms RicciVerification.HeisenbergSampledDefectIntegral.badStarts
#print axioms RicciVerification.HeisenbergSampledDefectIntegral.mem_badStarts
#print axioms RicciVerification.HeisenbergSampledDefectIntegral.cutIndicator_binary
#print axioms RicciVerification.HeisenbergSampledDefectIntegral.scaledCutFunction_nonneg
#print axioms RicciVerification.HeisenbergSampledDefectIntegral.integrable_sampledTriangleDefect
#print axioms RicciVerification.HeisenbergSampledDefectIntegral.sampledTriangleDefect_eq_badStarts
#print axioms RicciVerification.HeisenbergSampledDefectIntegral.integral_scaledCutFunction
#print axioms RicciVerification.HeisenbergSampledDefectIntegral.integral_sampledTriangleDefect_le
#print axioms RicciVerification.HeisenbergSampledDefectIntegral.coordinateBox_scaledTileIndex_mem_leftWordBall
#print axioms RicciVerification.HeisenbergSampledDefectIntegral.integral_sampledTriangleDefect_coordinateBox_le
#print axioms RicciVerification.HeisenbergSampledDefectIntegral.integral_sampledTriangleDefect_H5_le
#print axioms RicciVerification.HeisenbergSampledDefectIntegral.samplingSupport
#print axioms RicciVerification.HeisenbergSampledDefectIntegral.cutIndicator_zero_of_not_mem_samplingSupport
#print axioms RicciVerification.HeisenbergSampledDefectIntegral.sampledTriangleDefect_eq_global_badStarts
#print axioms RicciVerification.HeisenbergSampledDefectIntegral.integral_sampledTriangleDefect_global