module

public import RicciVerification.HeisenbergCutL1Representation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.Neighborhoods

/-! Local L1 limits of actual cuts have actual measurable indicator representatives.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream cut lifts, local L1 representation and
common-ambient compactness planning and is excluded from independent
complete-body reviews of this implementation. The author ran no Lean,
SSH, native checks, logs or Comparator.

The scalar cut is exactly the owned scaledCutFunction. Its actual local
L1 representative is binary almost everywhere for the EXACT restricted
boxMeasure. A convergent sequence in the actual L1 space first converges
in measure by the pinned tendstoInMeasure_of_tendsto_Lp theorem. The pinned
TendstoInMeasure.exists_seq_tendsto_ae theorem then extracts a genuinely
almost-everywhere convergent subsequence. Countably many binary-value
events are intersected, and the real closed set {0,1} contains the
pointwise limit. Pointwise convergence is not assumed as a premise.

The representative set is the measurable equality set {x | u x=1},
using the canonical measurable representative of L1. Its actual indicator
is almost everywhere equal to u and is integrable for the same measure.
The generic closure argument needs only a measurable domain and an
arbitrary measure, with no global finite-volume or sigma-finiteness
premise. All natural ranks and H=0 are included. Actual cut scales are
positive, but need not diverge. No regularity, BV, halfspace, phase
classification, fixed-start null pullback or NY endpoint is asserted.

The convergence-in-measure/subsequence API retains Remy Degenne's and
Kexing Ying's original Apache2 attribution. The canonical L1 quotient and
measurable representative retain Zhouhang Zhou's and the original pinned
Mathlib contributors' attribution; countable AE intersections, closed-set
limits, measurable equality sets and Bochner integrability retain their
original Mathlib/Lean attribution through the explicit imports. Owned
actual cuts and local L1 suppliers retain their separate source provenance. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace RicciVerification.HeisenbergCutIndicatorLimits
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxApproximation
open HeisenbergCutL1Representation

/-- This pointwise binary statement is algebraic, for every raw real scale. -/
theorem scaledCutFunction_binary {m : ℕ} (r : ℝ)
    (A : Finset (Lattice.Point m)) (x : CoordinateSpace m) :
    scaledCutFunction r A x=0 ∨ scaledCutFunction r A x=1 := by
  classical
  rw [scaledCutFunction_apply]
  unfold L1Perimeter.cutIndicator
  split_ifs <;> simp

theorem localCut_ae_binary {m : ℕ} (H : ℕ) (r : ℝ) (hr : 0<r)
    (A : Finset (Lattice.Point m)) :
    ∀ᵐ x ∂boxMeasure m H,
      (localCut H r hr A : CoordinateSpace m→ℝ) x=0 ∨
        (localCut H r hr A : CoordinateSpace m→ℝ) x=1 := by
  have he :
      (localCut H r hr A : CoordinateSpace m→ℝ)=ᵐ[boxMeasure m H]
        scaledCutFunction r A :=
    coe_toLocalL1 H (scaledCutFunction r A) (integrable_scaledCutFunction hr A)
  filter_upwards [he] with x hx
  rw [hx]
  exact scaledCutFunction_binary r A x

/-- Actual L1 convergence plus binary values gives binary values for the limit. -/
theorem ae_binary_of_tendsto_L1 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : ℕ→MeasureTheory.Lp ℝ 1 μ)
    (u : MeasureTheory.Lp ℝ 1 μ)
    (hlim : Tendsto f atTop (𝓝 u))
    (hbinary : ∀j : ℕ,∀ᵐ x ∂μ,f j x=0 ∨ f j x=1) :
    ∀ᵐ x ∂μ,u x=0 ∨ u x=1 := by
  letI : Fact ((1 : ℝ≥0∞)≤1) := ⟨le_rfl⟩
  obtain ⟨ns,_hns,hseq⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ,∀j : ℕ,f j x=0 ∨ f j x=1 :=
    ae_all_iff.mpr hbinary
  have hclosed : IsClosed (({0} : Set ℝ)∪({1} : Set ℝ)) :=
    isClosed_singleton.union isClosed_singleton
  filter_upwards [hseq,hall] with x hxseq hxbinary
  have hstay :
      ∀ᶠ j : ℕ in atTop,f (ns j) x∈({0} : Set ℝ)∪({1} : Set ℝ) :=
    Filter.Eventually.of_forall (fun j => by
      simpa only [Set.mem_union,Set.mem_singleton_iff] using hxbinary (ns j))
  have hmem := hclosed.mem_of_tendsto hxseq hstay
  simpa only [Set.mem_union,Set.mem_singleton_iff] using hmem

theorem localCut_limit_ae_binary {m : ℕ} (H : ℕ)
    (r : ℕ→ℝ) (hr : ∀j,0<r j) (A : ℕ→Finset (Lattice.Point m))
    (u : LocalL1 m H)
    (hlim : Tendsto (fun j : ℕ => localCut H (r j) (hr j) (A j)) atTop (𝓝 u)) :
    ∀ᵐ x ∂boxMeasure m H,
      (u : CoordinateSpace m→ℝ) x=0 ∨ (u : CoordinateSpace m→ℝ) x=1 :=
  ae_binary_of_tendsto_L1 (boxMeasure m H)
    (fun j => localCut H (r j) (hr j) (A j)) u hlim
    (fun j => localCut_ae_binary H (r j) (hr j) (A j))

/-- The set uses the genuine canonical measurable representative of the L1 object. -/
def oneSet {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : MeasureTheory.Lp ℝ 1 μ) : Set X :=
  {x | u x=1}

theorem measurableSet_oneSet {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : MeasureTheory.Lp ℝ 1 μ) : MeasurableSet (oneSet u) := by
  exact measurableSet_eq_fun (L1.measurable_coeFn u) measurable_const

theorem ae_eq_indicator_oneSet_of_ae_binary {X : Type*}
    [MeasurableSpace X] {μ : Measure X} (u : MeasureTheory.Lp ℝ 1 μ)
    (hbinary : ∀ᵐ x ∂μ,u x=0 ∨ u x=1) :
    (u : X→ℝ)=ᵐ[μ](oneSet u).indicator (fun _ : X => (1 : ℝ)) := by
  classical
  filter_upwards [hbinary] with x hx
  by_cases hx1 : u x=1
  · have hm : x∈oneSet u := hx1
    rw [Set.indicator_of_mem hm]
    exact hx1
  · have hm : x∉oneSet u := hx1
    rw [Set.indicator_of_notMem hm]
    exact hx.resolve_right hx1

theorem integrable_indicator_oneSet_of_ae_binary {X : Type*}
    [MeasurableSpace X] {μ : Measure X} (u : MeasureTheory.Lp ℝ 1 μ)
    (hbinary : ∀ᵐ x ∂μ,u x=0 ∨ u x=1) :
    Integrable ((oneSet u).indicator (fun _ : X => (1 : ℝ))) μ :=
  (L1.integrable_coeFn u).congr (ae_eq_indicator_oneSet_of_ae_binary u hbinary)

/-- The indicator also determines exactly the same actual L1 quotient object. -/
theorem toL1_indicator_oneSet_eq_of_ae_binary {X : Type*}
    [MeasurableSpace X] {μ : Measure X} (u : MeasureTheory.Lp ℝ 1 μ)
    (hbinary : ∀ᵐ x ∂μ,u x=0 ∨ u x=1) :
    (integrable_indicator_oneSet_of_ae_binary u hbinary).toL1
      ((oneSet u).indicator (fun _ : X => (1 : ℝ)))=u := by
  have hu : Integrable (u : X→ℝ) μ := L1.integrable_coeFn u
  have hE := integrable_indicator_oneSet_of_ae_binary u hbinary
  calc
    _=hu.toL1 (u : X→ℝ) :=
      (Integrable.toL1_eq_toL1_iff _ _ hE hu).mpr
        (ae_eq_indicator_oneSet_of_ae_binary u hbinary).symm
    _=u := Integrable.toL1_coeFn u hu

theorem localCut_limit_ae_indicator {m : ℕ} (H : ℕ)
    (r : ℕ→ℝ) (hr : ∀j,0<r j) (A : ℕ→Finset (Lattice.Point m))
    (u : LocalL1 m H)
    (hlim : Tendsto (fun j : ℕ => localCut H (r j) (hr j) (A j)) atTop (𝓝 u)) :
    (u : CoordinateSpace m→ℝ)=ᵐ[boxMeasure m H]
      (oneSet u).indicator (fun _ : CoordinateSpace m => (1 : ℝ)) :=
  ae_eq_indicator_oneSet_of_ae_binary u (localCut_limit_ae_binary H r hr A u hlim)

theorem localCut_limit_exists_measurable_indicator {m : ℕ} (H : ℕ)
    (r : ℕ→ℝ) (hr : ∀j,0<r j) (A : ℕ→Finset (Lattice.Point m))
    (u : LocalL1 m H)
    (hlim : Tendsto (fun j : ℕ => localCut H (r j) (hr j) (A j)) atTop (𝓝 u)) :
    ∃E : Set (CoordinateSpace m),MeasurableSet E ∧
      (u : CoordinateSpace m→ℝ)=ᵐ[boxMeasure m H]
        E.indicator (fun _ : CoordinateSpace m => (1 : ℝ)) :=
  ⟨oneSet u,measurableSet_oneSet u,localCut_limit_ae_indicator H r hr A u hlim⟩

end
end RicciVerification.HeisenbergCutIndicatorLimits

#print axioms RicciVerification.HeisenbergCutIndicatorLimits.scaledCutFunction_binary
#print axioms RicciVerification.HeisenbergCutIndicatorLimits.localCut_ae_binary
#print axioms RicciVerification.HeisenbergCutIndicatorLimits.ae_binary_of_tendsto_L1
#print axioms RicciVerification.HeisenbergCutIndicatorLimits.localCut_limit_ae_binary
#print axioms RicciVerification.HeisenbergCutIndicatorLimits.oneSet
#print axioms RicciVerification.HeisenbergCutIndicatorLimits.measurableSet_oneSet
#print axioms RicciVerification.HeisenbergCutIndicatorLimits.ae_eq_indicator_oneSet_of_ae_binary
#print axioms RicciVerification.HeisenbergCutIndicatorLimits.integrable_indicator_oneSet_of_ae_binary
#print axioms RicciVerification.HeisenbergCutIndicatorLimits.toL1_indicator_oneSet_eq_of_ae_binary
#print axioms RicciVerification.HeisenbergCutIndicatorLimits.localCut_limit_ae_indicator
#print axioms RicciVerification.HeisenbergCutIndicatorLimits.localCut_limit_exists_measurable_indicator