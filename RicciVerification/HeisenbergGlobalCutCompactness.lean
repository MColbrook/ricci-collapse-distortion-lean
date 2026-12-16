module

public import RicciVerification.HeisenbergAllBoxSubsequence
public import RicciVerification.HeisenbergLocalL1Restriction
public import RicciVerification.LocalSetGluing
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! One actual global measurable indicator limit along one common subsequence.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream local restrictions, all-box extraction, actual
cut lifts and gluing planning and is excluded from independent
complete-body reviews of this implementation. The author ran no Lean,
SSH, native checks, logs or Comparator.

For a family of local limits of the SAME cut sequence, restriction and
uniqueness of limits prove AE representative equality on every smaller
box. The overlap hypothesis required by the generic LocalSetGluing
supplier is then PROVED: for H<=K the equality holds on box H; for K<=H
the equality on box K is lifted by ae_restrict_iff' to a conditional AE
statement under volume and restricted to box H. No arbitrary overlap
compatibility premise is added.

The global set is exactly the countable union of coordinateBox m H
intersect oneSet(u H). It is measurable, and its indicator equals each
local limit almost everywhere on that local box. Integrability is local:
it follows by AE equality with the actual local L1 representative. No
global integrability or finite total volume is assumed or asserted.

The H5 application constructs ONE strictly increasing phi from the owned
actual all-box compactness theorem and ONE global measurable E. On every
natural coordinate box, the integral norm error of the actual scaled cut
along phi tends to zero. Every positive natural radius, radius divergence,
common regularity coefficient and eventual scale-coverage hypothesis is
retained. H=0 is included. Box exhaustion is not needed by the stated
all-box convergence theorem and is not asserted here. No phase/BV or
halfspace classification, corona construction or NY endpoint is concluded.

Countable measurable gluing retains the separately credited root supplier
and the original pinned Mathlib attribution, including Johannes Holzl,
Mario Carneiro and Yury Kudryashov. Restricted AE transfer, L1 distance,
Bochner congruence/integrability and metric convergence retain their
original pinned Lean/Mathlib attribution and Apache2 notices, including
Zhouhang Zhou, Sebastien Gouezel and Remy Degenne through the owned imports.
All actual cut, compactness and restriction inputs retain their separately
recorded source provenance. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace RicciVerification.HeisenbergGlobalCutCompactness
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergCoordinateBoxApproximation HeisenbergCutL1Representation
open HeisenbergCutIndicatorLimits HeisenbergLocalL1Restriction
open HeisenbergFinitePrototypeApproximation HeisenbergRegularCutCompactness
open HeisenbergAllBoxSubsequence LocalSetGluing L1Perimeter

/-- The exact masked countable union of the actual local one-sets. -/
def globalLimitSet {m : ℕ} (u : ∀H : ℕ,LocalL1 m H) : Set (CoordinateSpace m) :=
  glueSets (coordinateBox m) (fun H => oneSet (u H))

theorem measurableSet_globalLimitSet {m : ℕ} (u : ∀H : ℕ,LocalL1 m H) :
    MeasurableSet (globalLimitSet u) :=
  measurableSet_glueSets (coordinateBox m) (fun H => oneSet (u H))
    (measurableSet_coordinateBox m) (fun H => measurableSet_oneSet (u H))

/-- The generic gluing overlap hypothesis is derived from common cut limits. -/
theorem localCut_limits_oneSet_overlap {m : ℕ}
    (r : ℕ→ℝ) (hr : ∀j,0<r j) (A : ℕ→Finset (Lattice.Point m))
    (u : ∀H : ℕ,LocalL1 m H)
    (hconv : ∀H : ℕ,
      Tendsto (fun j : ℕ => localCut H (r j) (hr j) (A j)) atTop (𝓝 (u H))) :
    ∀H K : ℕ,∀ᵐ x ∂boxMeasure m H,
      x∈coordinateBox m K→(x∈oneSet (u H)↔x∈oneSet (u K)) := by
  intro H K
  by_cases hHK : H≤K
  · have heq := localCut_limits_ae_eq_on_small_box hHK r hr A
      (u H) (u K) (hconv H) (hconv K)
    filter_upwards [heq] with x hx
    intro _
    change (u H) x=1 ↔ (u K) x=1
    rw [hx]
  · have hKH : K≤H := (lt_of_not_ge hHK).le
    have heq := localCut_limits_ae_eq_on_small_box hKH r hr A
      (u K) (u H) (hconv K) (hconv H)
    have hlocal :
        ∀ᵐ x ∂boxMeasure m K,x∈oneSet (u H)↔x∈oneSet (u K) := by
      filter_upwards [heq] with x hx
      change (u H) x=1 ↔ (u K) x=1
      rw [hx]
    have hglobal :
        ∀ᵐ x ∂(volume : Measure (CoordinateSpace m)),
          x∈coordinateBox m K→(x∈oneSet (u H)↔x∈oneSet (u K)) :=
      (ae_restrict_iff' (measurableSet_coordinateBox m K)).mp hlocal
    exact ae_restrict_of_ae hglobal

theorem globalLimitSet_indicator_ae_local {m : ℕ}
    (r : ℕ→ℝ) (hr : ∀j,0<r j) (A : ℕ→Finset (Lattice.Point m))
    (u : ∀H : ℕ,LocalL1 m H)
    (hconv : ∀H : ℕ,
      Tendsto (fun j : ℕ => localCut H (r j) (hr j) (A j)) atTop (𝓝 (u H)))
    (H : ℕ) :
    (globalLimitSet u).indicator (fun _ : CoordinateSpace m => (1 : ℝ))=ᵐ[boxMeasure m H]
      (oneSet (u H)).indicator (fun _ : CoordinateSpace m => (1 : ℝ)) :=
  ae_indicator_glueSets (volume : Measure (CoordinateSpace m))
    (coordinateBox m) (fun K => oneSet (u K)) (measurableSet_coordinateBox m)
    (localCut_limits_oneSet_overlap r hr A u hconv) H

theorem localLimit_ae_global_indicator {m : ℕ}
    (r : ℕ→ℝ) (hr : ∀j,0<r j) (A : ℕ→Finset (Lattice.Point m))
    (u : ∀H : ℕ,LocalL1 m H)
    (hconv : ∀H : ℕ,
      Tendsto (fun j : ℕ => localCut H (r j) (hr j) (A j)) atTop (𝓝 (u H)))
    (H : ℕ) :
    (u H : CoordinateSpace m→ℝ)=ᵐ[boxMeasure m H]
      (globalLimitSet u).indicator (fun _ : CoordinateSpace m => (1 : ℝ)) :=
  (localCut_limit_ae_indicator H r hr A (u H) (hconv H)).trans
    (globalLimitSet_indicator_ae_local r hr A u hconv H).symm

theorem integrableOn_globalLimitSet_indicator {m : ℕ}
    (r : ℕ→ℝ) (hr : ∀j,0<r j) (A : ℕ→Finset (Lattice.Point m))
    (u : ∀H : ℕ,LocalL1 m H)
    (hconv : ∀H : ℕ,
      Tendsto (fun j : ℕ => localCut H (r j) (hr j) (A j)) atTop (𝓝 (u H)))
    (H : ℕ) :
    IntegrableOn ((globalLimitSet u).indicator (fun _ : CoordinateSpace m => (1 : ℝ)))
      (coordinateBox m H) (volume : Measure (CoordinateSpace m)) :=
  (L1.integrable_coeFn (u H)).congr (localLimit_ae_global_indicator r hr A u hconv H)

theorem localLimit_distance_eq_global_indicator_error {m : ℕ}
    (r : ℕ→ℝ) (hr : ∀j,0<r j) (A : ℕ→Finset (Lattice.Point m))
    (u : ∀H : ℕ,LocalL1 m H)
    (hconv : ∀H : ℕ,
      Tendsto (fun j : ℕ => localCut H (r j) (hr j) (A j)) atTop (𝓝 (u H)))
    (H j : ℕ) :
    dist (localCut H (r j) (hr j) (A j)) (u H)=
      (∫x in coordinateBox m H,
        ‖scaledCutFunction (r j) (A j) x-
          (globalLimitSet u).indicator (fun _ : CoordinateSpace m => (1 : ℝ)) x‖ ∂volume) := by
  have hcut :
      (localCut H (r j) (hr j) (A j) : CoordinateSpace m→ℝ)=ᵐ[boxMeasure m H]
        scaledCutFunction (r j) (A j) :=
    coe_toLocalL1 H (scaledCutFunction (r j) (A j))
      (integrable_scaledCutFunction (hr j) (A j))
  have hglobal := localLimit_ae_global_indicator r hr A u hconv H
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [hcut,hglobal] with x hx hy
  rw [hx,hy,dist_eq_norm]

theorem localLimit_integral_global_indicator_tendsto {m : ℕ}
    (r : ℕ→ℝ) (hr : ∀j,0<r j) (A : ℕ→Finset (Lattice.Point m))
    (u : ∀H : ℕ,LocalL1 m H)
    (hconv : ∀H : ℕ,
      Tendsto (fun j : ℕ => localCut H (r j) (hr j) (A j)) atTop (𝓝 (u H)))
    (H : ℕ) :
    Tendsto
      (fun j : ℕ => ∫x in coordinateBox m H,
        ‖scaledCutFunction (r j) (A j) x-
          (globalLimitSet u).indicator (fun _ : CoordinateSpace m => (1 : ℝ)) x‖ ∂volume)
      atTop (𝓝 0) := by
  have heq :
      (fun j : ℕ => ∫x in coordinateBox m H,
        ‖scaledCutFunction (r j) (A j) x-
          (globalLimitSet u).indicator (fun _ : CoordinateSpace m => (1 : ℝ)) x‖ ∂volume)=
        (fun j : ℕ => dist (localCut H (r j) (hr j) (A j)) (u H)) :=
    funext (fun j => (localLimit_distance_eq_global_indicator_error r hr A u hconv H j).symm)
  rw [heq]
  exact tendsto_iff_dist_tendsto_zero.mp (hconv H)

/-- One phi and one global measurable E, with actual local L1 integral convergence. -/
theorem regularCut_exists_global_indicator_subsequence
    (A : ℕ→Finset (Lattice.Point 2)) (r N : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrtop : Tendsto r atTop atTop)
    (B : ℕ) (hreg : ∀j,SourceRegularThrough (A j) B (N j))
    (hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j) :
    ∃φ : ℕ→ℕ,StrictMono φ ∧
      ∃E : Set (CoordinateSpace 2),MeasurableSet E ∧
        (∀H : ℕ,IntegrableOn (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)))
          (coordinateBox 2 H) (volume : Measure (CoordinateSpace 2))) ∧
        ∀H : ℕ,Tendsto
          (fun j : ℕ => ∫x in coordinateBox 2 H,
            ‖scaledCutFunction (r (φ j) : ℝ) (A (φ j)) x-
              E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
          atTop (𝓝 0) := by
  obtain ⟨u,φ,hφ,hcoords⟩ :=
    exists_allBox_coordinate_subsequence A r N hr hrtop B hreg hcapacity
  let s : ℕ→ℝ := fun j => (r (φ j) : ℝ)
  have hs : ∀j,0<s j := fun j => natRadius_pos (hr (φ j))
  let Asub : ℕ→Finset (Lattice.Point 2) := fun j => A (φ j)
  have hconv (H : ℕ) :
      Tendsto (fun j : ℕ => localCut H (s j) (hs j) (Asub j)) atTop (𝓝 (u H)) :=
    (hcoords H).2
  refine ⟨φ,hφ,globalLimitSet u,measurableSet_globalLimitSet u,?_,?_⟩
  · intro H
    exact integrableOn_globalLimitSet_indicator s hs Asub u hconv H
  · intro H
    exact localLimit_integral_global_indicator_tendsto s hs Asub u hconv H

end
end RicciVerification.HeisenbergGlobalCutCompactness

#print axioms RicciVerification.HeisenbergGlobalCutCompactness.globalLimitSet
#print axioms RicciVerification.HeisenbergGlobalCutCompactness.measurableSet_globalLimitSet
#print axioms RicciVerification.HeisenbergGlobalCutCompactness.localCut_limits_oneSet_overlap
#print axioms RicciVerification.HeisenbergGlobalCutCompactness.globalLimitSet_indicator_ae_local
#print axioms RicciVerification.HeisenbergGlobalCutCompactness.localLimit_ae_global_indicator
#print axioms RicciVerification.HeisenbergGlobalCutCompactness.integrableOn_globalLimitSet_indicator
#print axioms RicciVerification.HeisenbergGlobalCutCompactness.localLimit_distance_eq_global_indicator_error
#print axioms RicciVerification.HeisenbergGlobalCutCompactness.localLimit_integral_global_indicator_tendsto
#print axioms RicciVerification.HeisenbergGlobalCutCompactness.regularCut_exists_global_indicator_subsequence