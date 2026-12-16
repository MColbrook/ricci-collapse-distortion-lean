module

public import RicciVerification.HeisenbergCutL1Representation
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.NormNum

/-! Actual contractive restriction between nested coordinate-box L1 spaces.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream coordinate boxes, actual L1 representatives,
common-subsequence and gluing planning and is excluded from independent
complete-body reviews of this implementation. The author ran no Lean,
SSH, native checks, logs or Comparator.

Natural H<=K gives coordinateBox m H subset coordinateBox m K and hence
the exact restricted-measure inequality boxMeasure m H<=boxMeasure m K.
Restriction is constructed by taking the actual canonical L1
representative, transferring its integrability along that measure
inequality and applying Integrable.toL1 for the smaller measure.
Its representative agrees almost everywhere with the original function
for the smaller measure. The distance contraction follows from canonical
L1 distance-as-integral and integral_mono_measure; no isometry is assumed.

Restriction commutes exactly with the ACTUAL localCut objects, proved
using their actual global representatives and AE measure monotonicity.
If the same cut sequence converges in both boxes, continuity of the
constructed restriction and uniqueness of metric limits force the two
limits to agree after restriction. Their representatives therefore agree
almost everywhere on the smaller box. This compatibility is derived,
not assumed as a premise. All ranks and natural radii including zero
are included; cut scales are positive but need not diverge, and no
source-regularity hypothesis is needed for this compatibility statement.

No single global representative, global indicator gluing, BV or halfspace
classification, or Naor--Young endpoint is asserted. Measure restriction,
AE monotonicity and integrability comparison retain the original pinned
Mathlib/Lean attribution and Apache2 notices. The canonical L1 quotient,
distance formula and Bochner integral retain Zhouhang Zhou's,
Yury Kudryashov's, Sebastien Gouezel's, Remy Degenne's and the original
Mathlib contributors' attribution through the explicit imports. Owned
coordinate-box and actual cut suppliers retain their separate provenance. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace RicciVerification.HeisenbergLocalL1Restriction
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergCoordinateBoxApproximation HeisenbergCutL1Representation

theorem coordinateBox_subset (m : ℕ) {H K : ℕ} (hHK : H≤K) :
    coordinateBox m H⊆coordinateBox m K := by
  intro x hx
  have hHKR : (H : ℝ)≤(K : ℝ) := by exact_mod_cast hHK
  have hsq : (H : ℝ)^2≤(K : ℝ)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg H) hHKR 2
  obtain ⟨hxx,hxy,hxz⟩ := (mem_coordinateBox x).mp hx
  exact (mem_coordinateBox x).mpr
    ⟨fun j => (hxx j).trans hHKR,fun j => (hxy j).trans hHKR,hxz.trans hsq⟩

theorem boxMeasure_mono (m : ℕ) {H K : ℕ} (hHK : H≤K) :
    boxMeasure m H≤boxMeasure m K :=
  Measure.restrict_mono (coordinateBox_subset m hHK) le_rfl

/-- Actual representative restriction followed by the canonical smaller-measure quotient. -/
def restrictLocalL1 {m H K : ℕ} (hHK : H≤K) (u : LocalL1 m K) : LocalL1 m H :=
  ((L1.integrable_coeFn u).mono_measure (boxMeasure_mono m hHK)).toL1
    (u : CoordinateSpace m→ℝ)

theorem coe_restrictLocalL1 {m H K : ℕ} (hHK : H≤K) (u : LocalL1 m K) :
    (restrictLocalL1 hHK u : CoordinateSpace m→ℝ)=ᵐ[boxMeasure m H]
      (u : CoordinateSpace m→ℝ) :=
  ((L1.integrable_coeFn u).mono_measure (boxMeasure_mono m hHK)).coeFn_toL1

theorem dist_restrictLocalL1_le {m H K : ℕ} (hHK : H≤K) (u v : LocalL1 m K) :
    dist (restrictLocalL1 hHK u) (restrictLocalL1 hHK v)≤dist u v := by
  have hμ := boxMeasure_mono m hHK
  have hu : Integrable (u : CoordinateSpace m→ℝ) (boxMeasure m K) :=
    L1.integrable_coeFn u
  have hv : Integrable (v : CoordinateSpace m→ℝ) (boxMeasure m K) :=
    L1.integrable_coeFn v
  calc
    _=(∫x : CoordinateSpace m,‖u x-v x‖ ∂boxMeasure m H) :=
      integrable_toL1_dist_eq_integral_norm (boxMeasure m H)
        (u : CoordinateSpace m→ℝ) (v : CoordinateSpace m→ℝ)
        (hu.mono_measure hμ) (hv.mono_measure hμ)
    _≤(∫x : CoordinateSpace m,‖u x-v x‖ ∂boxMeasure m K) :=
      integral_mono_measure hμ
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (hu.sub hv).norm
    _=dist u v := by
      rw [L1.dist_eq_integral_dist]
      simp only [dist_eq_norm]

theorem lipschitz_restrictLocalL1 {m H K : ℕ} (hHK : H≤K) :
    LipschitzWith (1 : NNReal) (restrictLocalL1 (m:=m) hHK) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa only [NNReal.coe_one,one_mul] using dist_restrictLocalL1_le hHK u v

theorem continuous_restrictLocalL1 {m H K : ℕ} (hHK : H≤K) :
    Continuous (restrictLocalL1 (m:=m) hHK) :=
  (lipschitz_restrictLocalL1 hHK).continuous

theorem restrictLocalL1_toLocalL1 {m H K : ℕ} (hHK : H≤K)
    (f : CoordinateSpace m→ℝ)
    (hf : Integrable f (volume : Measure (CoordinateSpace m))) :
    restrictLocalL1 hHK (toLocalL1 K f hf)=toLocalL1 H f hf := by
  apply Lp.ext
  have hK :
      (toLocalL1 K f hf : CoordinateSpace m→ℝ)=ᵐ[boxMeasure m H] f :=
    ae_mono (boxMeasure_mono m hHK) (coe_toLocalL1 K f hf)
  exact (coe_restrictLocalL1 hHK (toLocalL1 K f hf)).trans
    (hK.trans (coe_toLocalL1 H f hf).symm)

theorem restrictLocalL1_localCut {m H K : ℕ} (hHK : H≤K)
    (r : ℝ) (hr : 0<r) (A : Finset (Lattice.Point m)) :
    restrictLocalL1 hHK (localCut K r hr A)=localCut H r hr A :=
  restrictLocalL1_toLocalL1 hHK (scaledCutFunction r A) (integrable_scaledCutFunction hr A)

/-- Compatibility of limits is forced by the common actual cut sequence. -/
theorem localCut_limits_restrict_eq {m H K : ℕ} (hHK : H≤K)
    (r : ℕ→ℝ) (hr : ∀j,0<r j) (A : ℕ→Finset (Lattice.Point m))
    (uH : LocalL1 m H) (uK : LocalL1 m K)
    (hlimH : Tendsto (fun j : ℕ => localCut H (r j) (hr j) (A j)) atTop (𝓝 uH))
    (hlimK : Tendsto (fun j : ℕ => localCut K (r j) (hr j) (A j)) atTop (𝓝 uK)) :
    restrictLocalL1 hHK uK=uH := by
  have hrestr :
      Tendsto
        (fun j : ℕ => restrictLocalL1 hHK (localCut K (r j) (hr j) (A j)))
        atTop (𝓝 (restrictLocalL1 hHK uK)) :=
    ((continuous_restrictLocalL1 hHK).tendsto uK).comp hlimK
  have hseq :
      (fun j : ℕ => restrictLocalL1 hHK (localCut K (r j) (hr j) (A j)))=
        (fun j : ℕ => localCut H (r j) (hr j) (A j)) :=
    funext (fun j => restrictLocalL1_localCut hHK (r j) (hr j) (A j))
  rw [hseq] at hrestr
  exact tendsto_nhds_unique hrestr hlimH

theorem localCut_limits_ae_eq_on_small_box {m H K : ℕ} (hHK : H≤K)
    (r : ℕ→ℝ) (hr : ∀j,0<r j) (A : ℕ→Finset (Lattice.Point m))
    (uH : LocalL1 m H) (uK : LocalL1 m K)
    (hlimH : Tendsto (fun j : ℕ => localCut H (r j) (hr j) (A j)) atTop (𝓝 uH))
    (hlimK : Tendsto (fun j : ℕ => localCut K (r j) (hr j) (A j)) atTop (𝓝 uK)) :
    (uH : CoordinateSpace m→ℝ)=ᵐ[boxMeasure m H] (uK : CoordinateSpace m→ℝ) := by
  have heq := localCut_limits_restrict_eq hHK r hr A uH uK hlimH hlimK
  simpa only [heq] using coe_restrictLocalL1 hHK uK

end
end RicciVerification.HeisenbergLocalL1Restriction

#print axioms RicciVerification.HeisenbergLocalL1Restriction.coordinateBox_subset
#print axioms RicciVerification.HeisenbergLocalL1Restriction.boxMeasure_mono
#print axioms RicciVerification.HeisenbergLocalL1Restriction.restrictLocalL1
#print axioms RicciVerification.HeisenbergLocalL1Restriction.coe_restrictLocalL1
#print axioms RicciVerification.HeisenbergLocalL1Restriction.dist_restrictLocalL1_le
#print axioms RicciVerification.HeisenbergLocalL1Restriction.lipschitz_restrictLocalL1
#print axioms RicciVerification.HeisenbergLocalL1Restriction.continuous_restrictLocalL1
#print axioms RicciVerification.HeisenbergLocalL1Restriction.restrictLocalL1_toLocalL1
#print axioms RicciVerification.HeisenbergLocalL1Restriction.restrictLocalL1_localCut
#print axioms RicciVerification.HeisenbergLocalL1Restriction.localCut_limits_restrict_eq
#print axioms RicciVerification.HeisenbergLocalL1Restriction.localCut_limits_ae_eq_on_small_box