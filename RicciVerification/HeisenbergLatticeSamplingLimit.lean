module

public import RicciVerification.HeisenbergTileRightActionLimits
public import RicciVerification.HeisenbergVaryingMapL1
public import RicciVerification.HeisenbergGlobalCutCompactness
public import RicciVerification.HeisenbergTranslatedDefectLimits
public import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.NormNum

/-! Actual discrete lattice sampling passes to fixed real right translations.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream cut lifts, local/global compactness, tile actions,
measure preservation and varying-map L1 planning, and is excluded from
independent complete-body reviews of this implementation. The author ran
no Lean, SSH, native checks, logs or Comparator.

The sampling identity is POINTWISE: applying the actual right tile-index
action to the scaled cut function gives the original finite cut indicator
at p*a, with p the actual scaled tile index. It uses the proved index
identity at positive r, not an AE replacement or a commutation of the
nonsymmetric group operation.

The actual action's proved MP, common image boxes and uniform convergence
are instantiated in the owned varying-map L1 theorem. The varying cuts
are locally integrable because their actual globally integrable finite
tile lifts are already proved. The limit function needs only local
integrability. Convergent normalized lattice parameters give the actual
right translation by their limit; no balanced-word approximation to a
horizontal exponential is assumed or asserted.

For the regular H5 cut sequence, the owned all-box compactness theorem
first constructs ONE strictly increasing subsequence and ONE global
measurable set E. These witnesses precede EVERY admissible sampling
parameter sequence and its limit. Each such fixed choice then has local
L1 sampling convergence on every coordinate box. The statement makes no
simultaneous pointwise/AE assertion over uncountably many parameters.

A final three-sampling stability theorem proves convergence of the actual
triangle-defect integrals, supplying all six local integrability facts.
It does not assume or conclude vanishing defects, discrete bad-triple
counts, horizontal monotonicity, halfspace classification or NY.

Canonical Bochner integrability/composition and integral stability retain
Zhouhang Zhou's, Yury Kudryashov's, Johannes Holzl's, Sebastien Gouezel's,
Remy Degenne's and the original pinned Mathlib/Lean contributors' Apache2
attribution. Subsequence/filter APIs retain their original attribution.
Continuous L1 density is reused only through the separately credited
varying-map supplier, including Heather Macbeth's original proof. Actual
tile transports, compactness/gluing, triangle-defect algebra and all
owned cut/coordinate inputs retain their separately recorded provenance. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false

open Set Filter MeasureTheory
open scoped Topology

namespace RicciVerification.HeisenbergLatticeSamplingLimit
noncomputable section
open L1Perimeter
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergCoordinateBoxApproximation
open HeisenbergTileRightAction HeisenbergTileRightActionMeasure
open HeisenbergTileRightActionLimits HeisenbergVaryingMapL1
open HeisenbergGlobalCutCompactness HeisenbergLocalL1Translations
open TriangleDefectStability HeisenbergTranslatedDefectLimits

theorem scaledCutFunction_eq_cutIndicator_scaledTileIndex {m : ℕ}
    (r : ℝ) (A : Finset (Lattice.Point m)) (x : CoordinateSpace m) :
    scaledCutFunction r A x=cutIndicator A (scaledTileIndex r x) := rfl

def latticeSample {m : ℕ} (r : ℝ) (a : Lattice.Point m)
    (A : Finset (Lattice.Point m)) (x : CoordinateSpace m) : ℝ :=
  cutIndicator A (scaledTileIndex r x*a)

theorem scaledCutFunction_tileRightAction {m : ℕ} {r : ℝ} (hr : 0<r)
    (A : Finset (Lattice.Point m)) (a : Lattice.Point m) (x : CoordinateSpace m) :
    scaledCutFunction r A (tileRightAction r a x)=
      cutIndicator A (scaledTileIndex r x*a) := by
  rw [scaledCutFunction_eq_cutIndicator_scaledTileIndex,tileRightAction_index hr]

theorem latticeSample_eq_scaledCutFunction_action {m : ℕ} {r : ℝ} (hr : 0<r)
    (A : Finset (Lattice.Point m)) (a : Lattice.Point m) (x : CoordinateSpace m) :
    latticeSample r a A x=scaledCutFunction r A (tileRightAction r a x) :=
  (scaledCutFunction_tileRightAction hr A a x).symm

theorem integrable_latticeSample {m : ℕ} {r : ℝ} (hr : 0<r)
    (A : Finset (Lattice.Point m)) (a : Lattice.Point m) :
    Integrable (latticeSample r a A) (volume : Measure (CoordinateSpace m)) := by
  have h :=
    (tileRightAction_measurePreserving hr a).integrable_comp_of_integrable
      (integrable_scaledCutFunction hr A)
  have he : latticeSample r a A=scaledCutFunction r A∘tileRightAction r a := by
    funext x
    exact latticeSample_eq_scaledCutFunction_action hr A a x
  rw [he]
  exact h

theorem integrableOn_latticeSample {m H : ℕ} {r : ℝ} (hr : 0<r)
    (A : Finset (Lattice.Point m)) (a : Lattice.Point m) :
    IntegrableOn (latticeSample r a A) (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)) :=
  (integrable_latticeSample hr A a).integrableOn

theorem tendsto_scaledCutFunction_tileRightAction {m : ℕ}
    (A : ℕ→Finset (Lattice.Point m)) (r : ℕ→ℕ)
    (a : ℕ→Lattice.Point m) (b : CoordinateSpace m)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (hb : Tendsto (fun j => normalizedLatticePoint (r j : ℝ) (a j)) atTop (𝓝 b))
    (g : CoordinateSpace m→ℝ)
    (hg : ∀H : ℕ,IntegrableOn g (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox m H,
        ‖scaledCutFunction (r j : ℝ) (A j) x-g x‖ ∂volume)
      atTop (𝓝 0)) :
    ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox m H,
        ‖scaledCutFunction (r j : ℝ) (A j) (tileRightAction (r j : ℝ) (a j) x)-
          g (coordinateRightTranslation b x)‖ ∂volume)
      atTop (𝓝 0) := by
  obtain ⟨hTi,hT,hboxes,huniform⟩ :=
    tileRightAction_structural_limits r a b hr hrTop hb
  have hcontain : ∀H : ℕ,∃K : ℕ,
      (∀j,MapsTo (tileRightAction (r j : ℝ) (a j))
        (coordinateBox m H) (coordinateBox m K)) ∧
      MapsTo (coordinateRightTranslation b) (coordinateBox m H) (coordinateBox m K) := by
    intro H
    obtain ⟨K,_hK,hmapi,hmap⟩ := hboxes H
    exact ⟨K,hmapi,hmap⟩
  have hf (j H : ℕ) :
      IntegrableOn (scaledCutFunction (r j : ℝ) (A j)) (coordinateBox m H)
        (volume : Measure (CoordinateSpace m)) := by
    have hrj : 0<(r j : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hr j))
    exact (integrable_scaledCutFunction hrj (A j)).integrableOn
  exact tendsto_varying_function_comp_maps_all_boxes
    (fun j => tileRightAction (r j : ℝ) (a j)) (coordinateRightTranslation b)
    hTi hT hcontain huniform (fun j => scaledCutFunction (r j : ℝ) (A j))
    g hf hg hconv

theorem tendsto_latticeSample {m : ℕ}
    (A : ℕ→Finset (Lattice.Point m)) (r : ℕ→ℕ)
    (a : ℕ→Lattice.Point m) (b : CoordinateSpace m)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (hb : Tendsto (fun j => normalizedLatticePoint (r j : ℝ) (a j)) atTop (𝓝 b))
    (g : CoordinateSpace m→ℝ)
    (hg : ∀H : ℕ,IntegrableOn g (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox m H,
        ‖scaledCutFunction (r j : ℝ) (A j) x-g x‖ ∂volume)
      atTop (𝓝 0)) (H : ℕ) :
    Tendsto
      (fun j => ∫x in coordinateBox m H,
        ‖latticeSample (r j : ℝ) (a j) (A j) x-
          g (coordinateRightTranslation b x)‖ ∂volume)
      atTop (𝓝 0) := by
  have he :
      (fun j => ∫x in coordinateBox m H,
        ‖latticeSample (r j : ℝ) (a j) (A j) x-g (coordinateRightTranslation b x)‖ ∂volume)=
      (fun j => ∫x in coordinateBox m H,
        ‖scaledCutFunction (r j : ℝ) (A j) (tileRightAction (r j : ℝ) (a j) x)-
          g (coordinateRightTranslation b x)‖ ∂volume) := by
    funext j
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      have hrj : 0<(r j : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hr j))
      change ‖latticeSample (r j : ℝ) (a j) (A j) x-g (coordinateRightTranslation b x)‖=
        ‖scaledCutFunction (r j : ℝ) (A j) (tileRightAction (r j : ℝ) (a j) x)-
          g (coordinateRightTranslation b x)‖
      rw [latticeSample_eq_scaledCutFunction_action hrj])
  rw [he]
  exact tendsto_scaledCutFunction_tileRightAction A r a b hr hrTop hb g hg hconv H

/-- The same phi and E work before every admissible parameter sequence is chosen. -/
theorem regularCut_exists_sampling_indicator_subsequence
    (A : ℕ→Finset (Lattice.Point 2)) (r N : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (B : ℕ) (hreg : ∀j,SourceRegularThrough (A j) B (N j))
    (hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j) :
    ∃φ : ℕ→ℕ,StrictMono φ ∧
      ∃E : Set (CoordinateSpace 2),MeasurableSet E ∧
        (∀H : ℕ,IntegrableOn (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)))
          (coordinateBox 2 H) (volume : Measure (CoordinateSpace 2))) ∧
        (∀H : ℕ,Tendsto
          (fun j => ∫x in coordinateBox 2 H,
            ‖scaledCutFunction (r (φ j) : ℝ) (A (φ j)) x-
              E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
          atTop (𝓝 0)) ∧
        ∀(a : ℕ→Lattice.Point 2) (b : CoordinateSpace 2),
          Tendsto (fun j => normalizedLatticePoint (r (φ j) : ℝ) (a j)) atTop (𝓝 b)→
          ∀H : ℕ,Tendsto
            (fun j => ∫x in coordinateBox 2 H,
              ‖latticeSample (r (φ j) : ℝ) (a j) (A (φ j)) x-
                E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ))
                  (coordinateRightTranslation b x)‖ ∂volume)
            atTop (𝓝 0) := by
  obtain ⟨φ,hφ,E,hE,hEi,hconv⟩ :=
    regularCut_exists_global_indicator_subsequence A r N hr hrTop B hreg hcapacity
  have hrSub : ∀j,1≤r (φ j) := fun j => hr (φ j)
  have hrTopSub : Tendsto (fun j => r (φ j)) atTop atTop :=
    hrTop.comp hφ.tendsto_atTop
  refine ⟨φ,hφ,E,hE,hEi,hconv,?_⟩
  intro a b hb H
  exact tendsto_latticeSample (fun j => A (φ j)) (fun j => r (φ j)) a b
    hrSub hrTopSub hb (E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)))
    hEi hconv H

/-- Three actual sampling sequences: stability, with no vanishing-defect premise. -/
theorem tendsto_latticeSample_triangleDefect {m : ℕ}
    (A : ℕ→Finset (Lattice.Point m)) (r : ℕ→ℕ)
    (a : Fin 3→ℕ→Lattice.Point m) (b : Fin 3→CoordinateSpace m)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (hb : ∀t : Fin 3,Tendsto
      (fun j => normalizedLatticePoint (r j : ℝ) (a t j)) atTop (𝓝 (b t)))
    (g : CoordinateSpace m→ℝ)
    (hg : ∀H : ℕ,IntegrableOn g (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hconv : ∀H : ℕ,Tendsto
      (fun j => ∫x in coordinateBox m H,
        ‖scaledCutFunction (r j : ℝ) (A j) x-g x‖ ∂volume)
      atTop (𝓝 0)) (H : ℕ) :
    Tendsto
      (fun j => ∫x in coordinateBox m H,triangleDefect
        (latticeSample (r j : ℝ) (a 0 j) (A j) x)
        (latticeSample (r j : ℝ) (a 1 j) (A j) x)
        (latticeSample (r j : ℝ) (a 2 j) (A j) x) ∂volume)
      atTop
      (𝓝 (∫x in coordinateBox m H,triangleDefect
        (g (coordinateRightTranslation (b 0) x))
        (g (coordinateRightTranslation (b 1) x))
        (g (coordinateRightTranslation (b 2) x)) ∂volume)) := by
  have hs (t : Fin 3) (j : ℕ) :
      IntegrableOn (latticeSample (r j : ℝ) (a t j) (A j))
        (coordinateBox m H) (volume : Measure (CoordinateSpace m)) := by
    have hrj : 0<(r j : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hr j))
    exact integrableOn_latticeSample hrj (A j) (a t j)
  exact tendsto_integral_triangleDefect
    (volume.restrict (coordinateBox m H) : Measure (CoordinateSpace m)) atTop
    (fun j x => latticeSample (r j : ℝ) (a 0 j) (A j) x)
    (fun j x => latticeSample (r j : ℝ) (a 1 j) (A j) x)
    (fun j x => latticeSample (r j : ℝ) (a 2 j) (A j) x)
    (fun x => g (coordinateRightTranslation (b 0) x))
    (fun x => g (coordinateRightTranslation (b 1) x))
    (fun x => g (coordinateRightTranslation (b 2) x))
    (hs 0) (hs 1) (hs 2)
    (locally_integrable_comp_right (b 0) g hg H)
    (locally_integrable_comp_right (b 1) g hg H)
    (locally_integrable_comp_right (b 2) g hg H)
    (tendsto_latticeSample A r (a 0) (b 0) hr hrTop (hb 0) g hg hconv H)
    (tendsto_latticeSample A r (a 1) (b 1) hr hrTop (hb 1) g hg hconv H)
    (tendsto_latticeSample A r (a 2) (b 2) hr hrTop (hb 2) g hg hconv H)

end
end RicciVerification.HeisenbergLatticeSamplingLimit

#print axioms RicciVerification.HeisenbergLatticeSamplingLimit.scaledCutFunction_eq_cutIndicator_scaledTileIndex
#print axioms RicciVerification.HeisenbergLatticeSamplingLimit.latticeSample
#print axioms RicciVerification.HeisenbergLatticeSamplingLimit.scaledCutFunction_tileRightAction
#print axioms RicciVerification.HeisenbergLatticeSamplingLimit.latticeSample_eq_scaledCutFunction_action
#print axioms RicciVerification.HeisenbergLatticeSamplingLimit.integrable_latticeSample
#print axioms RicciVerification.HeisenbergLatticeSamplingLimit.integrableOn_latticeSample
#print axioms RicciVerification.HeisenbergLatticeSamplingLimit.tendsto_scaledCutFunction_tileRightAction
#print axioms RicciVerification.HeisenbergLatticeSamplingLimit.tendsto_latticeSample
#print axioms RicciVerification.HeisenbergLatticeSamplingLimit.regularCut_exists_sampling_indicator_subsequence
#print axioms RicciVerification.HeisenbergLatticeSamplingLimit.tendsto_latticeSample_triangleDefect