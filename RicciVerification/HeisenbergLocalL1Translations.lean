module

public import RicciVerification.HeisenbergCoordinateBoxContainment
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.Order.Basic

/-! Local L1 convergence under each fixed actual coordinate translation.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream coordinate measure, compact box bounds and
local convergence planning and is excluded from independent complete-body
reviews of this implementation. The author ran no Lean, SSH, native checks,
logs or Comparator.

The generic comparison uses only a measure-preserving map T and a proved
MapsTo T S R. A target function integrable ON R is multiplied by the
measurable indicator of R before global composition. Canonical
integrable_comp_of_integrable and integral_map then apply to that
constructed integrable function. The map pushforward is replaced by the
actual measure-preserving identity. No measurable embedding, inverse or
global integrability of the original function is assumed.

For the actual left/right translations, compact coordinate-box image
bounds supply a fixed target K from m,a,H, before the index or cut is
chosen. The error integral on H after composition is bounded by the
original error integral on K. Nonnegativity and the assumed original
local L1 convergence yield translated local L1 convergence. Separate
lemmas prove the translated functions remain integrable on every box.

All natural ranks and H=0 are included. Targets may be any normed additive
commutative group; no completeness of that target is needed, because
only real norm-error integrals are used. Filter convergence is allowed
along any filter. The translation parameter a is fixed throughout each
limit; there is no uniform-all-translations or common-AE-parameter claim.
No CC isometry, phase/halfspace classification or NY endpoint is asserted.

Canonical integrable composition, integral_map, indicators, restriction
and Bochner comparison retain Zhouhang Zhou's, Yury Kudryashov's,
Sebastien Gouezel's, Remy Degenne's and the original pinned Mathlib
contributors' Apache2 attribution. Actual translation measure preservation
retains the owned finite-product skew proof and its Floris van Doorn/
Yury Kudryashov attribution. Compact box bounds and all owned coordinate
suppliers retain their separately recorded original source provenance. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace RicciVerification.HeisenbergLocalL1Translations
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergCoordinateBoxContainment

/-- Integrability supplies the measurability needed by integral_map, without an embedding. -/
theorem integral_comp_of_integrable_measurePreserving
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X→Y}
    (hT : MeasurePreserving T μ ν) (f : Y→ℝ) (hf : Integrable f ν) :
    (∫x : X,f (T x) ∂μ)=(∫y : Y,f y ∂ν) := by
  have hfmap : AEStronglyMeasurable f (Measure.map T μ) := by
    rw [hT.map_eq]
    exact hf.aestronglyMeasurable
  calc
    _=(∫y : Y,f y ∂Measure.map T μ) :=
      (integral_map hT.measurable.aemeasurable hfmap).symm
    _=_ := by rw [hT.map_eq]

theorem integrableOn_comp_of_mapsTo
    {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y} {T : X→Y}
    (hT : MeasurePreserving T μ ν) (S : Set X) (R : Set Y)
    (hS : MeasurableSet S) (hR : MeasurableSet R) (hmap : MapsTo T S R)
    (f : Y→E) (hf : IntegrableOn f R ν) :
    IntegrableOn (fun x : X => f (T x)) S μ := by
  let F : Y→E := R.indicator f
  have hF : Integrable F ν := hf.integrable_indicator hR
  have hFc : Integrable (F∘T) μ := hT.integrable_comp_of_integrable hF
  have hlocal : IntegrableOn (F∘T) S μ := hFc.integrableOn
  apply hlocal.congr_fun ?_ hS
  intro x hx
  change R.indicator f (T x)=f (T x)
  rw [Set.indicator_of_mem (hmap hx)]

/-- Exact conservative local error comparison through a proved target region. -/
theorem setIntegral_norm_comp_sub_le
    {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y} {T : X→Y}
    (hT : MeasurePreserving T μ ν) (S : Set X) (R : Set Y)
    (hS : MeasurableSet S) (hR : MeasurableSet R) (hmap : MapsTo T S R)
    (f g : Y→E) (hf : IntegrableOn f R ν) (hg : IntegrableOn g R ν) :
    (∫x in S,‖f (T x)-g (T x)‖ ∂μ)≤(∫y in R,‖f y-g y‖ ∂ν) := by
  let h : Y→ℝ := fun y => ‖f y-g y‖
  let F : Y→ℝ := R.indicator h
  have hfi : Integrable f (ν.restrict R) := hf
  have hgi : Integrable g (ν.restrict R) := hg
  have hh : IntegrableOn h R ν := (hfi.sub hgi).norm
  have hF : Integrable F ν := hh.integrable_indicator hR
  have hFc : Integrable (F∘T) μ := hT.integrable_comp_of_integrable hF
  have heq :
      (fun x : X => h (T x))=ᵐ[μ.restrict S](fun x : X => F (T x)) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    dsimp only [F]
    rw [Set.indicator_of_mem (hmap hx)]
  have hFnonneg (y : Y) : 0≤F y := by
    classical
    by_cases hy : y∈R
    · simpa only [F,Set.indicator_of_mem hy,h] using norm_nonneg (f y-g y)
    · simp only [F,Set.indicator_of_notMem hy,le_refl]
  calc
    _=(∫x in S,F (T x) ∂μ) := integral_congr_ae heq
    _≤(∫x : X,F (T x) ∂μ) :=
      setIntegral_le_integral hFc
        (Filter.Eventually.of_forall (fun x => hFnonneg (T x)))
    _=(∫y : Y,F y ∂ν) :=
      integral_comp_of_integrable_measurePreserving hT F hF
    _=_ := integral_indicator hR

theorem integrableOn_coordinateLeftTranslation
    {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (a : CoordinateSpace m) (H K : ℕ)
    (himage : coordinateLeftTranslation a '' coordinateBox m H⊆coordinateBox m K)
    (f : CoordinateSpace m→E)
    (hf : IntegrableOn f (coordinateBox m K) (volume : Measure (CoordinateSpace m))) :
    IntegrableOn (fun x => f (coordinateLeftTranslation a x))
      (coordinateBox m H) (volume : Measure (CoordinateSpace m)) := by
  apply integrableOn_comp_of_mapsTo (coordinateLeftTranslation_measurePreserving a)
    (coordinateBox m H) (coordinateBox m K)
    (measurableSet_coordinateBox m H) (measurableSet_coordinateBox m K) ?_ f hf
  intro x hx
  exact himage ⟨x,hx,rfl⟩

theorem integrableOn_coordinateRightTranslation
    {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (a : CoordinateSpace m) (H K : ℕ)
    (himage : coordinateRightTranslation a '' coordinateBox m H⊆coordinateBox m K)
    (f : CoordinateSpace m→E)
    (hf : IntegrableOn f (coordinateBox m K) (volume : Measure (CoordinateSpace m))) :
    IntegrableOn (fun x => f (coordinateRightTranslation a x))
      (coordinateBox m H) (volume : Measure (CoordinateSpace m)) := by
  apply integrableOn_comp_of_mapsTo (coordinateRightTranslation_measurePreserving a)
    (coordinateBox m H) (coordinateBox m K)
    (measurableSet_coordinateBox m H) (measurableSet_coordinateBox m K) ?_ f hf
  intro x hx
  exact himage ⟨x,hx,rfl⟩

theorem coordinateLeftTranslation_integral_norm_sub_le
    {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (a : CoordinateSpace m) (H K : ℕ)
    (himage : coordinateLeftTranslation a '' coordinateBox m H⊆coordinateBox m K)
    (f g : CoordinateSpace m→E)
    (hf : IntegrableOn f (coordinateBox m K) (volume : Measure (CoordinateSpace m)))
    (hg : IntegrableOn g (coordinateBox m K) (volume : Measure (CoordinateSpace m))) :
    (∫x in coordinateBox m H,
      ‖f (coordinateLeftTranslation a x)-g (coordinateLeftTranslation a x)‖ ∂volume)≤
        (∫y in coordinateBox m K,‖f y-g y‖ ∂volume) := by
  apply setIntegral_norm_comp_sub_le (coordinateLeftTranslation_measurePreserving a)
    (coordinateBox m H) (coordinateBox m K)
    (measurableSet_coordinateBox m H) (measurableSet_coordinateBox m K) ?_ f g hf hg
  intro x hx
  exact himage ⟨x,hx,rfl⟩

theorem coordinateRightTranslation_integral_norm_sub_le
    {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (a : CoordinateSpace m) (H K : ℕ)
    (himage : coordinateRightTranslation a '' coordinateBox m H⊆coordinateBox m K)
    (f g : CoordinateSpace m→E)
    (hf : IntegrableOn f (coordinateBox m K) (volume : Measure (CoordinateSpace m)))
    (hg : IntegrableOn g (coordinateBox m K) (volume : Measure (CoordinateSpace m))) :
    (∫x in coordinateBox m H,
      ‖f (coordinateRightTranslation a x)-g (coordinateRightTranslation a x)‖ ∂volume)≤
        (∫y in coordinateBox m K,‖f y-g y‖ ∂volume) := by
  apply setIntegral_norm_comp_sub_le (coordinateRightTranslation_measurePreserving a)
    (coordinateBox m H) (coordinateBox m K)
    (measurableSet_coordinateBox m H) (measurableSet_coordinateBox m K) ?_ f g hf hg
  intro x hx
  exact himage ⟨x,hx,rfl⟩

theorem locally_integrable_comp_left
    {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (a : CoordinateSpace m) (f : CoordinateSpace m→E)
    (hf : ∀H : ℕ,IntegrableOn f (coordinateBox m H)
      (volume : Measure (CoordinateSpace m))) :
    ∀H : ℕ,IntegrableOn (fun x => f (coordinateLeftTranslation a x))
      (coordinateBox m H) (volume : Measure (CoordinateSpace m)) := by
  intro H
  obtain ⟨K,_hK,himage⟩ := coordinateLeftTranslation_box_subset a H
  exact integrableOn_coordinateLeftTranslation a H K himage f (hf K)

theorem locally_integrable_comp_right
    {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (a : CoordinateSpace m) (f : CoordinateSpace m→E)
    (hf : ∀H : ℕ,IntegrableOn f (coordinateBox m H)
      (volume : Measure (CoordinateSpace m))) :
    ∀H : ℕ,IntegrableOn (fun x => f (coordinateRightTranslation a x))
      (coordinateBox m H) (volume : Measure (CoordinateSpace m)) := by
  intro H
  obtain ⟨K,_hK,himage⟩ := coordinateRightTranslation_box_subset a H
  exact integrableOn_coordinateRightTranslation a H K himage f (hf K)

/-- The parameter a is fixed; K depends on a,H, before the filter index. -/
theorem tendsto_localL1_comp_left
    {m : ℕ} {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι}
    (f : ι→CoordinateSpace m→E) (g : CoordinateSpace m→E)
    (hf : ∀i : ι,∀H : ℕ,IntegrableOn (f i) (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hg : ∀H : ℕ,IntegrableOn g (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hconv : ∀H : ℕ,Tendsto
      (fun i : ι => ∫x in coordinateBox m H,‖f i x-g x‖ ∂volume) l (𝓝 0))
    (a : CoordinateSpace m) :
    ∀H : ℕ,Tendsto
      (fun i : ι => ∫x in coordinateBox m H,
        ‖f i (coordinateLeftTranslation a x)-g (coordinateLeftTranslation a x)‖ ∂volume)
      l (𝓝 0) := by
  intro H
  obtain ⟨K,_hK,himage⟩ := coordinateLeftTranslation_box_subset a H
  exact squeeze_zero'
    (Filter.Eventually.of_forall (fun i => integral_nonneg (fun _ => norm_nonneg _)))
    (Filter.Eventually.of_forall (fun i =>
      coordinateLeftTranslation_integral_norm_sub_le a H K himage (f i) g (hf i K) (hg K)))
    (hconv K)

/-- Actual right translation is coordinateMul x a; no left/right commutation is used. -/
theorem tendsto_localL1_comp_right
    {m : ℕ} {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι}
    (f : ι→CoordinateSpace m→E) (g : CoordinateSpace m→E)
    (hf : ∀i : ι,∀H : ℕ,IntegrableOn (f i) (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hg : ∀H : ℕ,IntegrableOn g (coordinateBox m H)
      (volume : Measure (CoordinateSpace m)))
    (hconv : ∀H : ℕ,Tendsto
      (fun i : ι => ∫x in coordinateBox m H,‖f i x-g x‖ ∂volume) l (𝓝 0))
    (a : CoordinateSpace m) :
    ∀H : ℕ,Tendsto
      (fun i : ι => ∫x in coordinateBox m H,
        ‖f i (coordinateRightTranslation a x)-g (coordinateRightTranslation a x)‖ ∂volume)
      l (𝓝 0) := by
  intro H
  obtain ⟨K,_hK,himage⟩ := coordinateRightTranslation_box_subset a H
  exact squeeze_zero'
    (Filter.Eventually.of_forall (fun i => integral_nonneg (fun _ => norm_nonneg _)))
    (Filter.Eventually.of_forall (fun i =>
      coordinateRightTranslation_integral_norm_sub_le a H K himage (f i) g (hf i K) (hg K)))
    (hconv K)

end
end RicciVerification.HeisenbergLocalL1Translations

#print axioms RicciVerification.HeisenbergLocalL1Translations.integral_comp_of_integrable_measurePreserving
#print axioms RicciVerification.HeisenbergLocalL1Translations.integrableOn_comp_of_mapsTo
#print axioms RicciVerification.HeisenbergLocalL1Translations.setIntegral_norm_comp_sub_le
#print axioms RicciVerification.HeisenbergLocalL1Translations.integrableOn_coordinateLeftTranslation
#print axioms RicciVerification.HeisenbergLocalL1Translations.integrableOn_coordinateRightTranslation
#print axioms RicciVerification.HeisenbergLocalL1Translations.coordinateLeftTranslation_integral_norm_sub_le
#print axioms RicciVerification.HeisenbergLocalL1Translations.coordinateRightTranslation_integral_norm_sub_le
#print axioms RicciVerification.HeisenbergLocalL1Translations.locally_integrable_comp_left
#print axioms RicciVerification.HeisenbergLocalL1Translations.locally_integrable_comp_right
#print axioms RicciVerification.HeisenbergLocalL1Translations.tendsto_localL1_comp_left
#print axioms RicciVerification.HeisenbergLocalL1Translations.tendsto_localL1_comp_right