module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.MeasureTheory.Function.SimpleFunc

/-! Countable measurable gluing from proved local overlap agreement.
Primary GPT-6 assembly reuses canonical measurable countable unions,
restricted AE membership and ae_all_iff. Their pinned Mathlib Apache2
attribution is retained, including Johannes Holzl, Mario Carneiro,
Yury Kudryashov and the original contributors.

The overlap agreement is an explicit hypothesis of this generic measure
lemma; applications must prove it. No local limit compatibility is
assumed elsewhere by this declaration. The union of the masked local sets
has exactly the same indicator as each local set almost everywhere on
its own measurable region. Regions need not be nested, exhaustive or of
finite measure. No global compactness or halfspace assertion is made. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set MeasureTheory
namespace RicciVerification.LocalSetGluing
universe u
variable {X : Type u} [MeasurableSpace X]

 def glueSets (K E : ℕ→Set X) : Set X := ⋃n,K n∩E n

 theorem measurableSet_glueSets (K E : ℕ→Set X)
    (hK : ∀n,MeasurableSet (K n)) (hE : ∀n,MeasurableSet (E n)) :
    MeasurableSet (glueSets K E) :=
  MeasurableSet.iUnion (fun n => (hK n).inter (hE n))

 theorem ae_mem_glueSets_iff (μ : Measure X) (K E : ℕ→Set X)
    (hK : ∀n,MeasurableSet (K n))
    (hcompat : ∀n m,∀ᵐx : X ∂μ.restrict (K n),x∈K m→(x∈E n↔x∈E m))
    (n : ℕ) :
    ∀ᵐx : X ∂μ.restrict (K n),x∈glueSets K E↔x∈E n := by
  have hall : ∀ᵐx : X ∂μ.restrict (K n),∀m : ℕ,x∈K m→(x∈E n↔x∈E m) :=
    ae_all_iff.mpr (hcompat n)
  filter_upwards [ae_restrict_mem (hK n),hall] with x hx hxc
  constructor
  · intro hg
    rcases Set.mem_iUnion.mp hg with ⟨m,hm⟩
    exact (hxc m hm.1).mpr hm.2
  · intro he
    exact Set.mem_iUnion.mpr ⟨n,hx,he⟩

 theorem ae_indicator_glueSets (μ : Measure X) (K E : ℕ→Set X)
    (hK : ∀n,MeasurableSet (K n))
    (hcompat : ∀n m,∀ᵐx : X ∂μ.restrict (K n),x∈K m→(x∈E n↔x∈E m))
    (n : ℕ) :
    (glueSets K E).indicator (fun _ : X => (1 : ℝ))=ᵐ[μ.restrict (K n)]
      (E n).indicator (fun _ : X => (1 : ℝ)) := by
  classical
  refine (ae_mem_glueSets_iff μ K E hK hcompat n).mono ?_
  intro x hx
  by_cases he : x∈E n
  · rw [Set.indicator_of_mem (hx.mpr he),Set.indicator_of_mem he]
  · rw [Set.indicator_of_notMem (fun hg => he (hx.mp hg)),Set.indicator_of_notMem he]

end RicciVerification.LocalSetGluing

#print axioms RicciVerification.LocalSetGluing.glueSets
#print axioms RicciVerification.LocalSetGluing.measurableSet_glueSets
#print axioms RicciVerification.LocalSetGluing.ae_mem_glueSets_iff
#print axioms RicciVerification.LocalSetGluing.ae_indicator_glueSets
