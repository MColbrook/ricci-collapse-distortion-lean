module

public import RicciVerification.EssentialPhase
public import RicciVerification.OpenConvexPhaseSeparation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Actual one-dimensional AE no-alternation implies an AE open-ray representative.

This is an authorized, exclusive, unexecuted draft authored by the Codex AI
agent source_inventory, who participated in earlier planning/source reviews and
also authored OpenConvexPhaseSeparation. The author is excluded from independent
complete-body reviews of this authored draft. The author ran no Lean, SSH,
native checks, native logs or Comparator.

The hypothesis is on the ACTUAL product Lebesgue measure of Real x (Real x Real).
For almost every sorted triple a<b<c it excludes both binary patterns 010 and
101 for actual membership in E. The final theorem assumes E measurable, and
constructs an AE representative that is empty, full, an open lower ray, or an
open upper ray. No phase coverage, convexity, boundary-nullity, separating
functional, threshold or halfline representative is assumed.

The key contradiction uses actual restricted-measure supports. Alternating
support points give three small ordered intervals whose appropriate phase
pieces all have positive measure. Their product has positive product measure
and consists entirely of bad triples, contradicting the AE premise. This also
proves both supports convex. The same argument makes the essential boundary
subsingleton, hence Lebesgue-null; actual essential phases therefore cover AE
and are convex. The genuine geometric separator then gives their exact open
halfspaces. A nonzero continuous real linear functional is multiplication by
its value at one, so its sign determines the required open ray and threshold.

The support/null-error interfaces retain the owned EssentialPhase provenance
and Jon Bannon/Jireh Loreaux support theory, with the pinned original Apache 2.0
attribution. Product measures retain Floris van Doorn's attribution; real
Lebesgue measure retains Johannes Holzl's, Sebastien Gouezel's and Yury
Kudryashov's attribution. Singleton-null and restriction APIs retain Johannes
Holzl's and Mario Carneiro's attribution. Convex/order-connected APIs retain
Alexander Bentkamp's, Yury Kudryashov's and Yael Dillies's attribution. The owned
OpenConvexPhaseSeparation supplier retains its separately stated AI authorship
and canonical Hahn--Banach/convex-topology credits. All other canonical ordered
algebra, AE and continuous-linear-map contributors retain their original
attribution through the explicit imports.

No global L1 integrability, finite total measure, horizontal-line family,
pointed-line measurability/Fubini theorem, Heisenberg phase propagation,
multidimensional classification, corona or Naor--Young endpoint is asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace RicciVerification.RealAENoAlternation
noncomputable section
open EssentialPhase OpenConvexPhaseSeparation

/-- Actual product-Lebesgue AE exclusion of 010 and 101 at sorted triples. -/
def AENoAlternation (E : Set ℝ) : Prop :=
  ∀ᵐ t : ℝ × (ℝ × ℝ) ∂(volume : Measure (ℝ × (ℝ × ℝ))),
    t.1 < t.2.1 → t.2.1 < t.2.2 →
      ¬((t.1 ∈ E ↔ t.2.2 ∈ E) ∧ ¬(t.1 ∈ E ↔ t.2.1 ∈ E))

theorem aeNoAlternation_compl {E : Set ℝ} (h : AENoAlternation E) :
    AENoAlternation Eᶜ := by
  classical
  unfold AENoAlternation at h ⊢
  filter_upwards [h] with t ht
  simpa only [mem_compl_iff,not_iff_not] using ht

/-- Every small interval around an actual phase-support point has positive
measure in that phase; no measurability of E is used in this local lemma. -/
theorem phaseSupport_interval_pos (E : Set ℝ) (x : ℝ)
    (hx : x ∈ phaseSupport (volume : Measure ℝ) E) {δ : ℝ} (hδ : 0 < δ) :
    0 < (volume : Measure ℝ) (Ioo (x-δ) (x+δ) ∩ E) := by
  change x ∈ ((volume : Measure ℝ).restrict E).support at hx
  have hn : Ioo (x-δ) (x+δ) ∈ 𝓝 x :=
    isOpen_Ioo.mem_nhds ⟨by linarith only [hδ],by linarith only [hδ]⟩
  have hp := (Measure.mem_support_iff_forall x).mp hx (Ioo (x-δ) (x+δ)) hn
  rwa [Measure.restrict_apply measurableSet_Ioo] at hp

/-- Three alternating support points create a positive-measure product of
actual bad triples. The conclusion is a contradiction, not a supplied certificate. -/
theorem no_alternating_support_triple {E : Set ℝ} (h : AENoAlternation E)
    {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (ha : a ∈ phaseSupport (volume : Measure ℝ) E)
    (hb : b ∈ phaseSupport (volume : Measure ℝ) Eᶜ)
    (hc : c ∈ phaseSupport (volume : Measure ℝ) E) : False := by
  classical
  let δ : ℝ := min (b-a) (c-b)/4
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact div_pos (lt_min (sub_pos.mpr hab) (sub_pos.mpr hbc)) (by norm_num)
  have hδab : 4*δ ≤ b-a := by
    dsimp only [δ]
    linarith only [min_le_left (b-a) (c-b)]
  have hδbc : 4*δ ≤ c-b := by
    dsimp only [δ]
    linarith only [min_le_right (b-a) (c-b)]
  let A : Set ℝ := Ioo (a-δ) (a+δ) ∩ E
  let B : Set ℝ := Ioo (b-δ) (b+δ) ∩ Eᶜ
  let C : Set ℝ := Ioo (c-δ) (c+δ) ∩ E
  let P : Set (ℝ × (ℝ × ℝ)) := A ×ˢ (B ×ˢ C)
  have hA : 0 < (volume : Measure ℝ) A := phaseSupport_interval_pos E a ha hδ
  have hB : 0 < (volume : Measure ℝ) B := phaseSupport_interval_pos Eᶜ b hb hδ
  have hC : 0 < (volume : Measure ℝ) C := phaseSupport_interval_pos E c hc hδ
  have hpos : 0 < (volume : Measure (ℝ × (ℝ × ℝ))) P := by
    change 0 < ((volume : Measure ℝ).prod
      ((volume : Measure ℝ).prod (volume : Measure ℝ))) (A ×ˢ (B ×ˢ C))
    rw [Measure.prod_prod,Measure.prod_prod]
    exact CanonicallyOrderedAdd.mul_pos.mpr
      ⟨hA,CanonicallyOrderedAdd.mul_pos.mpr ⟨hB,hC⟩⟩
  have hnull : (volume : Measure (ℝ × (ℝ × ℝ))) P = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    unfold AENoAlternation at h
    exact h.mono (fun t ht hP => by
      rcases t with ⟨x,y,z⟩
      rcases hP with ⟨⟨hx,hxE⟩,⟨hy,hyEc⟩,⟨hz,hzE⟩⟩
      have hxy : x < y := by linarith only [hx.2,hy.1,hδab,hδ]
      have hyz : y < z := by linarith only [hy.2,hz.1,hδbc,hδ]
      apply ht hxy hyz
      exact ⟨⟨fun _ => hzE,fun _ => hxE⟩,fun hxyE => hyEc (hxyE.mp hxE)⟩)
  exact (ne_of_gt hpos) hnull

/-- Actual complementary phase supports cover the real line. -/
theorem mem_phaseSupport_or_compl (E : Set ℝ) (hE : MeasurableSet E) (x : ℝ) :
    x ∈ phaseSupport (volume : Measure ℝ) E ∨
      x ∈ phaseSupport (volume : Measure ℝ) Eᶜ := by
  change x ∈ phaseSupport (volume : Measure ℝ) E ∪
    phaseSupport (volume : Measure ℝ) Eᶜ
  rw [phaseSupport_union_compl (volume : Measure ℝ) E hE.nullMeasurableSet,
    Measure.support_eq_univ]
  exact mem_univ x

theorem phaseSupport_convex (E : Set ℝ) (hE : MeasurableSet E)
    (h : AENoAlternation E) : Convex ℝ (phaseSupport (volume : Measure ℝ) E) := by
  apply convex_iff_ordConnected.mpr
  apply Set.ordConnected_of_Ioo
  intro a ha c hc _hac b hb
  rcases mem_phaseSupport_or_compl E hE b with hbE | hbEc
  · exact hbE
  · exact False.elim (no_alternating_support_triple h hb.1 hb.2 ha hbEc hc)

theorem both_phaseSupports_convex (E : Set ℝ) (hE : MeasurableSet E)
    (h : AENoAlternation E) :
    Convex ℝ (phaseSupport (volume : Measure ℝ) E) ∧
      Convex ℝ (phaseSupport (volume : Measure ℝ) Eᶜ) :=
  ⟨phaseSupport_convex E hE h,
    phaseSupport_convex Eᶜ hE.compl (aeNoAlternation_compl h)⟩

/-- The actual essential boundary has at most one point. -/
theorem phaseBoundary_subsingleton (E : Set ℝ) (hE : MeasurableSet E)
    (h : AENoAlternation E) : (phaseBoundary (volume : Measure ℝ) E).Subsingleton := by
  have hnotlt : ∀{a c : ℝ},a ∈ phaseBoundary (volume : Measure ℝ) E →
      c ∈ phaseBoundary (volume : Measure ℝ) E → a < c → False := by
    intro a c ha hc hac
    have ha' : a ∈ phaseSupport (volume : Measure ℝ) E ∧
        a ∈ phaseSupport (volume : Measure ℝ) Eᶜ := ha
    have hc' : c ∈ phaseSupport (volume : Measure ℝ) E ∧
        c ∈ phaseSupport (volume : Measure ℝ) Eᶜ := hc
    let b : ℝ := (a+c)/2
    have hab : a < b := by dsimp only [b]; linarith only [hac]
    have hbc : b < c := by dsimp only [b]; linarith only [hac]
    rcases mem_phaseSupport_or_compl E hE b with hbE | hbEc
    · exact no_alternating_support_triple (E:=Eᶜ) (aeNoAlternation_compl h) hab hbc
        ha'.2 (by simpa only [compl_compl] using hbE) hc'.2
    · exact no_alternating_support_triple h hab hbc ha'.1 hbEc hc'.1
  intro a ha c hc
  rcases lt_trichotomy a c with hac | hac | hca
  · exact False.elim (hnotlt ha hc hac)
  · exact hac
  · exact False.elim (hnotlt hc ha hca)

theorem phaseBoundary_null (E : Set ℝ) (hE : MeasurableSet E)
    (h : AENoAlternation E) : (volume : Measure ℝ) (phaseBoundary volume E) = 0 :=
  (phaseBoundary_subsingleton E hE h).measure_zero (volume : Measure ℝ)

/-- AE phase coverage is derived from no-alternation and Lebesgue atomlessness. -/
theorem ae_phase_cover (E : Set ℝ) (hE : MeasurableSet E) (h : AENoAlternation E) :
    ∀ᵐ x : ℝ ∂volume,x ∈ phaseInterior (volume : Measure ℝ) E ∪
      phaseInterior (volume : Measure ℝ) Eᶜ := by
  rw [←compl_phaseBoundary (volume : Measure ℝ) E]
  exact measure_eq_zero_iff_ae_notMem.mp (phaseBoundary_null E hE h)

theorem phaseInterior_convex (E : Set ℝ) (hE : MeasurableSet E)
    (h : AENoAlternation E) : Convex ℝ (phaseInterior (volume : Measure ℝ) E) := by
  apply convex_iff_ordConnected.mpr
  apply Set.ordConnected_of_Ioo
  intro a ha c hc _hac b hb
  have haE : a ∈ phaseSupport (volume : Measure ℝ) E :=
    (mem_phaseSupport_or_compl E hE a).resolve_right ha
  have hcE : c ∈ phaseSupport (volume : Measure ℝ) E :=
    (mem_phaseSupport_or_compl E hE c).resolve_right hc
  change b ∉ phaseSupport (volume : Measure ℝ) Eᶜ
  intro hbEc
  exact no_alternating_support_triple h hb.1 hb.2 haE hbEc hcE

theorem both_phaseInteriors_convex (E : Set ℝ) (hE : MeasurableSet E)
    (h : AENoAlternation E) :
    Convex ℝ (phaseInterior (volume : Measure ℝ) E) ∧
      Convex ℝ (phaseInterior (volume : Measure ℝ) Eᶜ) :=
  ⟨phaseInterior_convex E hE h,
    phaseInterior_convex Eᶜ hE.compl (aeNoAlternation_compl h)⟩

/-- AE agreement with the actual open positive phase is proved, not assumed. -/
theorem ae_eq_phaseInterior (E : Set ℝ) (hE : MeasurableSet E) (h : AENoAlternation E) :
    E =ᵐ[volume] phaseInterior (volume : Measure ℝ) E := by
  classical
  have hOne : ∀ᵐ x : ℝ ∂volume,x ∉ phaseInterior (volume : Measure ℝ) E \ E :=
    measure_eq_zero_iff_ae_notMem.mp (phaseInterior_sdiff_null (volume : Measure ℝ) E)
  have hZero : ∀ᵐ x : ℝ ∂volume,x ∉ phaseInterior (volume : Measure ℝ) Eᶜ ∩ E :=
    measure_eq_zero_iff_ae_notMem.mp (phaseOppositeInterior_inter_null (volume : Measure ℝ) E)
  filter_upwards [ae_phase_cover E hE h,hOne,hZero] with x hxCover hxOne hxZero
  change x ∈ E ↔ x ∈ phaseInterior (volume : Measure ℝ) E
  constructor
  · intro hxE
    rcases hxCover with hxU | hxV
    · exact hxU
    · exact False.elim (hxZero ⟨hxV,hxE⟩)
  · intro hxU
    by_contra hxE
    exact hxOne ⟨hxU,hxE⟩

theorem real_dual_apply (f : ℝ →L[ℝ] ℝ) (x : ℝ) : f x = x*f 1 := by
  calc
    f x = f (x • (1 : ℝ)) := by rw [smul_eq_mul,mul_one]
    _ = x • f (1 : ℝ) := f.map_smul x 1
    _ = x*f 1 := rfl

theorem real_dual_lower_halfspace_is_ray (f : ℝ →L[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) :
    ∃t : ℝ,{x : ℝ | f x < c} = Iio t ∨ {x : ℝ | f x < c} = Ioi t := by
  have h1 : f 1 ≠ 0 := by
    intro h1
    apply hf
    apply ContinuousLinearMap.ext
    intro x
    change f x = 0
    rw [real_dual_apply f x,h1,mul_zero]
  refine ⟨c/f 1,?_⟩
  rcases lt_or_gt_of_ne h1 with hneg | hpos
  · right
    ext x
    change f x < c ↔ c/f 1 < x
    rw [real_dual_apply f x,div_lt_iff_of_neg hneg]
  · left
    ext x
    change f x < c ↔ x < c/f 1
    rw [real_dual_apply f x,lt_div_iff₀ hpos]

/-- Full one-dimensional AE classification, with no phase/convexity/ray premise. -/
theorem ae_empty_univ_or_open_ray (E : Set ℝ) (hE : MeasurableSet E)
    (h : AENoAlternation E) :
    E =ᵐ[volume] (∅ : Set ℝ) ∨ E =ᵐ[volume] (univ : Set ℝ) ∨
      ∃t : ℝ,E =ᵐ[volume] Iio t ∨ E =ᵐ[volume] Ioi t := by
  classical
  have hEq := ae_eq_phaseInterior E hE h
  have hCover := ae_phase_cover E hE h
  by_cases hU : (phaseInterior (volume : Measure ℝ) E).Nonempty
  · by_cases hV : (phaseInterior (volume : Measure ℝ) Eᶜ).Nonempty
    · obtain ⟨hUc,hVc⟩ := both_phaseInteriors_convex E hE h
      have hdisj := phaseInteriors_disjoint (volume : Measure ℝ) E hE.nullMeasurableSet
        (Measure.support_eq_univ (μ:=(volume : Measure ℝ)))
      have hdense : Dense (phaseInterior (volume : Measure ℝ) E ∪
          phaseInterior (volume : Measure ℝ) Eᶜ) :=
        Measure.dense_of_ae (μ:=(volume : Measure ℝ)) hCover
      obtain ⟨f,c,hf,hUeq,_hVeq⟩ := exists_nonzero_dual_exact_halfspaces
        (phaseInterior (volume : Measure ℝ) E) (phaseInterior (volume : Measure ℝ) Eᶜ)
        (phaseInterior_isOpen (volume : Measure ℝ) E)
        (phaseInterior_isOpen (volume : Measure ℝ) Eᶜ) hUc hVc hU hV hdisj hdense
      obtain ⟨t,ht⟩ := real_dual_lower_halfspace_is_ray f hf c
      have hEqHalf : E =ᵐ[volume] {x : ℝ | f x < c} := by rwa [hUeq] at hEq
      right
      right
      refine ⟨t,?_⟩
      rcases ht with ht | ht
      · left
        simpa only [ht] using hEqHalf
      · right
        simpa only [ht] using hEqHalf
    · right
      left
      filter_upwards [hCover,hEq] with x hxCover hxEq
      change x ∈ E ↔ x ∈ (univ : Set ℝ)
      constructor
      · intro _hxE
        exact mem_univ x
      · intro _hxUniv
        apply hxEq.mpr
        rcases hxCover with hxU | hxV
        · exact hxU
        · exact False.elim (hV ⟨x,hxV⟩)
  · left
    have hEmpty : phaseInterior (volume : Measure ℝ) E = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hU
    simpa only [hEmpty] using hEq

end
end RicciVerification.RealAENoAlternation

#print axioms RicciVerification.RealAENoAlternation.AENoAlternation
#print axioms RicciVerification.RealAENoAlternation.aeNoAlternation_compl
#print axioms RicciVerification.RealAENoAlternation.phaseSupport_interval_pos
#print axioms RicciVerification.RealAENoAlternation.no_alternating_support_triple
#print axioms RicciVerification.RealAENoAlternation.mem_phaseSupport_or_compl
#print axioms RicciVerification.RealAENoAlternation.phaseSupport_convex
#print axioms RicciVerification.RealAENoAlternation.both_phaseSupports_convex
#print axioms RicciVerification.RealAENoAlternation.phaseBoundary_subsingleton
#print axioms RicciVerification.RealAENoAlternation.phaseBoundary_null
#print axioms RicciVerification.RealAENoAlternation.ae_phase_cover
#print axioms RicciVerification.RealAENoAlternation.phaseInterior_convex
#print axioms RicciVerification.RealAENoAlternation.both_phaseInteriors_convex
#print axioms RicciVerification.RealAENoAlternation.ae_eq_phaseInterior
#print axioms RicciVerification.RealAENoAlternation.real_dual_apply
#print axioms RicciVerification.RealAENoAlternation.real_dual_lower_halfspace_is_ray
#print axioms RicciVerification.RealAENoAlternation.ae_empty_univ_or_open_ray
