module

public import RicciVerification.GrushinRoundCapHomeomorph
public import RicciVerification.GrushinParentFaces

/-! Literal finite-shell geometry near the ENTRY face for both actual
prototypes. A closed-set exclusion proves the transverse gap even on the
parent bottom face; ambient interior of the first child is not assumed. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundPrototypeThickCore (k : Bool) : Set UnitSpace := if k then lThickCore else iThickCore

 theorem roundPrototypeThickCore_first_box_mem (k : Bool) (p : UnitSpace)
    (hc : crossGauge (crossCoordinates p)≤(3/7 : ℝ)) (hz : p 2∈Icc (0 : ℝ) 1) :
    p∈roundPrototypeThickCore k := by
  change max |p 0| |p 1|≤(3/7 : ℝ) at hc
  have h0 := abs_le.mp ((le_max_left |p 0| |p 1|).trans hc)
  have h1 := abs_le.mp ((le_max_right |p 0| |p 1|).trans hc)
  have hb : p∈scaledIntegerBox 14 firstChildBox := by
    intro j
    fin_cases j
    · convert h0 using 1 <;> norm_num [scaledIntegerBox,firstChildBox] <;> rfl
    · convert h1 using 1 <;> norm_num [scaledIntegerBox,firstChildBox] <;> rfl
    · simpa [scaledIntegerBox,firstChildBox] using hz
  cases k
  · change p∈iThickCore
    apply mem_iUnion_of_mem (0 : Fin 49)
    rwa [iChildBlock_first_box]
  · change p∈lThickCore
    apply mem_iUnion_of_mem (0 : Fin 49)
    rwa [lChildBlock_first_box]

 theorem roundPrototypeParent_entry_nonneg (k : Bool) (p : UnitSpace) (hp : p∈roundPrototypeParent k) :
    0≤p 2 := by
  have h : p∈curveParent (roundPrototypeCurveKind k) := by rwa [roundPrototypeCurveKind_parent]
  exact curveEntry_nonneg _ h

 theorem roundPrototypeParent_low_cross_bound (k : Bool) (p : UnitSpace)
    (hp : p∈roundPrototypeParent k) (hz : p 2<(1/2 : ℝ)) : crossGauge (crossCoordinates p)≤3 := by
  change max |p 0| |p 1|≤3
  cases k
  · change p∈iBlock at hp
    exact max_le (abs_le.mpr hp.1) (abs_le.mpr hp.2.1)
  · change p∈lBlock at hp
    rcases hp with h|h
    · exact max_le (abs_le.mpr h.1) (abs_le.mpr h.2.1)
    · linarith only [h.2.2.1,hz]

 theorem roundPrototypeShell_mem_closed_complement (k : Bool) (q : roundAnnulusCylinder) :
    roundPrototypeShell k q∈closure (roundPrototypeParent k\roundPrototypeThickCore k) := by
  cases k
  · exact (iFiniteRoundShellHomeomorph q).property
  · exact (lFiniteRoundShellHomeomorph q).property

 theorem roundPrototype_closed_complement_entry_gap (k : Bool) (p : UnitSpace)
    (hp : p∈closure (roundPrototypeParent k\roundPrototypeThickCore k)) :
    (3/7 : ℝ)≤crossGauge (crossCoordinates p) ∨ (1 : ℝ)≤p 2 := by
  let E : Set UnitSpace := {v | (3/7 : ℝ)≤crossGauge (crossCoordinates v) ∨ (1 : ℝ)≤v 2}
  have hE : IsClosed E :=
    (isClosed_le continuous_const (continuous_crossGauge.comp continuous_crossCoordinates)).union
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))
  have hs : roundPrototypeParent k\roundPrototypeThickCore k⊆E := by
    intro v hv
    change (3/7 : ℝ)≤crossGauge (crossCoordinates v) ∨ (1 : ℝ)≤v 2
    by_contra hn
    push_neg at hn
    have hc := roundPrototypeThickCore_first_box_mem k v hn.1.le
      ⟨roundPrototypeParent_entry_nonneg k v hv.1,hn.2.le⟩
    exact hv.2 hc
  exact hE.closure_subset (closure_mono hs hp)

 theorem roundPrototypeShell_low_gauge_annulus (k : Bool) (q : roundAnnulusCylinder)
    (hz : roundPrototypeShell k q 2<(1/2 : ℝ)) :
    crossGauge (crossCoordinates (roundPrototypeShell k q))∈Icc (3/7 : ℝ) 3 := by
  have hg := roundPrototype_closed_complement_entry_gap k (roundPrototypeShell k q)
    (roundPrototypeShell_mem_closed_complement k q)
  have hlo : (3/7 : ℝ)≤crossGauge (crossCoordinates (roundPrototypeShell k q)) := by
    rcases hg with h|h
    · exact h
    · linarith only [h,hz]
  exact ⟨hlo,roundPrototypeParent_low_cross_bound k _ (roundPrototypeShell_mem k q) hz⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundPrototypeThickCore
#print axioms RicciVerification.Grushin.Wu.roundPrototypeThickCore_first_box_mem
#print axioms RicciVerification.Grushin.Wu.roundPrototypeParent_entry_nonneg
#print axioms RicciVerification.Grushin.Wu.roundPrototypeParent_low_cross_bound
#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_mem_closed_complement
#print axioms RicciVerification.Grushin.Wu.roundPrototype_closed_complement_entry_gap
#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_low_gauge_annulus
