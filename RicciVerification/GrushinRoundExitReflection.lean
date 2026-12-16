module

public import RicciVerification.GrushinRoundEntryEscape
public import RicciVerification.GrushinReflectedCores

/-! Actual affine I/L exit reflections preserve the literal parents,
cores and closed complements. This transfers ENTRY geometry to the EXIT
plane without assuming that either finite or infinite map commutes with
a reflection. The L translation7/2 is retained in the actual point map. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundPrototypeReflection (k : Bool) : UnitSpace≃ₜUnitSpace :=
    if k then lReflectionHomeomorph else iReflectionHomeomorph

 theorem roundPrototypeReflection_involutive (k : Bool) (p : UnitSpace) :
    roundPrototypeReflection k (roundPrototypeReflection k p)=p := by
  cases k
  · exact iBlockReflection_involution p
  · exact lBlockReflection_involution p

 theorem roundPrototypeReflection_dist (k : Bool) (p q : UnitSpace) :
    dist (roundPrototypeReflection k p) (roundPrototypeReflection k q)=dist p q := by
  cases k
  · exact iBlockReflection_dist p q
  · exact lBlockReflection_dist p q

 theorem roundPrototypeReflection_entry (k : Bool) (p : UnitSpace) :
    roundPrototypeReflection k p 2=curveExit (roundPrototypeCurveKind k) p := by
  cases k <;> norm_num [roundPrototypeReflection,roundPrototypeCurveKind,curveExit,
    iReflectionHomeomorph,lReflectionHomeomorph,iBlockReflection,lBlockReflection]

 theorem roundPrototypeReflection_parent_forward (k : Bool) (p : UnitSpace)
    (hp : p∈roundPrototypeParent k) : roundPrototypeReflection k p∈roundPrototypeParent k := by
  cases k
  · change p∈iBlock at hp
    change p 0∈Icc (-3 : ℝ) 3 ∧ p 1∈Icc (-3 : ℝ) 3 ∧ (7-p 2)∈Icc (0 : ℝ) 7
    refine ⟨hp.1,hp.2.1,?_,?_⟩ <;> linarith only [hp.2.2.1,hp.2.2.2]
  · change p∈lBlock at hp
    change lBlockReflection p∈lBlock
    rcases hp with h|h
    · apply Or.inr
      change p 0∈Icc (-3 : ℝ) 3 ∧ (7/2-p 2)∈Icc (-3 : ℝ) (7/2) ∧
        (7/2-p 1)∈Icc (1/2 : ℝ) (13/2)
      refine ⟨h.1,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [h.2.1.1,h.2.1.2,h.2.2.1,h.2.2.2]
    · apply Or.inl
      change p 0∈Icc (-3 : ℝ) 3 ∧ (7/2-p 2)∈Icc (-3 : ℝ) 3 ∧
        (7/2-p 1)∈Icc (0 : ℝ) (13/2)
      refine ⟨h.1,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [h.2.1.1,h.2.1.2,h.2.2.1,h.2.2.2]

 theorem roundPrototypeReflection_parent_iff (k : Bool) (p : UnitSpace) :
    p∈roundPrototypeParent k ↔ roundPrototypeReflection k p∈roundPrototypeParent k := by
  constructor
  · exact roundPrototypeReflection_parent_forward k p
  · intro h
    have hp := roundPrototypeReflection_parent_forward k (roundPrototypeReflection k p) h
    simpa only [roundPrototypeReflection_involutive] using hp

 theorem roundPrototypeReflection_core_iff (k : Bool) (p : UnitSpace) :
    p∈roundPrototypeThickCore k ↔ roundPrototypeReflection k p∈roundPrototypeThickCore k := by
  cases k
  · exact iBlockReflection_mem_core_iff p
  · exact lBlockReflection_mem_core_iff p

 theorem roundPrototypeReflection_closed_complement (k : Bool) (p : UnitSpace)
    (hp : p∈closure (roundPrototypeParent k\roundPrototypeThickCore k)) :
    roundPrototypeReflection k p∈closure (roundPrototypeParent k\roundPrototypeThickCore k) := by
  have hs : roundPrototypeReflection k '' (roundPrototypeParent k\roundPrototypeThickCore k)⊆
      roundPrototypeParent k\roundPrototypeThickCore k := by
    rintro v ⟨w,hw,rfl⟩
    refine ⟨(roundPrototypeReflection_parent_iff k w).mp hw.1,?_⟩
    intro hc
    exact hw.2 ((roundPrototypeReflection_core_iff k w).mpr hc)
  have hi : roundPrototypeReflection k '' closure (roundPrototypeParent k\roundPrototypeThickCore k)⊆
      closure (roundPrototypeReflection k '' (roundPrototypeParent k\roundPrototypeThickCore k)) :=
    image_closure_subset_closure_image (roundPrototypeReflection k).continuous
  exact closure_mono hs (hi (mem_image_of_mem _ hp))

 theorem roundPrototypeShell_low_exit_gauge (k : Bool) (q : roundAnnulusCylinder)
    (hz : curveExit (roundPrototypeCurveKind k) (roundPrototypeShell k q)<(1/2 : ℝ)) :
    crossGauge (crossCoordinates (roundPrototypeReflection k (roundPrototypeShell k q)))∈Icc (3/7 : ℝ) 3 := by
  have hp := roundPrototypeShell_mem k q
  have hrp := (roundPrototypeReflection_parent_iff k _).mp hp
  have hrc := roundPrototypeReflection_closed_complement k _ (roundPrototypeShell_mem_closed_complement k q)
  have hz' : roundPrototypeReflection k (roundPrototypeShell k q) 2<(1/2 : ℝ) := by
    rwa [roundPrototypeReflection_entry]
  have hg := roundPrototype_closed_complement_entry_gap k _ hrc
  have hlo : (3/7 : ℝ)≤crossGauge (crossCoordinates (roundPrototypeReflection k (roundPrototypeShell k q))) := by
    rcases hg with h|h
    · exact h
    · linarith only [h,hz']
  exact ⟨hlo,roundPrototypeParent_low_cross_bound k _ hrp hz'⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundPrototypeReflection
#print axioms RicciVerification.Grushin.Wu.roundPrototypeReflection_involutive
#print axioms RicciVerification.Grushin.Wu.roundPrototypeReflection_dist
#print axioms RicciVerification.Grushin.Wu.roundPrototypeReflection_entry
#print axioms RicciVerification.Grushin.Wu.roundPrototypeReflection_parent_forward
#print axioms RicciVerification.Grushin.Wu.roundPrototypeReflection_parent_iff
#print axioms RicciVerification.Grushin.Wu.roundPrototypeReflection_core_iff
#print axioms RicciVerification.Grushin.Wu.roundPrototypeReflection_closed_complement
#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_low_exit_gauge
