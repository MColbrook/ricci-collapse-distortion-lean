module

public import RicciVerification.GrushinTaperedParameter
public import RicciVerification.GrushinAmbientExtension

/-! Genuine physical ambient extensions of the height-tapered contractions.
The literal cylinder frontier is proved fixed; actual same-dimensional
invariance of domain transfers that frontier to the concrete enlarged cores.
The resulting ambient maps are actual homeomorphisms fixed outside those
cores. Quantitative varying-height bounds are a separate later result. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

def strictParameterCylinder : Set UnitSpace :=
  {q | q 0∈Ioo (-3/7 : ℝ) (3/7) ∧ q 1∈Ioo (-3/7 : ℝ) (3/7) ∧ q 2∈Ioo (0 : ℝ) 49}

theorem strictParameterCylinder_isOpen : IsOpen strictParameterCylinder :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
    ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))

theorem strictParameterCylinder_subset : strictParameterCylinder⊆parameterCylinder := by
  rintro q ⟨h0,h1,h2⟩
  exact ⟨⟨h0.1.le,h0.2.le⟩,⟨h1.1.le,h1.2.le⟩,⟨h2.1.le,h2.2.le⟩⟩

theorem parameter_frontier_faces (q : parameterCylinder) (hq : (q : UnitSpace)∈frontier parameterCylinder) :
    |(q : UnitSpace) 0|=(3/7 : ℝ) ∨ |(q : UnitSpace) 1|=(3/7 : ℝ) ∨
      (q : UnitSpace) 2=0 ∨ (q : UnitSpace) 2=49 := by
  by_contra hn
  push_neg at hn
  have ha0 : |(q : UnitSpace) 0| ≤ (3/7 : ℝ) :=
    abs_le.mpr ⟨by linarith [q.property.1.1],q.property.1.2⟩
  have ha1 : |(q : UnitSpace) 1| ≤ (3/7 : ℝ) :=
    abs_le.mpr ⟨by linarith [q.property.2.1.1],q.property.2.1.2⟩
  have hs : (q : UnitSpace)∈strictParameterCylinder := by
    refine ⟨?_,?_,?_,?_⟩
    · have h := abs_lt.mp (lt_of_le_of_ne ha0 hn.1)
      exact ⟨by linarith [h.1],h.2⟩
    · have h := abs_lt.mp (lt_of_le_of_ne ha1 hn.2.1)
      exact ⟨by linarith [h.1],h.2⟩
    · exact lt_of_le_of_ne q.property.2.2.1 (Ne.symm hn.2.2.1)
    · exact lt_of_le_of_ne q.property.2.2.2 hn.2.2.2
  have hi := (strictParameterCylinder_isOpen.subset_interior_iff.mpr strictParameterCylinder_subset) hs
  exact hq.2 hi

variable {ε : ℝ} (hε : 0 < ε) (hεi : ε ≤ collarInnerRadius)

theorem taperedParameterMap_fix_frontier (q : parameterCylinder)
    (hq : (q : UnitSpace)∈frontier parameterCylinder) :
    taperedParameterMap hε hεi q=(q : UnitSpace) := by
  rcases parameter_frontier_faces q hq with h0 | h1 | h2 | h3
  · apply taperedParameterMap_fix_lateral hε hεi
    have h := norm_le_pi_norm (collarCross (q : UnitSpace)) (0 : Fin 2)
    simpa only [Real.norm_eq_abs,collarCross,Fin.castSucc_zero,h0] using h
  · apply taperedParameterMap_fix_lateral hε hεi
    have h := norm_le_pi_norm (collarCross (q : UnitSpace)) (1 : Fin 2)
    change |(q : UnitSpace) 1| ≤ ‖collarCross (q : UnitSpace)‖ at h
    simpa only [h1] using h
  · exact taperedParameterMap_fix_endcaps hε hεi (Or.inl h2)
  · exact taperedParameterMap_fix_endcaps hε hεi (Or.inr h3)

theorem taperedParameterHomeomorph_fix_frontier (q : parameterCylinder)
    (hq : (q : UnitSpace)∈frontier parameterCylinder) :
    taperedParameterHomeomorph hε hεi q=q := by
  apply Subtype.ext
  rw [taperedParameterHomeomorph_apply]
  exact taperedParameterMap_fix_frontier hε hεi q hq

private theorem compact_of_cylinder_homeomorph {T : Set UnitSpace} (H : parameterCylinder≃ₜT) : IsCompact T := by
  letI : CompactSpace parameterCylinder := isCompact_iff_compactSpace.mp parameterCylinder_isCompact
  have hr : Set.range (fun q : parameterCylinder => (H q : UnitSpace))=T := by
    ext y
    constructor
    · rintro ⟨q,rfl⟩
      exact (H q).property
    · intro hy
      obtain ⟨q,hq⟩ := H.surjective ⟨y,hy⟩
      exact ⟨q,congrArg Subtype.val hq⟩
  rw [←hr]
  exact isCompact_range (continuous_subtypeVal.comp H.continuous)

theorem iCollarCore_isClosed : IsClosed iCollarCore :=
  (compact_of_cylinder_homeomorph iCollarCoreHomeomorph).isClosed
theorem lCollarCore_isClosed : IsClosed lCollarCore :=
  (compact_of_cylinder_homeomorph lCollarCoreHomeomorph).isClosed

def iTaperedCoreHomeomorph : iCollarCore≃ₜiCollarCore :=
  iCollarCoreHomeomorph.symm.trans ((taperedParameterHomeomorph hε hεi).trans iCollarCoreHomeomorph)
def lTaperedCoreHomeomorph : lCollarCore≃ₜlCollarCore :=
  lCollarCoreHomeomorph.symm.trans ((taperedParameterHomeomorph hε hεi).trans lCollarCoreHomeomorph)

theorem iTaperedCoreHomeomorph_fix_frontier (y : iCollarCore) (hy : (y : UnitSpace)∈frontier iCollarCore) :
    (iTaperedCoreHomeomorph hε hεi y : UnitSpace)=(y : UnitSpace) := by
  have hpre := subsetHomeomorph_preimage_frontier iCollarCoreHomeomorph y hy
  have hp := taperedParameterHomeomorph_fix_frontier hε hεi (iCollarCoreHomeomorph.symm y) hpre
  change (iCollarCoreHomeomorph (taperedParameterHomeomorph hε hεi (iCollarCoreHomeomorph.symm y)) : UnitSpace)=(y : UnitSpace)
  rw [hp,Homeomorph.apply_symm_apply]

theorem lTaperedCoreHomeomorph_fix_frontier (y : lCollarCore) (hy : (y : UnitSpace)∈frontier lCollarCore) :
    (lTaperedCoreHomeomorph hε hεi y : UnitSpace)=(y : UnitSpace) := by
  have hpre := subsetHomeomorph_preimage_frontier lCollarCoreHomeomorph y hy
  have hp := taperedParameterHomeomorph_fix_frontier hε hεi (lCollarCoreHomeomorph.symm y) hpre
  change (lCollarCoreHomeomorph (taperedParameterHomeomorph hε hεi (lCollarCoreHomeomorph.symm y)) : UnitSpace)=(y : UnitSpace)
  rw [hp,Homeomorph.apply_symm_apply]

/-- Actual global ambient I-core contraction homeomorphism. -/
def iTaperedPhysicalAmbient : UnitSpace≃ₜUnitSpace :=
  boundaryFixedAmbientHomeomorph iCollarCore_isClosed (iTaperedCoreHomeomorph hε hεi)
    (iTaperedCoreHomeomorph_fix_frontier hε hεi)
/-- Actual global ambient L-core contraction homeomorphism. -/
def lTaperedPhysicalAmbient : UnitSpace≃ₜUnitSpace :=
  boundaryFixedAmbientHomeomorph lCollarCore_isClosed (lTaperedCoreHomeomorph hε hεi)
    (lTaperedCoreHomeomorph_fix_frontier hε hεi)

theorem iTaperedPhysicalAmbient_eq_outside {q : UnitSpace} (hq : q∉iCollarCore) :
    iTaperedPhysicalAmbient hε hεi q=q := boundaryFixedAmbient_not_mem _ hq
theorem lTaperedPhysicalAmbient_eq_outside {q : UnitSpace} (hq : q∉lCollarCore) :
    lTaperedPhysicalAmbient hε hεi q=q := boundaryFixedAmbient_not_mem _ hq

theorem iTaperedPhysicalAmbient_apply_on_core (q : iCollarCore) :
    iTaperedPhysicalAmbient hε hεi (q : UnitSpace)=(iTaperedCoreHomeomorph hε hεi q : UnitSpace) :=
  boundaryFixedAmbient_mem _ q.property

theorem lTaperedPhysicalAmbient_apply_on_core (q : lCollarCore) :
    lTaperedPhysicalAmbient hε hεi (q : UnitSpace)=(lTaperedCoreHomeomorph hε hεi q : UnitSpace) :=
  boundaryFixedAmbient_mem _ q.property

end RicciVerification.Grushin.Wu
end
