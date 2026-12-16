module

public import RicciVerification.GrushinCollarContainment
public import RicciVerification.GrushinTaperedBounds

/-! Genuine globally bilipschitz ambient physical-core contractions.
The actual endcap-fixed maps, concrete collar metric bounds, true frontier
transport and closed-cover pasting discharge every geometric supplier.
These shrink the middle original core and preserve the original parents;
they do not yet straighten the full physical parent-minus-core annulus. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

def taperedAmbientConstant (ε : ℝ) : ℝ := 1+983040*(300+200/ε)

theorem one_le_taperedAmbientConstant {ε : ℝ} (hε : 0 < ε) : 1 ≤ taperedAmbientConstant ε := by
  dsimp [taperedAmbientConstant]
  have hd : 0 ≤ 200/ε := by positivity
  nlinarith

def taperedAmbientNN {ε : ℝ} (hε : 0 < ε) : NNReal :=
  ⟨taperedAmbientConstant ε,zero_le_one.trans (one_le_taperedAmbientConstant hε)⟩

private theorem tapered_conjugate_metric {T : Set UnitSpace} (H : parameterCylinder≃ₜT)
    (hH : ∀ q q',dist (H q) (H q') ≤ 40*dist q q')
    (hHinv : ∀ x y,dist (H.symm x) (H.symm y) ≤ 24576*dist x y)
    (P : parameterCylinder≃ₜparameterCylinder) {K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ q q',dist (P q) (P q') ≤ K*dist q q') (x y : T) :
    dist (H (P (H.symm x))) (H (P (H.symm y))) ≤ (40*K*24576)*dist x y := by
  calc
    _ ≤ 40*dist (P (H.symm x)) (P (H.symm y)) := hH _ _
    _ ≤ 40*(K*dist (H.symm x) (H.symm y)) := mul_le_mul_of_nonneg_left (hP _ _) (by norm_num)
    _ ≤ 40*(K*(24576*dist x y)) := by gcongr; exact hHinv _ _
    _ = _ := by ring

variable {ε : ℝ} (hε : 0 < ε) (hεi : ε ≤ collarInnerRadius)

theorem iTaperedCore_dist_le (x y : iCollarCore) :
    dist (iTaperedCoreHomeomorph hε hεi x) (iTaperedCoreHomeomorph hε hεi y) ≤ taperedAmbientConstant ε*dist x y := by
  have h := tapered_conjugate_metric iCollarCoreHomeomorph iCollarCore_forward_bound iCollarCore_inverse_bound
    (taperedParameterHomeomorph hε hεi) (by norm_num : (0:ℝ) ≤ 300)
    (fun q q' => (taperedParameterHomeomorph_dist_bounds hε hεi q q').1) x y
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  dsimp [taperedAmbientConstant]
  have hd : 0 ≤ 200/ε := by positivity
  nlinarith

theorem lTaperedCore_dist_le (x y : lCollarCore) :
    dist (lTaperedCoreHomeomorph hε hεi x) (lTaperedCoreHomeomorph hε hεi y) ≤ taperedAmbientConstant ε*dist x y := by
  have h := tapered_conjugate_metric lCollarCoreHomeomorph lCollarCore_forward_bound lCollarCore_inverse_bound
    (taperedParameterHomeomorph hε hεi) (by norm_num : (0:ℝ) ≤ 300)
    (fun q q' => (taperedParameterHomeomorph_dist_bounds hε hεi q q').1) x y
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  dsimp [taperedAmbientConstant]
  have hd : 0 ≤ 200/ε := by positivity
  nlinarith

theorem iTaperedCore_symm_dist_le (x y : iCollarCore) :
    dist ((iTaperedCoreHomeomorph hε hεi).symm x) ((iTaperedCoreHomeomorph hε hεi).symm y) ≤ taperedAmbientConstant ε*dist x y := by
  have hp (q q' : parameterCylinder) :
      dist ((taperedParameterHomeomorph hε hεi).symm q) ((taperedParameterHomeomorph hε hεi).symm q') ≤ (200/ε)*dist q q' := by
    simpa only [Homeomorph.apply_symm_apply] using (taperedParameterHomeomorph_dist_bounds hε hεi
      ((taperedParameterHomeomorph hε hεi).symm q) ((taperedParameterHomeomorph hε hεi).symm q')).2
  have h := tapered_conjugate_metric iCollarCoreHomeomorph iCollarCore_forward_bound iCollarCore_inverse_bound
    (taperedParameterHomeomorph hε hεi).symm (by positivity : (0:ℝ) ≤ 200/ε) hp x y
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  dsimp [taperedAmbientConstant]
  linarith

theorem lTaperedCore_symm_dist_le (x y : lCollarCore) :
    dist ((lTaperedCoreHomeomorph hε hεi).symm x) ((lTaperedCoreHomeomorph hε hεi).symm y) ≤ taperedAmbientConstant ε*dist x y := by
  have hp (q q' : parameterCylinder) :
      dist ((taperedParameterHomeomorph hε hεi).symm q) ((taperedParameterHomeomorph hε hεi).symm q') ≤ (200/ε)*dist q q' := by
    simpa only [Homeomorph.apply_symm_apply] using (taperedParameterHomeomorph_dist_bounds hε hεi
      ((taperedParameterHomeomorph hε hεi).symm q) ((taperedParameterHomeomorph hε hεi).symm q')).2
  have h := tapered_conjugate_metric lCollarCoreHomeomorph lCollarCore_forward_bound lCollarCore_inverse_bound
    (taperedParameterHomeomorph hε hεi).symm (by positivity : (0:ℝ) ≤ 200/ε) hp x y
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  dsimp [taperedAmbientConstant]
  linarith

theorem iTaperedPhysicalAmbient_lipschitz : LipschitzWith (taperedAmbientNN hε) (iTaperedPhysicalAmbient hε hεi) :=
  boundaryFixedAmbient_lipschitz iCollarCore_isClosed (iTaperedCoreHomeomorph hε hεi)
    (iTaperedCoreHomeomorph_fix_frontier hε hεi) (taperedAmbientNN hε)
    (by exact_mod_cast one_le_taperedAmbientConstant hε) (iTaperedCore_dist_le hε hεi)

theorem lTaperedPhysicalAmbient_lipschitz : LipschitzWith (taperedAmbientNN hε) (lTaperedPhysicalAmbient hε hεi) :=
  boundaryFixedAmbient_lipschitz lCollarCore_isClosed (lTaperedCoreHomeomorph hε hεi)
    (lTaperedCoreHomeomorph_fix_frontier hε hεi) (taperedAmbientNN hε)
    (by exact_mod_cast one_le_taperedAmbientConstant hε) (lTaperedCore_dist_le hε hεi)

private theorem inverse_fixes_frontier {S : Set UnitSpace} (H : S≃ₜS)
    (hfix : ∀x : S,(x : UnitSpace)∈frontier S → (H x : UnitSpace)=(x : UnitSpace)) :
    ∀x : S,(x : UnitSpace)∈frontier S → (H.symm x : UnitSpace)=(x : UnitSpace) := by
  intro x hx
  have he : H x=x := Subtype.ext (hfix x hx)
  have hi : H.symm x=x := by
    apply H.injective
    rw [H.apply_symm_apply]
    exact he.symm
  exact congrArg Subtype.val hi

theorem iTaperedPhysicalAmbient_symm_lipschitz :
    LipschitzWith (taperedAmbientNN hε) (iTaperedPhysicalAmbient hε hεi).symm :=
  boundaryFixedAmbient_lipschitz iCollarCore_isClosed (iTaperedCoreHomeomorph hε hεi).symm
    (inverse_fixes_frontier _ (iTaperedCoreHomeomorph_fix_frontier hε hεi)) (taperedAmbientNN hε)
    (by exact_mod_cast one_le_taperedAmbientConstant hε) (iTaperedCore_symm_dist_le hε hεi)

theorem lTaperedPhysicalAmbient_symm_lipschitz :
    LipschitzWith (taperedAmbientNN hε) (lTaperedPhysicalAmbient hε hεi).symm :=
  boundaryFixedAmbient_lipschitz lCollarCore_isClosed (lTaperedCoreHomeomorph hε hεi).symm
    (inverse_fixes_frontier _ (lTaperedCoreHomeomorph_fix_frontier hε hεi)) (taperedAmbientNN hε)
    (by exact_mod_cast one_le_taperedAmbientConstant hε) (lTaperedCore_symm_dist_le hε hεi)

/-- Genuine globally bilateral bound for the actual ambient physical map. -/
theorem iTaperedPhysicalAmbient_bilipschitz (x y : UnitSpace) :
    dist (iTaperedPhysicalAmbient hε hεi x) (iTaperedPhysicalAmbient hε hεi y) ≤ taperedAmbientConstant ε*dist x y ∧
      dist x y ≤ taperedAmbientConstant ε*dist (iTaperedPhysicalAmbient hε hεi x) (iTaperedPhysicalAmbient hε hεi y) := by
  constructor
  · exact (iTaperedPhysicalAmbient_lipschitz hε hεi).dist_le_mul x y
  · have h := (iTaperedPhysicalAmbient_symm_lipschitz hε hεi).dist_le_mul
      (iTaperedPhysicalAmbient hε hεi x) (iTaperedPhysicalAmbient hε hεi y)
    have hc : (taperedAmbientNN hε : ℝ)=taperedAmbientConstant ε := rfl
    rw [hc] at h
    simpa only [Homeomorph.symm_apply_apply] using h

theorem lTaperedPhysicalAmbient_bilipschitz (x y : UnitSpace) :
    dist (lTaperedPhysicalAmbient hε hεi x) (lTaperedPhysicalAmbient hε hεi y) ≤ taperedAmbientConstant ε*dist x y ∧
      dist x y ≤ taperedAmbientConstant ε*dist (lTaperedPhysicalAmbient hε hεi x) (lTaperedPhysicalAmbient hε hεi y) := by
  constructor
  · exact (lTaperedPhysicalAmbient_lipschitz hε hεi).dist_le_mul x y
  · have h := (lTaperedPhysicalAmbient_symm_lipschitz hε hεi).dist_le_mul
      (lTaperedPhysicalAmbient hε hεi x) (lTaperedPhysicalAmbient hε hεi y)
    have hc : (taperedAmbientNN hε : ℝ)=taperedAmbientConstant ε := rfl
    rw [hc] at h
    simpa only [Homeomorph.symm_apply_apply] using h

theorem iTaperedCore_middle_thin_iff (q : iCollarCore)
    (hq0 : 1 ≤ (iCollarCoreHomeomorph.symm q : UnitSpace) 2)
    (hq1 : (iCollarCoreHomeomorph.symm q : UnitSpace) 2 ≤ 48) :
    iTaperedCoreHomeomorph hε hεi q∈iThinPhysicalCore ε ↔ (q : UnitSpace)∈iThickCore := by
  have hp : taperedParameterHomeomorph hε hεi (iCollarCoreHomeomorph.symm q)=
      (physicalSqueezeData ε hε hεi).parameterHomeomorph rfl (iCollarCoreHomeomorph.symm q) := by
    apply Subtype.ext
    change taperedParameterMap hε hεi (iCollarCoreHomeomorph.symm q)=
      (physicalSqueezeData ε hε hεi).coordinateHomeomorph (iCollarCoreHomeomorph.symm q)
    exact taperedParameterMap_middle hε hεi hq0 hq1
  have he : iTaperedCoreHomeomorph hε hεi q=iPhysicalSqueeze hε hεi q :=
    congrArg iCollarCoreHomeomorph hp
  rw [he]
  exact iPhysicalSqueeze_thin_iff hε hεi q

theorem lTaperedCore_middle_thin_iff (q : lCollarCore)
    (hq0 : 1 ≤ (lCollarCoreHomeomorph.symm q : UnitSpace) 2)
    (hq1 : (lCollarCoreHomeomorph.symm q : UnitSpace) 2 ≤ 48) :
    lTaperedCoreHomeomorph hε hεi q∈lThinPhysicalCore ε ↔ (q : UnitSpace)∈lThickCore := by
  have hp : taperedParameterHomeomorph hε hεi (lCollarCoreHomeomorph.symm q)=
      (physicalSqueezeData ε hε hεi).parameterHomeomorph rfl (lCollarCoreHomeomorph.symm q) := by
    apply Subtype.ext
    change taperedParameterMap hε hεi (lCollarCoreHomeomorph.symm q)=
      (physicalSqueezeData ε hε hεi).coordinateHomeomorph (lCollarCoreHomeomorph.symm q)
    exact taperedParameterMap_middle hε hεi hq0 hq1
  have he : lTaperedCoreHomeomorph hε hεi q=lPhysicalSqueeze hε hεi q :=
    congrArg lCollarCoreHomeomorph hp
  rw [he]
  exact lPhysicalSqueeze_thin_iff hε hεi q

end RicciVerification.Grushin.Wu
end
