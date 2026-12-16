module

public import RicciVerification.GrushinPLCoreMonotone
public import RicciVerification.GrushinTubeReflection

/-! Height order of EVERY original labelled I-tube fibre. The original
bilinear formulas are used, not the newer PL replacement. The bound on the
transverse bend coordinate is proved from actual closed-strip membership.
Canonical monotone-union machinery and the already checked actual source
axis directions are reused (Mathlib contributors, Apache-2.0). No shell or
angular homeomorphism is inferred from this order statement. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem bendY_monotone_of_le_half {a : ℝ} (ha : a≤7/2) : Monotone (bendY a) := by
  intro s t hst
  have hm : max (s-7/2) 0≤max (t-7/2) 0 := max_le_max (by linarith) (le_refl _)
  have h := mul_le_mul_of_nonneg_right hm (show 0≤(2/7 : ℝ)*(7/2-a) by positivity)
  unfold bendY
  nlinarith

 theorem bendZ_monotone_of_le_half {a : ℝ} (ha : a≤7/2) : Monotone (bendZ a) := by
  intro s t hst
  have hm : min s (7/2)≤min t (7/2) := min_le_min hst (le_refl _)
  have h := mul_le_mul_of_nonneg_right hm (show 0≤(2/7 : ℝ)*(7/2-a) by positivity)
  unfold bendZ
  nlinarith

 theorem lBend_height_coordinates_mono {q r : UnitSpace}
    (ha : q 1≤7/2) (hy : q 1=r 1) (hz : q 2≤r 2) :
    lBend q 1≤lBend r 1 ∧ lBend q 2≤lBend r 2 := by
  change bendY (q 1) (q 2)≤bendY (r 1) (r 2) ∧
    bendZ (q 1) (q 2)≤bendZ (r 1) (r 2)
  rw [←hy]
  exact ⟨bendY_monotone_of_le_half ha hz,bendZ_monotone_of_le_half ha hz⟩

private theorem original_quarterInput_transverse_eq (k : Fin 4) {q r : UnitSpace}
    (h0 : q 0=r 0) (h1 : q 1=r 1) :
    quarterInput k q 0=quarterInput k r 0 ∧ quarterInput k q 1=quarterInput k r 1 := by
  fin_cases k <;> simp only [quarterInput,quarterX,quarterY,Fin.isValue] <;> simp_all

 theorem iStripMap_height_mono (j : Fin 49) {q r : UnitSpace}
    (hq : q∈parameterStrip j) (h0 : q 0=r 0) (h1 : q 1=r 1) (h2 : q 2≤r 2) :
    iStripMap j q 2≤ iStripMap j r 2 := by
  let p := quarterInput (iChildTwist j) (stripToSource j q)
  let p' := quarterInput (iChildTwist j) (stripToSource j r)
  have he0 : stripToSource j q 0=stripToSource j r 0 := by
    change 7*q 0=7*r 0
    rw [h0]
  have he1 : stripToSource j q 1=stripToSource j r 1 := by
    change 7*q 1=7*r 1
    rw [h1]
  have hp := original_quarterInput_transverse_eq (iChildTwist j) he0 he1
  have hp2 : p 2≤p' 2 := by
    change 7*(q 2-(j.val : ℝ))≤7*(r 2-(j.val : ℝ))
    linarith
  have hpm : p∈iBlock :=
    (quarterInput_mem_iBlock_iff _ _).mp ((mem_parameterStrip_iff j q).mp hq)
  have hpa : p 1≤7/2 := by linarith [hpm.2.1.2]
  change iChildMap j (if UnitStraight iCoreVertices j then p else lBend p) 2≤
    iChildMap j (if UnitStraight iCoreVertices j then p' else lBend p') 2
  by_cases hs : UnitStraight iCoreVertices j
  · simp only [if_pos hs]
    exact iChildMap_straight_height_mono j hp.1 hp.2 hp2
  · simp only [if_neg hs]
    have hb := lBend_height_coordinates_mono hpa hp.2 hp2
    exact iChildMap_bent_height_mono j hs hp.1 hb.1 hb.2

 theorem iOriginalCore_fibre_height_monotone {a b : ℝ}
    (ha : a∈Icc (-3/7 : ℝ) (3/7)) (hb : b∈Icc (-3/7 : ℝ) (3/7)) :
    MonotoneOn (fun t : ℝ => iClosedStripSystem.gluedAmbient (stripPoint a b t) 2)
      (Icc (0 : ℝ) 49) := by
  apply monotoneOn_unit_interval_chain _ 49
  intro j hj s hs t ht hst
  let k : Fin 49 := ⟨j,hj⟩
  have hs' : stripPoint a b s∈parameterStrip k := ⟨ha,hb,hs⟩
  have ht' : stripPoint a b t∈parameterStrip k := ⟨ha,hb,ht⟩
  change iClosedStripSystem.gluedAmbient (stripPoint a b s) 2≤
    iClosedStripSystem.gluedAmbient (stripPoint a b t) 2
  rw [iClosedStripSystem.gluedAmbient_apply _ (parameterStrip_subset_cylinder k hs'),
    iClosedStripSystem.gluedAmbient_apply _ (parameterStrip_subset_cylinder k ht'),
    iClosedStripSystem.gluedMap_apply k _ hs',iClosedStripSystem.gluedMap_apply k _ ht']
  exact iStripMap_height_mono k hs' rfl rfl hst

 theorem iOriginalCoreHomeomorph_height_mono {x y : parameterCylinder}
    (h0 : (x : UnitSpace) 0=(y : UnitSpace) 0)
    (h1 : (x : UnitSpace) 1=(y : UnitSpace) 1)
    (h2 : (x : UnitSpace) 2≤(y : UnitSpace) 2) :
    (iClosedStripSystem.gluedHomeomorph x : UnitSpace) 2≤
      (iClosedStripSystem.gluedHomeomorph y : UnitSpace) 2 := by
  have h := iOriginalCore_fibre_height_monotone x.property.1 x.property.2.1 x.property.2.2 y.property.2.2 h2
  have hx : stripPoint ((x : UnitSpace) 0) ((x : UnitSpace) 1) ((x : UnitSpace) 2)=(x : UnitSpace) := by
    ext k
    fin_cases k <;> rfl
  have hy : stripPoint ((x : UnitSpace) 0) ((x : UnitSpace) 1) ((y : UnitSpace) 2)=(y : UnitSpace) := by
    ext k
    fin_cases k
    · exact h0
    · exact h1
    · rfl
  change iClosedStripSystem.gluedAmbient
    (stripPoint ((x : UnitSpace) 0) ((x : UnitSpace) 1) ((x : UnitSpace) 2)) 2≤
    iClosedStripSystem.gluedAmbient
      (stripPoint ((x : UnitSpace) 0) ((x : UnitSpace) 1) ((y : UnitSpace) 2)) 2 at h
  rw [hx,hy,iClosedStripSystem.gluedAmbient_apply _ x.property,
    iClosedStripSystem.gluedAmbient_apply _ y.property] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.bendY_monotone_of_le_half
#print axioms RicciVerification.Grushin.Wu.bendZ_monotone_of_le_half
#print axioms RicciVerification.Grushin.Wu.lBend_height_coordinates_mono
#print axioms RicciVerification.Grushin.Wu.iStripMap_height_mono
#print axioms RicciVerification.Grushin.Wu.iOriginalCore_fibre_height_monotone
#print axioms RicciVerification.Grushin.Wu.iOriginalCoreHomeomorph_height_mono
