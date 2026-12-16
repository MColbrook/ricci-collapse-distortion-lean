module

public import RicciVerification.GrushinPLCoreTube
public import Mathlib.Order.Monotone.Union

/-! Whole-cylinder height monotonicity of the actual new I core chart.
The canonical Mathlib monotone-union theorem (Mathlib contributors,
Apache-2.0) joins the49 closed intervals at their shared endpoints. The
full fixed-transverse family is covered, not just its central axis. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

/-- Monotonicity on all consecutive closed unit intervals implies monotonicity
on their complete finite union. No continuity or sampling premise is used. -/
theorem monotoneOn_unit_interval_chain (f : ℝ→ℝ) (n : ℕ) :
    (∀j : ℕ,j<n → MonotoneOn f (Icc (j : ℝ) ((j : ℝ)+1))) →
      MonotoneOn f (Icc (0 : ℝ) (n : ℝ)) := by
  induction n with
  | zero =>
      intro h x hx y hy hxy
      simp only [Nat.cast_zero] at hx hy
      have hx0 : x=0 := le_antisymm hx.2 hx.1
      have hy0 : y=0 := le_antisymm hy.2 hy.1
      rw [hx0,hy0]
  | succ n ih =>
      intro h
      have hl := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
      have hr := h n (Nat.lt_succ_self n)
      have hn0 : (0 : ℝ)≤(n : ℝ) := Nat.cast_nonneg n
      have hn1 : (n : ℝ)≤(n : ℝ)+1 := by linarith
      have hu := hl.union_right hr
        (show IsGreatest (Icc (0 : ℝ) (n : ℝ)) (n : ℝ) from
          ⟨⟨hn0,le_refl _⟩,fun x hx => hx.2⟩)
        (show IsLeast (Icc (n : ℝ) ((n : ℝ)+1)) (n : ℝ) from
          ⟨⟨le_refl _,hn1⟩,fun x hx => hx.1⟩)
      rw [Icc_union_Icc_eq_Icc hn0 hn1] at hu
      simpa only [Nat.cast_add,Nat.cast_one] using hu

/-- Every whole real-height fibre of the genuine glued map is weakly ordered
through every closed child seam, for all admissible transverse coordinates. -/
theorem iPLCore_fibre_height_monotone {a b : ℝ}
    (ha : a∈Icc (-3/7 : ℝ) (3/7)) (hb : b∈Icc (-3/7 : ℝ) (3/7)) :
    MonotoneOn (fun t : ℝ => iPLClosedStripSystem.gluedAmbient (stripPoint a b t) 2)
      (Icc (0 : ℝ) 49) := by
  apply monotoneOn_unit_interval_chain _ 49
  intro j hj s hs t ht hst
  let k : Fin 49 := ⟨j,hj⟩
  have hs' : stripPoint a b s∈parameterStrip k := ⟨ha,hb,hs⟩
  have ht' : stripPoint a b t∈parameterStrip k := ⟨ha,hb,ht⟩
  change iPLClosedStripSystem.gluedAmbient (stripPoint a b s) 2≤
    iPLClosedStripSystem.gluedAmbient (stripPoint a b t) 2
  rw [iPLClosedStripSystem.gluedAmbient_apply _ (parameterStrip_subset_cylinder k hs'),
    iPLClosedStripSystem.gluedAmbient_apply _ (parameterStrip_subset_cylinder k ht'),
    iPLClosedStripSystem.gluedMap_apply k _ hs',iPLClosedStripSystem.gluedMap_apply k _ ht']
  exact iPLStripMap_height_mono k rfl rfl hst

/-- Actual weak height monotonicity on the full physical cylinder chart,
including arbitrary different source child intervals and their seams. -/
theorem iPLCoreHomeomorph_height_mono {x y : parameterCylinder}
    (h0 : (x : UnitSpace) 0=(y : UnitSpace) 0)
    (h1 : (x : UnitSpace) 1=(y : UnitSpace) 1)
    (h2 : (x : UnitSpace) 2≤(y : UnitSpace) 2) :
    (iPLCoreHomeomorph x : UnitSpace) 2≤(iPLCoreHomeomorph y : UnitSpace) 2 := by
  have h := iPLCore_fibre_height_monotone x.property.1 x.property.2.1 x.property.2.2 y.property.2.2 h2
  have hx : stripPoint ((x : UnitSpace) 0) ((x : UnitSpace) 1) ((x : UnitSpace) 2)=(x : UnitSpace) := by
    ext k
    fin_cases k <;> rfl
  have hy : stripPoint ((x : UnitSpace) 0) ((x : UnitSpace) 1) ((y : UnitSpace) 2)=(y : UnitSpace) := by
    ext k
    fin_cases k
    · exact h0
    · exact h1
    · rfl
  change iPLClosedStripSystem.gluedAmbient
    (stripPoint ((x : UnitSpace) 0) ((x : UnitSpace) 1) ((x : UnitSpace) 2)) 2≤
    iPLClosedStripSystem.gluedAmbient
      (stripPoint ((x : UnitSpace) 0) ((x : UnitSpace) 1) ((y : UnitSpace) 2)) 2 at h
  rw [hx,hy,iPLClosedStripSystem.gluedAmbient_apply _ x.property,
    iPLClosedStripSystem.gluedAmbient_apply _ y.property] at h
  exact h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.monotoneOn_unit_interval_chain
#print axioms RicciVerification.Grushin.Wu.iPLCore_fibre_height_monotone
#print axioms RicciVerification.Grushin.Wu.iPLCoreHomeomorph_height_mono
