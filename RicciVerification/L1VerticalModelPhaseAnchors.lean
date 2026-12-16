module

public import RicciVerification.L1GraphPhaseLocalization
public import RicciVerification.L1AffineBoundaryLocalization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual vertical-model phase anchors.
Author: primary Codex AI. Owned affine crossing localization and phase
stability, integer-column graph localization, actual word and slice formulas
retain their separately recorded authorship. Canonical absolute sums, casts,
finite cases and proof-producing ordered-ring APIs retain pinned Lean/Mathlib
Apache 2.0 notices. No native trust is used.
For a vertical model of horizontal L1 mass one and |alpha_1|>=1/4, original
regularity and ONE finite disagreement set derive opposite actual cut phases
at root.x1 plus or minus (4H+16)R, in EVERY column meeting ball(root,HR).
Both pivot signs are retained. Entire columns lie in radius(6H+16)R; one
additional R pays the true phase-stability balls. The original cut and its
horizon R<=N are preserved. This supplies the anchors for graph disagreement
localization, not a presumed profile or completed corona bound. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1VerticalModelPhaseAnchors
noncomputable section
open Lattice L1Perimeter L1AffineBoundaryLocalization L1GraphPhaseLocalization
attribute [local instance] Classical.propDecidable

def columnPoint (p : Point 2) (t : ℤ) : Point 2 := slicePoint (sliceBase p) (p.y 1) t
def lowAnchor (a : Point 2) (H R : ℕ) : ℤ := a.x 1-((4*H+16)*R : ℕ)
def highAnchor (a : Point 2) (H R : ℕ) : ℤ := a.x 1+((4*H+16)*R : ℕ)
def verticalRest (alpha beta : Fin 2 → ℝ) (a p : Point 2) : ℝ :=
  alpha 0*((p.x 0 : ℝ)-(a.x 0 : ℝ))+
    beta 0*((p.y 0 : ℝ)-(a.y 0 : ℝ))+beta 1*((p.y 1 : ℝ)-(a.y 1 : ℝ))

theorem vertical_column_value (alpha beta : Fin 2 → ℝ) (d : ℝ)
    (a p : Point 2) (t : ℤ) :
    symmetricAffineValue alpha beta 0 d (columnPoint p t)=
      symmetricAffineValue alpha beta 0 d a+verticalRest alpha beta a p+
        alpha 1*((t : ℝ)-(a.x 1 : ℝ)) := by
  simp only [symmetricAffineValue,columnPoint,slicePoint,sliceBase,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,zero_mul,add_zero]
  unfold verticalRest
  ring

theorem relative_horizontal_bounds (a p : Point 2) (H R : ℕ)
    (hp : p∈leftWordBall a (H*R)) (j : Fin 2) :
    |(p.x j : ℝ)-(a.x j : ℝ)|≤(H : ℝ)*(R : ℝ) ∧
      |(p.y j : ℝ)-(a.y j : ℝ)|≤(H : ℝ)*(R : ℝ) := by
  have hb := wordBall_coordinate_bounds ((mem_leftWordBall a p).mp hp)
  have hx : |(a⁻¹*p).x j|≤((H*R : ℕ) : ℤ) := hb.1 j
  have hy : |(a⁻¹*p).y j|≤((H*R : ℕ) : ℤ) := hb.2.1 j
  have hxr : |((a⁻¹*p).x j : ℝ)|≤((H*R : ℕ) : ℝ) := by exact_mod_cast hx
  have hyr : |((a⁻¹*p).y j : ℝ)|≤((H*R : ℕ) : ℝ) := by exact_mod_cast hy
  simp only [mul_x,mul_y,inv_x,inv_y,Int.cast_add,Int.cast_neg,Nat.cast_mul] at hxr hyr
  constructor
  · simpa only [sub_eq_add_neg,add_comm] using hxr
  · simpa only [sub_eq_add_neg,add_comm] using hyr

theorem vertical_rest_bound (alpha beta : Fin 2 → ℝ)
    (hmass : (∑j : Fin 2,|alpha j|)+(∑j : Fin 2,|beta j|)=1)
    (a p : Point 2) (H R : ℕ) (hp : p∈leftWordBall a (H*R)) :
    |verticalRest alpha beta a p|≤(H : ℝ)*(R : ℝ) := by
  have hb (u v : ℝ) (hv : |v|≤(H : ℝ)*(R : ℝ)) :
      |u*v|≤|u| *((H : ℝ)*(R : ℝ)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have h0 := relative_horizontal_bounds a p H R hp 0
  have h1 := relative_horizontal_bounds a p H R hp 1
  have hm : |alpha 0|+|beta 0|+|beta 1|≤1 := by
    simp only [Fin.sum_univ_two] at hmass
    linarith only [hmass,abs_nonneg (alpha 1)]
  have hmul := mul_le_mul_of_nonneg_right hm (by positivity : 0≤(H : ℝ)*(R : ℝ))
  unfold verticalRest
  calc
    _≤|alpha 0*((p.x 0 : ℝ)-(a.x 0 : ℝ))|+
        |beta 0*((p.y 0 : ℝ)-(a.y 0 : ℝ))|+|beta 1*((p.y 1 : ℝ)-(a.y 1 : ℝ))| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _≤|alpha 0| *((H : ℝ)*(R : ℝ))+|beta 0| *((H : ℝ)*(R : ℝ))+
        |beta 1| *((H : ℝ)*(R : ℝ)) :=
      add_le_add (add_le_add (hb _ _ h0.1) (hb _ _ h0.2)) (hb _ _ h1.2)
    _≤(H : ℝ)*(R : ℝ) := by nlinarith only [hmul]

theorem column_bounds (a p : Point 2) (H R : ℕ) (hp : p∈leftWordBall a (H*R)) :
    lowAnchor a H R≤p.x 1 ∧ p.x 1≤highAnchor a H R ∧
      ∀t : ℤ,lowAnchor a H R≤t → t≤highAnchor a H R →
        columnPoint p t∈leftWordBall a ((6*H+16)*R) := by
  have hx := (wordBall_coordinate_bounds ((mem_leftWordBall a p).mp hp)).1 (1 : Fin 2)
  simp only [mul_x,inv_x] at hx
  have hx' : |p.x 1-a.x 1|≤((H*R : ℕ) : ℤ) := by
    simpa only [sub_eq_add_neg,add_comm] using hx
  have hxle := abs_le.mp hx'
  have hcast : (((4*H+16)*R : ℕ) : ℤ)=(4*(H : ℤ)+16)*(R : ℤ) := by push_cast;ring
  have hcast' : ((H*R : ℕ) : ℤ)=(H : ℤ)*(R : ℤ) := by push_cast;ring
  have hl : lowAnchor a H R≤p.x 1 := by
    unfold lowAnchor
    rw [hcast]
    rw [hcast'] at hxle
    nlinarith [show (0 : ℤ)≤H by positivity,show (0 : ℤ)≤R by positivity]
  have hh : p.x 1≤highAnchor a H R := by
    unfold highAnchor
    rw [hcast]
    rw [hcast'] at hxle
    nlinarith [show (0 : ℤ)≤H by positivity,show (0 : ℤ)≤R by positivity]
  refine ⟨hl,hh,?_⟩
  intro t hlt hth
  have hdist : |(t : ℝ)-(p.x 1 : ℝ)|≤(((5*H+16)*R : ℕ) : ℝ) := by
    have htz : |t-p.x 1|≤(((5*H+16)*R : ℕ) : ℤ) := by
      rw [abs_le]
      unfold lowAnchor at hlt
      unfold highAnchor at hth
      push_cast at hlt hth ⊢
      rw [hcast'] at hxle
      constructor <;> nlinarith only [hlt,hth,hxle.1,hxle.2]
    exact_mod_cast htz
  have hf : columnPoint p t∈leftWordBall p ((5*H+16)*R) :=
    same_fiber_word_ball p (columnPoint p t)
      (by simpa only [columnPoint] using (sliceBase_slicePoint (sliceBase p) (p.y 1) t).symm) rfl _ hdist
  apply (mem_leftWordBall a _).mpr
  have h := mul_mem_wordBall ((mem_leftWordBall a p).mp hp) ((mem_leftWordBall p _).mp hf)
  simpa only [mul_assoc,mul_inv_cancel_left,show H*R+(5*H+16)*R=(6*H+16)*R by ring] using h

theorem vertical_anchor_margins (alpha beta : Fin 2 → ℝ) (d : ℝ)
    (hmass : (∑j : Fin 2,|alpha j|)+(∑j : Fin 2,|beta j|)=1)
    (hpivot : (1/4 : ℝ)≤|alpha 1|) (a p : Point 2) (H R : ℕ)
    (hp : p∈leftWordBall a (H*R))
    (hbase : |symmetricAffineValue alpha beta 0 d a|≤2*(R : ℝ)) :
    (0<alpha 1 →
      symmetricAffineValue alpha beta 0 d (columnPoint p (lowAnchor a H R))≤ -2*(R : ℝ) ∧
      2*(R : ℝ)≤symmetricAffineValue alpha beta 0 d (columnPoint p (highAnchor a H R))) ∧
    (alpha 1<0 →
      2*(R : ℝ)≤symmetricAffineValue alpha beta 0 d (columnPoint p (lowAnchor a H R)) ∧
      symmetricAffineValue alpha beta 0 d (columnPoint p (highAnchor a H R))≤ -2*(R : ℝ)) := by
  have hb := abs_le.mp hbase
  have hrst := abs_le.mp (vertical_rest_bound alpha beta hmass a p H R hp)
  have hlo := vertical_column_value alpha beta d a p (lowAnchor a H R)
  have hhi := vertical_column_value alpha beta d a p (highAnchor a H R)
  simp only [lowAnchor,highAnchor,Int.cast_add,Int.cast_sub,Int.cast_natCast] at hlo hhi ⊢
  push_cast at hlo hhi ⊢
  have hL : 0≤((4*H+16 : ℕ) : ℝ)*(R : ℝ) := by positivity
  constructor
  · intro hpos
    have h := mul_le_mul_of_nonneg_right (by simpa only [abs_of_pos hpos] using hpivot) hL
    push_cast at h
    constructor <;> nlinarith only [h,hb.1,hb.2,hrst.1,hrst.2,hlo,hhi]
  · intro hneg
    have h := mul_le_mul_of_nonneg_right (by simpa only [abs_of_neg hneg] using hpivot) hL
    push_cast at h
    constructor <;> nlinarith only [h,hb.1,hb.2,hrst.1,hrst.2,hlo,hhi]

/-- Original regularity and ONE finite error derive BOTH actual anchor phases. -/
theorem regular_model_anchors
    {A T : Finset (Point 2)} {B N R : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2) (step : Letter 2)
    (ha : a∈A) (hout : a*step.value∉A) (hR : 1≤R) (hRN : R≤N)
    (alpha beta : Fin 2 → ℝ) (d : ℝ)
    (hmass : (∑j : Fin 2,|alpha j|)+(∑j : Fin 2,|beta j|)=1)
    (hpivot : (1/4 : ℝ)≤|alpha 1|) (H : ℕ)
    (hT : leftWordBall a ((6*H+17)*R)⊆T)
    (hsmall : B^6*(affineDisagreement A T alpha beta 0 d).card<R^6)
    (p : Point 2) (hp : p∈leftWordBall a (H*R)) :
    lowAnchor a H R≤p.x 1 ∧ p.x 1≤highAnchor a H R ∧
      (columnPoint p (lowAnchor a H R)∈A ↔ alpha 1<0) ∧
      (columnPoint p (highAnchor a H R)∈A ↔ 0<alpha 1) ∧
      ∀t : ℤ,lowAnchor a H R≤t → t≤highAnchor a H R →
        columnPoint p t∈leftWordBall a ((6*H+16)*R) := by
  have hRP : (0 : ℝ)<R := by exact_mod_cast hR
  have hcontain : leftWordBall a (R+1)⊆T := by
    intro x hx
    apply hT
    exact (mem_leftWordBall a x).mpr
      (wordBall_mono (by nlinarith : R+1≤(6*H+17)*R) ((mem_leftWordBall a x).mp hx))
  have hres := sourceRegularThrough_affine_crossing_localization hreg a step ha hout hR hRN
    alpha beta 0 d hcontain hsmall
  rw [affineWordVariation_central_zero,hmass,mul_one] at hres
  have hbase : |symmetricAffineValue alpha beta 0 d a|≤2*(R : ℝ) := by
    push_cast at hres
    linarith [show (1 : ℝ)≤R by exact_mod_cast hR]
  obtain ⟨hl,hh,hcol⟩ := column_bounds a p H R hp
  have hmargin := vertical_anchor_margins alpha beta d hmass hpivot a p H R hp hbase
  have hlocal (t : ℤ) (htl : lowAnchor a H R≤t) (hth : t≤highAnchor a H R)
      (hfar : 2*(R : ℝ)≤|symmetricAffineValue alpha beta 0 d (columnPoint p t)|) :
      columnPoint p t∈A ↔ 0<symmetricAffineValue alpha beta 0 d (columnPoint p t) := by
    apply sourceRegularThrough_affine_phase_agreement hreg _ hR hRN alpha beta 0 d ?_ ?_ hsmall
    · intro x hx
      apply hT
      have h := mul_mem_wordBall ((mem_leftWordBall a _).mp (hcol t htl hth))
        ((mem_leftWordBall (columnPoint p t) x).mp hx)
      apply (mem_leftWordBall a x).mpr
      simpa only [mul_assoc,mul_inv_cancel_left,
        show (6*H+16)*R+R=(6*H+17)*R by ring] using h
    · rw [affineWordVariation_central_zero,hmass,mul_one]
      linarith only [hfar,hRP]
  have hne : alpha 1≠0 := by intro hz;rw [hz,abs_zero] at hpivot;norm_num at hpivot
  by_cases hpos : 0<alpha 1
  · have hm := hmargin.1 hpos
    have hlf : 2*(R : ℝ)≤|symmetricAffineValue alpha beta 0 d (columnPoint p (lowAnchor a H R))| :=
      (by rw [abs_of_neg (by linarith only [hm.1,hRP])];linarith only [hm.1])
    have hhf : 2*(R : ℝ)≤|symmetricAffineValue alpha beta 0 d (columnPoint p (highAnchor a H R))| :=
      (by rw [abs_of_pos (by linarith only [hm.2,hRP])];exact hm.2)
    have hal := hlocal _ le_rfl (hl.trans hh) hlf
    have hah := hlocal _ (hl.trans hh) le_rfl hhf
    refine ⟨hl,hh,?_,?_,hcol⟩
    · have hnot : columnPoint p (lowAnchor a H R)∉A := fun h => by
        have hv := hal.mp h
        linarith only [hv,hm.1,hRP]
      exact iff_of_false hnot (not_lt_of_ge hpos.le)
    · exact iff_of_true (hah.mpr (by linarith only [hm.2,hRP])) hpos
  · have hneg : alpha 1<0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
    have hm := hmargin.2 hneg
    have hlf : 2*(R : ℝ)≤|symmetricAffineValue alpha beta 0 d (columnPoint p (lowAnchor a H R))| :=
      (by rw [abs_of_pos (by linarith only [hm.1,hRP])];exact hm.1)
    have hhf : 2*(R : ℝ)≤|symmetricAffineValue alpha beta 0 d (columnPoint p (highAnchor a H R))| :=
      (by rw [abs_of_neg (by linarith only [hm.2,hRP])];linarith only [hm.2])
    have hal := hlocal _ le_rfl (hl.trans hh) hlf
    have hah := hlocal _ (hl.trans hh) le_rfl hhf
    refine ⟨hl,hh,?_,?_,hcol⟩
    · exact iff_of_true (hal.mpr (by linarith only [hm.1,hRP])) hneg
    · have hnot : columnPoint p (highAnchor a H R)∉A := fun h => by
        have hv := hah.mp h
        linarith only [hv,hm.2,hRP]
      exact iff_of_false hnot hpos

end
end RicciVerification.L1VerticalModelPhaseAnchors

#print axioms RicciVerification.L1VerticalModelPhaseAnchors.columnPoint
#print axioms RicciVerification.L1VerticalModelPhaseAnchors.lowAnchor
#print axioms RicciVerification.L1VerticalModelPhaseAnchors.highAnchor
#print axioms RicciVerification.L1VerticalModelPhaseAnchors.verticalRest
#print axioms RicciVerification.L1VerticalModelPhaseAnchors.vertical_column_value
#print axioms RicciVerification.L1VerticalModelPhaseAnchors.relative_horizontal_bounds
#print axioms RicciVerification.L1VerticalModelPhaseAnchors.vertical_rest_bound
#print axioms RicciVerification.L1VerticalModelPhaseAnchors.column_bounds
#print axioms RicciVerification.L1VerticalModelPhaseAnchors.vertical_anchor_margins
#print axioms RicciVerification.L1VerticalModelPhaseAnchors.regular_model_anchors
