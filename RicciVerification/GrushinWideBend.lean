module

public import RicciVerification.GrushinChildBlocks
public import RicciVerification.GrushinLBlockMap

/-! Explicit bend coordinates for wider physical tube collars.
The width parameter remains strictly below the miter height7/2, so the
same literal bend and inverse remain genuine mutual inverses. This supplies
actual enlarged local coordinates, without asserting a complement extension. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

def WideLRectangle (R y z : ℝ) : Prop :=
  (-R≤y ∧ y≤R ∧ 0≤z ∧ z≤7/2+R) ∨
    (-R≤y ∧ y≤7/2 ∧ 7/2-R≤z ∧ z≤7/2+R)

theorem wide_unbendA_bounds {R y z : ℝ} (h : WideLRectangle R y z) :
    -R≤unbendA y z ∧ unbendA y z≤R ∧ 7/2-R≤7/2-unbendA y z := by
  rcases h with ⟨hy0,hy1,hz0,hz1⟩ | ⟨hy0,hy1,hz0,hz1⟩
  · have hlo : -R≤min y (7/2-z) := le_min hy0 (by linarith)
    have hhi : min y (7/2-z)≤R := (min_le_left _ _).trans hy1
    exact ⟨hlo,hhi,by change (7/2-R : ℝ)≤7/2-min y (7/2-z); linarith⟩
  · have hlo : -R≤min y (7/2-z) := le_min hy0 (by linarith)
    have hhi : min y (7/2-z)≤R := (min_le_right _ _).trans (by linarith)
    exact ⟨hlo,hhi,by change (7/2-R : ℝ)≤7/2-min y (7/2-z); linarith⟩

/-- The explicit bend takes the whole source rectangle into the printed L. -/
theorem wide_bend_mem_L {R a s : ℝ} (hR : R<7/2) (ha0 : -R≤a) (ha1 : a≤R)
    (hs0 : 0≤s) (hs1 : s≤7) : WideLRectangle R (bendY a s) (bendZ a s) := by
  have hd : 0<7/2-a := by linarith
  by_cases hs : s≤7/2
  · rw [bendY,bendZ,max_eq_right (by linarith),min_eq_left hs]
    simp only [mul_zero,zero_mul,add_zero]
    left
    refine ⟨ha0,ha1,by positivity,?_⟩
    nlinarith [mul_nonneg (by linarith : 0≤7/2-s) hd.le]
  · have hs' : 7/2≤s := le_of_lt (lt_of_not_ge hs)
    rw [bendY,bendZ,max_eq_left (by linarith),min_eq_right hs']
    right
    refine ⟨?_,?_,?_,?_⟩
    · nlinarith [mul_nonneg (by linarith : 0≤s-7/2) hd.le]
    · nlinarith [mul_nonneg (by linarith : 0≤7-s) hd.le]
    · nlinarith
    · nlinarith

/-- Both original rectangle coordinates are recovered exactly. -/
theorem wide_unbend_bend {R a s : ℝ} (hR : R<7/2) (ha0 : -R≤a) (ha1 : a≤R)
    (hs0 : 0≤s) (hs1 : s≤7) :
    unbendA (bendY a s) (bendZ a s)=a ∧
      unbendS (bendY a s) (bendZ a s)=s := by
  have hd : 0<7/2-a := by linarith
  by_cases hs : s≤7/2
  · have hY : bendY a s=a := by simp [bendY,max_eq_right (by linarith : s-7/2≤0)]
    have hZ : bendZ a s=(2/7)*s*(7/2-a) := by rw [bendZ,min_eq_left hs]
    have hrel : a≤7/2-(2/7)*s*(7/2-a) := by
      nlinarith [mul_nonneg (by linarith : 0≤7/2-s) hd.le]
    have hA : unbendA (bendY a s) (bendZ a s)=a := by
      rw [unbendA,hY,hZ,min_eq_left hrel]
    refine ⟨hA,?_⟩
    rw [unbendS,hA,hY,hZ,max_eq_right (by linarith)]
    apply (div_eq_iff hd.ne').2
    ring
  · have hs' : 7/2≤s := le_of_lt (lt_of_not_ge hs)
    have hY : bendY a s=a+(2/7)*(s-7/2)*(7/2-a) := by
      rw [bendY,max_eq_left (by linarith)]
    have hZ : bendZ a s=7/2-a := by rw [bendZ,min_eq_right hs']; ring
    have hrel : 7/2-(7/2-a)≤a+(2/7)*(s-7/2)*(7/2-a) := by
      nlinarith [mul_nonneg (by linarith : 0≤s-7/2) hd.le]
    have hA : unbendA (bendY a s) (bendZ a s)=a := by
      rw [unbendA,hY,hZ,min_eq_right hrel]
      ring
    refine ⟨hA,?_⟩
    rw [unbendS,hA,hY,hZ,max_eq_left (by nlinarith)]
    apply (div_eq_iff hd.ne').2
    ring

/-- The actual inverse lands in the whole original rectangle. -/
theorem wide_unbend_mem_rectangle {R y z : ℝ} (hR : R<7/2) (h : WideLRectangle R y z) :
    -R≤unbendA y z ∧ unbendA y z≤R ∧ 0≤unbendS y z ∧ unbendS y z≤7 := by
  obtain ⟨ha0,ha1,hd0⟩ := wide_unbendA_bounds h
  have hd : 0<7/2-unbendA y z := by linarith
  have hy : -R≤y ∧ y≤7/2 ∧ 0≤z ∧ z≤7/2+R := by
    rcases h with ⟨hy0,hy1,hz0,hz1⟩ | ⟨hy0,hy1,hz0,hz1⟩
    · exact ⟨hy0,by linarith,hz0,hz1⟩
    · exact ⟨hy0,hy1,by linarith,hz1⟩
  refine ⟨ha0,ha1,?_,?_⟩
  · exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg hy.2.2.1 (le_max_right _ _))) hd.le
  · by_cases ht : y+z≤7/2
    · have hA : unbendA y z=y := min_eq_left (by linarith)
      rw [unbendS,hA,max_eq_right (by linarith)]
      apply (div_le_iff₀ (by linarith : 0<7/2-y)).2
      nlinarith
    · have hA : unbendA y z=7/2-z := min_eq_right (by linarith)
      rw [unbendS,hA,max_eq_left (by linarith)]
      apply (div_le_iff₀ (by linarith [hd] : 0<7/2-(7/2-z))).2
      nlinarith

/-- Both actual L-block coordinates are recovered exactly by the bend. -/
theorem wide_bend_unbend {R y z : ℝ} (hR : R<7/2) (h : WideLRectangle R y z) :
    bendY (unbendA y z) (unbendS y z)=y ∧
      bendZ (unbendA y z) (unbendS y z)=z := by
  obtain ⟨ha0,ha1,hs0,hs1⟩ := wide_unbend_mem_rectangle hR h
  obtain ⟨_,_,hd0⟩ := wide_unbendA_bounds h
  have hd : 0<7/2-unbendA y z := by linarith
  have hy : -R≤y ∧ y≤7/2 ∧ 0≤z ∧ z≤7/2+R := by
    rcases h with ⟨hy0,hy1,hz0,hz1⟩ | ⟨hy0,hy1,hz0,hz1⟩
    · exact ⟨hy0,by linarith,hz0,hz1⟩
    · exact ⟨hy0,hy1,by linarith,hz1⟩
  by_cases ht : y+z≤7/2
  · have hA : unbendA y z=y := min_eq_left (by linarith)
    have hS : unbendS y z≤7/2 := by
      rw [unbendS,hA,max_eq_right (by linarith)]
      apply (div_le_iff₀ (by linarith [hd] : 0<7/2-y)).2
      nlinarith
    rw [bendY,bendZ,max_eq_right (by linarith),min_eq_left hS]
    simp only [mul_zero,zero_mul,add_zero]
    refine ⟨hA,?_⟩
    rw [unbendS,hA,max_eq_right (by linarith)]
    rw [mul_assoc,div_mul_cancel₀ _ (show 7/2-y≠0 by linarith [hd])]
    ring
  · have hA : unbendA y z=7/2-z := min_eq_right (by linarith)
    have hS : 7/2≤unbendS y z := by
      rw [unbendS,hA,max_eq_left (by linarith)]
      apply (le_div_iff₀ (by linarith [hd] : 0<7/2-(7/2-z))).2
      nlinarith
    rw [bendY,bendZ,max_eq_left (by linarith),min_eq_right hS]
    constructor
    · rw [unbendS,hA,max_eq_left (by linarith)]
      field_simp [show 7/2-(7/2-z)≠0 by linarith [hd],show z≠0 by linarith [hd]]
      ring
    · rw [hA]
      ring


def wideIBlock (R : ℝ) : Set UnitSpace :=
  {q | q 0∈Icc (-R) R ∧ q 1∈Icc (-R) R ∧ q 2∈Icc (0 : ℝ) 7}
def wideLBlock (R : ℝ) : Set UnitSpace :=
  {q | q 0∈Icc (-R) R ∧ WideLRectangle R (q 1) (q 2)}

theorem lBend_mem_wideLBlock {R : ℝ} (hR : R<7/2) {q : UnitSpace} (hq : q∈wideIBlock R) :
    lBend q∈wideLBlock R :=
  ⟨hq.1,wide_bend_mem_L hR hq.2.1.1 hq.2.1.2 hq.2.2.1 hq.2.2.2⟩

theorem lUnbend_mem_wideIBlock {R : ℝ} (hR : R<7/2) {q : UnitSpace} (hq : q∈wideLBlock R) :
    lUnbend q∈wideIBlock R := by
  obtain ⟨ha0,ha1,hs0,hs1⟩ := wide_unbend_mem_rectangle hR hq.2
  exact ⟨hq.1,⟨ha0,ha1⟩,⟨hs0,hs1⟩⟩

theorem lUnbend_lBend_wide {R : ℝ} (hR : R<7/2) {q : UnitSpace} (hq : q∈wideIBlock R) :
    lUnbend (lBend q)=q := by
  have h := wide_unbend_bend hR hq.2.1.1 hq.2.1.2 hq.2.2.1 hq.2.2.2
  ext j
  fin_cases j
  · rfl
  · exact h.1
  · exact h.2

theorem lBend_lUnbend_wide {R : ℝ} (hR : R<7/2) {q : UnitSpace} (hq : q∈wideLBlock R) :
    lBend (lUnbend q)=q := by
  have h := wide_bend_unbend hR hq.2
  ext j
  fin_cases j
  · rfl
  · exact h.1
  · exact h.2

theorem continuous_lUnbend_wide_restrict {R : ℝ} (hR : R<7/2) :
    Continuous (fun q : wideLBlock R => lUnbend q) := by
  have hA : Continuous (fun q : wideLBlock R => unbendA (q.1 1) (q.1 2)) := by
    unfold unbendA
    fun_prop
  have hS : Continuous (fun q : wideLBlock R => unbendS (q.1 1) (q.1 2)) := by
    unfold unbendS
    apply Continuous.div
    · fun_prop
    · exact continuous_const.sub hA
    · intro q
      have hd := (wide_unbendA_bounds q.property.2).2.2
      linarith
  unfold lUnbend
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro j
  fin_cases j
  · dsimp
    fun_prop
  · exact hA
  · exact hS

/-- Actual enlarged source-block homeomorphism, with exact explicit inverse. -/
def wideLBlockHomeomorph {R : ℝ} (hR : R<7/2) : wideIBlock R≃ₜwideLBlock R where
  toFun q := ⟨lBend q,lBend_mem_wideLBlock hR q.property⟩
  invFun q := ⟨lUnbend q,lUnbend_mem_wideIBlock hR q.property⟩
  left_inv q := Subtype.ext (lUnbend_lBend_wide hR q.property)
  right_inv q := Subtype.ext (lBend_lUnbend_wide hR q.property)
  continuous_toFun := (continuous_lBend.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_lUnbend_wide_restrict hR).subtype_mk _

end RicciVerification.Grushin.Wu
end
