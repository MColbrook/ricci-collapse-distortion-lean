module

public import RicciVerification.GrushinLBlockBilipschitz

/-! Source involutions and all four marked boundary edges of the explicit L bend.
The map intertwines reflection across z=7/2 and reflection across y+z=7/2,
and maps each whole straight marked edge onto the printed bent edge. These
are finite boundary maps, not an assumed tube-annulus extension. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

/-- The actual I-block source reflection. -/
def iBlockReflection (q : ThreeSpace) : ThreeSpace := WithLp.toLp 2 ![q 0,q 1,7-q 2]

/-- The actual L-block source reflection. -/
def lBlockReflection (q : ThreeSpace) : ThreeSpace :=
  WithLp.toLp 2 ![q 0,7/2-q 2,7/2-q 1]

theorem bend_reflection (a s : ℝ) :
    bendY a (7-s)=7/2-bendZ a s ∧ bendZ a (7-s)=7/2-bendY a s := by
  by_cases hs : s≤7/2
  · have hm0 : max (s-7/2) 0=0 := max_eq_right (by linarith)
    have hm1 : max (7-s-7/2) 0=7-s-7/2 := max_eq_left (by linarith)
    have hn0 : min s (7/2)=s := min_eq_left hs
    have hn1 : min (7-s) (7/2)=7/2 := min_eq_right (by linarith)
    simp only [bendY,bendZ,hm0,hm1,hn0,hn1,mul_zero,zero_mul,add_zero]
    constructor <;> ring
  · have hm0 : max (s-7/2) 0=s-7/2 := max_eq_left (by linarith)
    have hm1 : max (7-s-7/2) 0=0 := max_eq_right (by linarith)
    have hn0 : min s (7/2)=7/2 := min_eq_right (by linarith)
    have hn1 : min (7-s) (7/2)=7-s := min_eq_left (by linarith)
    simp only [bendY,bendZ,hm0,hm1,hn0,hn1,mul_zero,zero_mul,add_zero]
    constructor <;> ring

theorem lBend_reflection (q : ThreeSpace) :
    lBend (iBlockReflection q)=lBlockReflection (lBend q) := by
  have h := bend_reflection (q 1) (q 2)
  ext j
  fin_cases j
  · rfl
  · exact h.1
  · exact h.2

/-- A whole straight boundary edge in the literal I block. -/
def straightBoundaryEdge (x a : ℝ) : Set ThreeSpace :=
  {q | q 0=x ∧ q 1=a ∧ q 2∈Icc (0 : ℝ) 7}

/-- Its actual two-segment bent edge, including the source corner. -/
def bentBoundaryEdge (x a : ℝ) : Set ThreeSpace :=
  {q | q 0=x ∧ q 1=a ∧ q 2∈Icc (0 : ℝ) (7/2-a)} ∪
    {q | q 0=x ∧ q 2=7/2-a ∧ q 1∈Icc a (7/2)}

/-- The entire marked edge is mapped exactly onto its corresponding source
bent edge. Specializing x,a to ±3 gives all four printed L edges e1,...,e4. -/
theorem lBend_image_boundaryEdge {x a : ℝ} (hx : x∈Icc (-3 : ℝ) 3)
    (ha : a∈Icc (-3 : ℝ) 3) :
    lBend '' straightBoundaryEdge x a=bentBoundaryEdge x a := by
  have hd : 0<7/2-a := by linarith [ha.2]
  ext q
  constructor
  · rintro ⟨p,⟨hp0,hp1,hp2⟩,rfl⟩
    change ((p 0=x ∧ bendY (p 1) (p 2)=a ∧ bendZ (p 1) (p 2)∈Icc (0 : ℝ) (7/2-a)) ∨
      (p 0=x ∧ bendZ (p 1) (p 2)=7/2-a ∧ bendY (p 1) (p 2)∈Icc a (7/2)))
    rw [hp1]
    by_cases hs : p 2≤7/2
    · have hY : bendY a (p 2)=a := by simp [bendY,max_eq_right (by linarith : p 2-7/2≤0)]
      have hZ : bendZ a (p 2)=(2/7)*(p 2)*(7/2-a) := by rw [bendZ,min_eq_left hs]
      left
      rw [hY,hZ]
      exact ⟨hp0,rfl,mul_nonneg (mul_nonneg (by norm_num) hp2.1) hd.le,by nlinarith [mul_nonneg (by linarith : 0≤7/2-p 2) hd.le]⟩
    · have hY : bendY a (p 2)=a+(2/7)*(p 2-7/2)*(7/2-a) := by
        rw [bendY,max_eq_left (by linarith)]
      have hZ : bendZ a (p 2)=7/2-a := by rw [bendZ,min_eq_right (by linarith)]; ring
      right
      rw [hY,hZ]
      exact ⟨hp0,rfl,by nlinarith [mul_nonneg (by linarith : 0≤p 2-7/2) hd.le],
        by nlinarith [mul_nonneg (by linarith [hp2.2] : 0≤7-p 2) hd.le]⟩
  · intro hq
    have hqL : q∈lBlock := by
      rcases hq with ⟨hq0,hq1,hq2⟩ | ⟨hq0,hq2,hq1⟩
      · left
        refine ⟨?_,?_,hq2.1,?_⟩
        · simpa only [hq0] using hx
        · simpa only [hq1] using ha
        · linarith [hq2.2,ha.1]
      · right
        refine ⟨?_,⟨?_,hq1.2⟩,?_,?_⟩
        · simpa only [hq0] using hx
        · linarith [hq1.1,ha.1]
        · linarith [ha.2]
        · linarith [ha.1]
    have hqa : unbendA (q 1) (q 2)=a := by
      rcases hq with ⟨_,hq1,hq2⟩ | ⟨_,hq2,hq1⟩
      · rw [unbendA,hq1,min_eq_left (by linarith [hq2.2])]
      · rw [unbendA,hq2,min_eq_right (by linarith [hq1.1])]
        ring
    have hqx : q 0=x := by rcases hq with hq | hq <;> exact hq.1
    have hs := unbend_mem_rectangle (lBlock_mem_rectangle hqL)
    refine ⟨lUnbend q,?_,lBend_lUnbend hqL⟩
    change q 0=x ∧ unbendA (q 1) (q 2)=a ∧ unbendS (q 1) (q 2)∈Icc (0 : ℝ) 7
    exact ⟨hqx,hqa,hs.2.2⟩

theorem lBend_four_marked_edges :
    lBend '' straightBoundaryEdge 3 3=bentBoundaryEdge 3 3 ∧
    lBend '' straightBoundaryEdge (-3) 3=bentBoundaryEdge (-3) 3 ∧
    lBend '' straightBoundaryEdge (-3) (-3)=bentBoundaryEdge (-3) (-3) ∧
    lBend '' straightBoundaryEdge 3 (-3)=bentBoundaryEdge 3 (-3) := by
  exact ⟨lBend_image_boundaryEdge (by norm_num) (by norm_num),
    lBend_image_boundaryEdge (by norm_num) (by norm_num),
    lBend_image_boundaryEdge (by norm_num) (by norm_num),
    lBend_image_boundaryEdge (by norm_num) (by norm_num)⟩

end RicciVerification.Grushin.Wu
end
