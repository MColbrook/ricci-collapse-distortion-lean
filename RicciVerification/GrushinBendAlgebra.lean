module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Explicit quantitative geometry for the printed L block.
The map bends the rectangular coordinates a∈[-3,3],s∈[0,7] along the
source L centreline, with miter plane y+z=7/2. It is an explicit algebraic
bijection onto the exact printed union of two rectangles. This is a finite
building component; no recursive embedding is asserted. -/
@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

/-- The horizontal coordinate of the explicit source L bend. -/
def bendY (a s : ℝ) : ℝ := a+(2/7)*max (s-7/2) 0*(7/2-a)

/-- The vertical coordinate of the explicit source L bend. -/
def bendZ (a s : ℝ) : ℝ := (2/7)*min s (7/2)*(7/2-a)

/-- The exact source L cross-section, without the unchanged x coordinate. -/
def InLRectangle (y z : ℝ) : Prop :=
  (-3≤y ∧ y≤3 ∧ 0≤z ∧ z≤13/2) ∨
    (-3≤y ∧ y≤7/2 ∧ 1/2≤z ∧ z≤13/2)

def unbendA (y z : ℝ) : ℝ := min y (7/2-z)

def unbendS (y z : ℝ) : ℝ :=
  (7/2)*(z+max (y+z-7/2) 0)/(7/2-unbendA y z)

/-- The actual denominator is uniformly separated from zero on the L block. -/
theorem unbendA_bounds {y z : ℝ} (h : InLRectangle y z) :
    -3≤unbendA y z ∧ unbendA y z≤3 ∧ 1/2≤7/2-unbendA y z := by
  rcases h with ⟨hy0,hy1,hz0,hz1⟩ | ⟨hy0,hy1,hz0,hz1⟩
  · have hlo : -3≤min y (7/2-z) := le_min hy0 (by linarith)
    have hhi : min y (7/2-z)≤3 := (min_le_left _ _).trans hy1
    exact ⟨hlo,hhi,by change (1/2 : ℝ)≤7/2-min y (7/2-z); linarith⟩
  · have hlo : -3≤min y (7/2-z) := le_min hy0 (by linarith)
    have hhi : min y (7/2-z)≤3 := (min_le_right _ _).trans (by linarith)
    exact ⟨hlo,hhi,by change (1/2 : ℝ)≤7/2-min y (7/2-z); linarith⟩

/-- The explicit bend takes the whole source rectangle into the printed L. -/
theorem bend_mem_L {a s : ℝ} (ha0 : -3≤a) (ha1 : a≤3)
    (hs0 : 0≤s) (hs1 : s≤7) : InLRectangle (bendY a s) (bendZ a s) := by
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
theorem unbend_bend {a s : ℝ} (ha0 : -3≤a) (ha1 : a≤3)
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
theorem unbend_mem_rectangle {y z : ℝ} (h : InLRectangle y z) :
    -3≤unbendA y z ∧ unbendA y z≤3 ∧ 0≤unbendS y z ∧ unbendS y z≤7 := by
  obtain ⟨ha0,ha1,hd0⟩ := unbendA_bounds h
  have hd : 0<7/2-unbendA y z := by linarith
  have hy : -3≤y ∧ y≤7/2 ∧ 0≤z ∧ z≤13/2 := by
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
theorem bend_unbend {y z : ℝ} (h : InLRectangle y z) :
    bendY (unbendA y z) (unbendS y z)=y ∧
      bendZ (unbendA y z) (unbendS y z)=z := by
  obtain ⟨ha0,ha1,hs0,hs1⟩ := unbend_mem_rectangle h
  obtain ⟨_,_,hd0⟩ := unbendA_bounds h
  have hd : 0<7/2-unbendA y z := by linarith
  have hy : -3≤y ∧ y≤7/2 ∧ 0≤z ∧ z≤13/2 := by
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

end RicciVerification.Grushin.Wu
end
