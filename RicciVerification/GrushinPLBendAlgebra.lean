module

public import RicciVerification.GrushinPLClamp

/-! Exact scalar algebra for a new continuous piecewise affine I-to-L bend.
The globally defined max/min formulas extend continuously off the block;
bijection claims are restricted to the literal printed rectangle and L.
No whole-boundary equality with the old bilinear bend is asserted. -/
@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

/-- The two new scalar bend coordinates, using no discontinuous branch. -/
def plBendY (u t : ℝ) : ℝ :=
  u+plWarp u (7/2)-plWarp u (min (7-t) (7/2))
def plBendZ (u t : ℝ) : ℝ := plWarp u (min t (7/2))

/-- A continuous inverse formula; its first coordinate is the old miter minimum. -/
def plUnbendS (y z : ℝ) : ℝ :=
  7/2+plUnwarp (unbendA y z) z-plUnwarp (unbendA y z) (7/2-y)

theorem plWarp_half {u : ℝ} (hu0 : -3≤u) (hu1 : u≤3) :
    plWarp u (7/2)=7/2-u := by
  apply plWarp_middle (by norm_num) <;> norm_num <;> assumption

theorem plUnwarp_half {u : ℝ} (hu0 : -3≤u) (hu1 : u≤3) :
    plUnwarp u (7/2-u)=7/2 := by
  rw [← plWarp_half hu0 hu1]
  exact plUnwarp_plWarp _ _

/-- The complete lower-half interval maps into the exact miter triangle. -/
theorem plWarp_half_bounds {u t : ℝ} (hu0 : -3≤u) (hu1 : u≤3)
    (ht0 : 0≤t) (ht1 : t≤7/2) : 0≤plWarp u t ∧ plWarp u t≤7/2-u := by
  have hc0 : max (-(6/7)*t) (min u ((6/7)*t))≤(6/7)*t :=
    max_le (by nlinarith) (min_le_right _ _)
  have hc1 : t+u-7/2≤max (-(6/7)*t) (min u ((6/7)*t)) := by
    apply le_trans _ (le_max_right _ _)
    exact le_min (by linarith) (by linarith)
  rw [plWarp,max_eq_left ht0]
  constructor <;> linarith

/-- Conversely the entire miter triangle has inverse height in [0,7/2]. -/
theorem plUnwarp_half_bounds {u z : ℝ} (hu0 : -3≤u) (hu1 : u≤3)
    (hz0 : 0≤z) (hz1 : z≤7/2-u) :
    0≤plUnwarp u z ∧ plUnwarp u z≤7/2 := by
  have hc0 : -(6/13)*z≤max (-(6/13)*z) (min u (6*z)) := le_max_left _ _
  have hc1 : max (-(6/13)*z) (min u (6*z))≤7/2-z :=
    max_le (by linarith) ((min_le_left _ _).trans (by linarith))
  rw [plUnwarp,max_eq_left hz0]
  constructor <;> linarith

theorem plBend_lower {u t : ℝ} (ht : t≤7/2) :
    plBendY u t=u ∧ plBendZ u t=plWarp u t := by
  rw [plBendY,plBendZ,min_eq_right (by linarith : (7/2 : ℝ)≤7-t),
    min_eq_left ht]
  constructor
  · ring
  · rfl

theorem plBend_upper {u t : ℝ} (hu0 : -3≤u) (hu1 : u≤3) (ht : 7/2≤t) :
    plBendY u t=7/2-plWarp u (7-t) ∧ plBendZ u t=7/2-u := by
  rw [plBendY,plBendZ,min_eq_left (by linarith : 7-t≤(7/2 : ℝ)),
    min_eq_right ht,plWarp_half hu0 hu1]
  constructor
  · ring
  · rfl

theorem plUnbend_lower {y z : ℝ} (hy0 : -3≤y) (hy1 : y≤3)
    (h : y+z≤7/2) : unbendA y z=y ∧ plUnbendS y z=plUnwarp y z := by
  have ha : unbendA y z=y := min_eq_left (by linarith)
  refine ⟨ha,?_⟩
  rw [plUnbendS,ha,plUnwarp_half hy0 hy1]
  ring

theorem plUnbend_upper {y z : ℝ} (hz0 : 1/2≤z) (hz1 : z≤13/2)
    (h : 7/2≤y+z) :
    unbendA y z=7/2-z ∧ plUnbendS y z=7-plUnwarp (7/2-z) (7/2-y) := by
  have ha : unbendA y z=7/2-z := min_eq_right (by linarith)
  have hg : plUnwarp (7/2-z) z=7/2 := by
    convert plUnwarp_half (show -3≤7/2-z by linarith)
      (show 7/2-z≤3 by linarith) using 1 <;> congr 1 <;> ring
  refine ⟨ha,?_⟩
  rw [plUnbendS,ha,hg]
  ring

/-- Exact image containment in both closed printed rectangles. -/
theorem plBend_mem_L {u t : ℝ} (hu0 : -3≤u) (hu1 : u≤3)
    (ht0 : 0≤t) (ht1 : t≤7) : InLRectangle (plBendY u t) (plBendZ u t) := by
  by_cases ht : t≤7/2
  · obtain ⟨hy,hz⟩ := plBend_lower ht
    obtain ⟨hf0,hf1⟩ := plWarp_half_bounds hu0 hu1 ht0 ht
    rw [hy,hz]
    exact Or.inl ⟨hu0,hu1,hf0,by linarith⟩
  · have ht' : 7/2≤t := le_of_lt (lt_of_not_ge ht)
    obtain ⟨hy,hz⟩ := plBend_upper hu0 hu1 ht'
    obtain ⟨hf0,hf1⟩ := plWarp_half_bounds hu0 hu1
      (show 0≤7-t by linarith) (show 7-t≤7/2 by linarith)
    rw [hy,hz]
    exact Or.inr ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- The actual new inverse has both required original coordinate bounds. -/
theorem plUnbend_mem_rectangle {y z : ℝ} (h : InLRectangle y z) :
    -3≤unbendA y z ∧ unbendA y z≤3 ∧ 0≤plUnbendS y z ∧ plUnbendS y z≤7 := by
  obtain ⟨ha0,ha1,_⟩ := unbendA_bounds h
  have hb : -3≤y ∧ y≤7/2 ∧ 0≤z ∧ z≤13/2 := by
    rcases h with ⟨hy0,hy1,hz0,hz1⟩ | ⟨hy0,hy1,hz0,hz1⟩
    · exact ⟨hy0,by linarith,hz0,hz1⟩
    · exact ⟨hy0,hy1,by linarith,hz1⟩
  refine ⟨ha0,ha1,?_⟩
  by_cases ht : y+z≤7/2
  · have hy1 : y≤3 := by
      rcases h with h | h
      · exact h.2.1
      · linarith [h.2.2.1]
    obtain ⟨ha,hs⟩ := plUnbend_lower hb.1 hy1 ht
    obtain ⟨h0,h1⟩ := plUnwarp_half_bounds hb.1 hy1 hb.2.2.1 (by linarith)
    rw [hs]
    exact ⟨h0,by linarith⟩
  · have ht' : 7/2≤y+z := le_of_lt (lt_of_not_ge ht)
    have hz0 : 1/2≤z := by
      rcases h with h | h
      · linarith [h.2.1]
      · exact h.2.2.1
    obtain ⟨ha,hs⟩ := plUnbend_upper hz0 hb.2.2.2 ht'
    obtain ⟨h0,h1⟩ := plUnwarp_half_bounds (show -3≤7/2-z by linarith [hb.2.2.2])
      (show 7/2-z≤3 by linarith) (show 0≤7/2-y by linarith [hb.2.1])
      (show 7/2-y≤7/2-(7/2-z) by linarith)
    rw [hs]
    constructor <;> linarith

/-- Both original rectangle coordinates are recovered on the entire block. -/
theorem plUnbend_plBend {u t : ℝ} (hu0 : -3≤u) (hu1 : u≤3)
    (ht0 : 0≤t) (ht1 : t≤7) :
    unbendA (plBendY u t) (plBendZ u t)=u ∧
      plUnbendS (plBendY u t) (plBendZ u t)=t := by
  by_cases ht : t≤7/2
  · obtain ⟨hy,hz⟩ := plBend_lower ht
    obtain ⟨hf0,hf1⟩ := plWarp_half_bounds hu0 hu1 ht0 ht
    rw [hy,hz]
    obtain ⟨ha,hs⟩ := plUnbend_lower hu0 hu1 (show u+plWarp u t≤7/2 by linarith)
    exact ⟨ha,by rw [hs,plUnwarp_plWarp]⟩
  · obtain ⟨hy,hz⟩ := plBend_upper hu0 hu1 (show 7/2≤t by linarith)
    obtain ⟨hf0,hf1⟩ := plWarp_half_bounds hu0 hu1
      (show 0≤7-t by linarith) (show 7-t≤7/2 by linarith)
    rw [hy,hz]
    obtain ⟨ha,hs⟩ := plUnbend_upper (show 1/2≤7/2-u by linarith)
      (show 7/2-u≤13/2 by linarith)
      (show 7/2≤(7/2-plWarp u (7-t))+(7/2-u) by linarith)
    have hA : unbendA (7/2-plWarp u (7-t)) (7/2-u)=u := by rw [ha]; ring
    refine ⟨hA,?_⟩
    rw [hs]
    simp only [show (7/2 : ℝ)-(7/2-u)=u by ring,
      show (7/2 : ℝ)-(7/2-plWarp u (7-t))=plWarp u (7-t) by ring,
      plUnwarp_plWarp]
    ring

/-- Both actual L coordinates are recovered; surjectivity is not assumed. -/
theorem plBend_plUnbend {y z : ℝ} (h : InLRectangle y z) :
    plBendY (unbendA y z) (plUnbendS y z)=y ∧
      plBendZ (unbendA y z) (plUnbendS y z)=z := by
  obtain ⟨ha0,ha1,hs0,hs1⟩ := plUnbend_mem_rectangle h
  by_cases ht : y+z≤7/2
  · have hy1 : y≤3 := by
      rcases h with h | h
      · exact h.2.1
      · linarith [h.2.2.1]
    have hb : -3≤y ∧ 0≤z := by
      rcases h with h | h <;> exact ⟨h.1,by linarith [h.2.2.1]⟩
    obtain ⟨ha,hs⟩ := plUnbend_lower hb.1 hy1 ht
    obtain ⟨hg0,hg1⟩ := plUnwarp_half_bounds hb.1 hy1 hb.2 (by linarith)
    rw [ha,hs]
    obtain ⟨hy,hz⟩ := plBend_lower hg1
    exact ⟨hy,by rw [hz,plWarp_plUnwarp]⟩
  · have hb : 1/2≤z ∧ z≤13/2 ∧ y≤7/2 := by
      rcases h with h | h
      · exact ⟨by linarith [h.2.1],h.2.2.2,by linarith [h.2.1]⟩
      · exact ⟨h.2.2.1,h.2.2.2,h.2.1⟩
    obtain ⟨ha,hs⟩ := plUnbend_upper hb.1 hb.2.1 (show 7/2≤y+z by linarith)
    obtain ⟨hg0,hg1⟩ := plUnwarp_half_bounds (show -3≤7/2-z by linarith [hb.2.1])
      (show 7/2-z≤3 by linarith [hb.1]) (show 0≤7/2-y by linarith [hb.2.2])
      (show 7/2-y≤7/2-(7/2-z) by linarith)
    rw [ha,hs]
    obtain ⟨hy,hz⟩ := plBend_upper (show -3≤7/2-z by linarith [hb.2.1])
      (show 7/2-z≤3 by linarith [hb.1])
      (show 7/2≤7-plUnwarp (7/2-z) (7/2-y) by linarith)
    rw [hy,hz]
    simp only [show (7 : ℝ)-(7-plUnwarp (7/2-z) (7/2-y))=
      plUnwarp (7/2-z) (7/2-y) by ring,plWarp_plUnwarp]
    constructor <;> ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.plWarp_half
#print axioms RicciVerification.Grushin.Wu.plUnwarp_half
#print axioms RicciVerification.Grushin.Wu.plWarp_half_bounds
#print axioms RicciVerification.Grushin.Wu.plUnwarp_half_bounds
#print axioms RicciVerification.Grushin.Wu.plBend_lower
#print axioms RicciVerification.Grushin.Wu.plBend_upper
#print axioms RicciVerification.Grushin.Wu.plUnbend_lower
#print axioms RicciVerification.Grushin.Wu.plUnbend_upper
#print axioms RicciVerification.Grushin.Wu.plBend_mem_L
#print axioms RicciVerification.Grushin.Wu.plUnbend_mem_rectangle
#print axioms RicciVerification.Grushin.Wu.plUnbend_plBend
#print axioms RicciVerification.Grushin.Wu.plBend_plUnbend