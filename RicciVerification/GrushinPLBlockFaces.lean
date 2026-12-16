module

public import RicciVerification.GrushinPLBlockMap

/-! Whole endface, axis and reflection identities for the new block reference.
The old and new maps are compared on their complete entrance/exit faces
and axis only. Equality on the other boundary faces is not asserted. -/
@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

theorem plWarp_zero (t : ℝ) : plWarp 0 t=t := by
  by_cases ht : t≤0
  · exact plWarp_nonpos ht
  · simpa only [sub_zero] using plWarp_middle (u:=0) (t:=t)
      (show 0≤t by linarith) (by linarith) (by linarith)

theorem plBend_entrance (u : ℝ) : plBendY u 0=u ∧ plBendZ u 0=0 := by
  obtain ⟨hy,hz⟩ := plBend_lower (show (0 : ℝ)≤7/2 by norm_num) (u:=u)
  exact ⟨hy,by rw [hz,plWarp_nonpos (le_refl 0)]⟩

theorem plBend_exit {u : ℝ} (hu0 : -3≤u) (hu1 : u≤3) :
    plBendY u 7=7/2 ∧ plBendZ u 7=7/2-u := by
  obtain ⟨hy,hz⟩ := plBend_upper hu0 hu1 (show (7/2 : ℝ)≤7 by norm_num)
  refine ⟨?_,hz⟩
  rw [hy,sub_self,plWarp_nonpos (le_refl 0)]
  ring

theorem plBend_seam {u : ℝ} (hu0 : -3≤u) (hu1 : u≤3) :
    plBendY u (7/2)=u ∧ plBendZ u (7/2)=7/2-u := by
  obtain ⟨hy,hz⟩ := plBend_lower (le_refl (7/2 : ℝ)) (u:=u)
  exact ⟨hy,by rw [hz,plWarp_half hu0 hu1]⟩

/-- The actual involution swapping the two arms is respected everywhere in height. -/
theorem plBend_reflection {u : ℝ} (hu0 : -3≤u) (hu1 : u≤3) (t : ℝ) :
    plBendY u (7-t)=7/2-plBendZ u t ∧
      plBendZ u (7-t)=7/2-plBendY u t := by
  unfold plBendY plBendZ
  rw [plWarp_half hu0 hu1,show (7 : ℝ)-(7-t)=t by ring]
  constructor <;> ring

/-- Equality to the old reference on both complete scalar endfaces. -/
theorem plBend_endfaces_eq_old {u t : ℝ} (hu0 : -3≤u) (hu1 : u≤3)
    (ht : t=0 ∨ t=7) : plBendY u t=bendY u t ∧ plBendZ u t=bendZ u t := by
  rcases ht with rfl | rfl
  · obtain ⟨hy,hz⟩ := plBend_entrance u
    rw [hy,hz]
    norm_num [bendY,bendZ]
  · obtain ⟨hy,hz⟩ := plBend_exit hu0 hu1
    rw [hy,hz]
    norm_num [bendY,bendZ]

/-- Equality on the entire straight axis, with the original height parameter. -/
theorem plBend_axis_eq_old {t : ℝ} (ht0 : 0≤t) (ht1 : t≤7) :
    plBendY 0 t=bendY 0 t ∧ plBendZ 0 t=bendZ 0 t := by
  unfold plBendY plBendZ
  simp only [plWarp_zero]
  by_cases ht : t≤7/2
  · rw [min_eq_right (by linarith : (7/2 : ℝ)≤7-t),min_eq_left ht]
    norm_num [bendY,bendZ,max_eq_right (by linarith : t-7/2≤0),min_eq_left ht]
    ring
  · rw [min_eq_left (by linarith : 7-t≤(7/2 : ℝ)),min_eq_right (by linarith : (7/2 : ℝ)≤t)]
    norm_num [bendY,bendZ,max_eq_left (by linarith : 0≤t-7/2),
      min_eq_right (by linarith : (7/2 : ℝ)≤t)]
    ring

/-- The complete actual endfaces agree, not merely a vertex list. -/
theorem plLBend_endface_eq_lBend {q : ThreeSpace} (hq : q∈iBlock)
    (ht : q 2=0 ∨ q 2=7) : plLBend q=lBend q := by
  have h := plBend_endfaces_eq_old hq.2.1.1 hq.2.1.2 ht
  ext j
  fin_cases j
  · rfl
  · exact h.1
  · exact h.2

theorem plLBend_axis_eq_lBend {q : ThreeSpace} (hq : q∈iBlock)
    (hu : q 1=0) : plLBend q=lBend q := by
  have h := plBend_axis_eq_old hq.2.2.1 hq.2.2.2
  ext j
  fin_cases j
  · rfl
  · change plBendY (q 1) (q 2)=bendY (q 1) (q 2)
    simpa only [hu] using h.1
  · change plBendZ (q 1) (q 2)=bendZ (q 1) (q 2)
    simpa only [hu] using h.2

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.plWarp_zero
#print axioms RicciVerification.Grushin.Wu.plBend_entrance
#print axioms RicciVerification.Grushin.Wu.plBend_exit
#print axioms RicciVerification.Grushin.Wu.plBend_seam
#print axioms RicciVerification.Grushin.Wu.plBend_reflection
#print axioms RicciVerification.Grushin.Wu.plBend_endfaces_eq_old
#print axioms RicciVerification.Grushin.Wu.plBend_axis_eq_old
#print axioms RicciVerification.Grushin.Wu.plLBend_endface_eq_lBend
#print axioms RicciVerification.Grushin.Wu.plLBend_axis_eq_lBend