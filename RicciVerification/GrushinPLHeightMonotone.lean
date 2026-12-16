module

public import RicciVerification.GrushinPLBlockFaces
public import RicciVerification.GrushinChildAxes

/-! Height monotonicity of the new exact reference and actual I directions.
The scalar secant bound is global, including negative inputs. Integer source
axis directions are reduced by ordinary kernel decide. No tube extension,
framing, collar or infinite construction is assumed. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

private theorem clamp_height_difference (u t s : ℝ) :
    |max (-(6/7)*max t 0) (min u ((6/7)*max t 0))-
      max (-(6/7)*max s 0) (min u ((6/7)*max s 0))|≤(6/7)*|t-s| := by
  have hmax : |max t 0-max s 0|≤|t-s| := by
    have h := abs_max_sub_max_le_max t (0 : ℝ) s 0
    simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (t-s))] using h
  have hscale : |(6/7)*max t 0-(6/7)*max s 0|≤(6/7)*|t-s| := by
    rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<6/7)]
    exact mul_le_mul_of_nonneg_left hmax (by norm_num)
  have hlo : |(-(6/7))*max t 0-(-(6/7))*max s 0|≤(6/7)*|t-s| := by
    rw [show (-(6/7))*max t 0-(-(6/7))*max s 0=
      -((6/7)*max t 0-(6/7)*max s 0) by ring,abs_neg]
    exact hscale
  have hmin := abs_min_sub_min_le_max u ((6/7)*max t 0) u ((6/7)*max s 0)
  simp only [sub_self,abs_zero] at hmin
  have hmin' := hmin.trans (max_le (by positivity) hscale)
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le hlo hmin')

/-- A strict quantitative secant bound for the actual scalar warp. -/
theorem plWarp_height_secant (u : ℝ) {s t : ℝ} (hst : s≤t) :
    (t-s)/7≤plWarp u t-plWarp u s := by
  have h := clamp_height_difference u t s
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h
  have h' := (abs_le.mp h).2
  unfold plWarp
  linarith

 theorem plWarp_monotone (u : ℝ) : Monotone (plWarp u) := by
  intro s t hst
  have h := plWarp_height_secant u hst
  linarith

 theorem plBendY_monotone (u : ℝ) : Monotone (plBendY u) := by
  intro s t hst
  have h := plWarp_monotone u (min_le_min (show (7 : ℝ)-t≤7-s by linarith) (le_refl (7/2 : ℝ)))
  unfold plBendY
  linarith

 theorem plBendZ_monotone (u : ℝ) : Monotone (plBendZ u) := by
  intro s t hst
  exact plWarp_monotone u (min_le_min hst (le_refl (7/2 : ℝ)))

 theorem plLBend_height_coordinates_mono {q r : ThreeSpace}
    (hy : q 1=r 1) (hz : q 2≤r 2) :
    plLBend q 1≤plLBend r 1 ∧ plLBend q 2≤plLBend r 2 := by
  change plBendY (q 1) (q 2)≤plBendY (r 1) (r 2) ∧
    plBendZ (q 1) (q 2)≤plBendZ (r 1) (r 2)
  rw [hy]
  exact ⟨plBendY_monotone _ hz,plBendZ_monotone _ hz⟩

/-- The actual I directed incoming/outgoing axes have nonnegative height
components wherever those directions occur in the new reference bend. -/
theorem source_i_height_directions :
    ∀j : Fin 49,0≤gridCoord (unitAxis iCoreVertices j 2) 2 ∧
      (¬UnitStraight iCoreVertices j → 0≤gridCoord (unitAxis iCoreVertices j 1) 2) := by decide

 theorem iChildMap_bent_height_mono (j : Fin 49) (hj : ¬UnitStraight iCoreVertices j)
    {q r : ThreeSpace} (h0 : q 0=r 0) (h1 : q 1≤r 1) (h2 : q 2≤r 2) :
    iChildMap j q 2≤ iChildMap j r 2 := by
  have hc1 : 0≤(gridCoord (unitAxis iCoreVertices j 1) 2 : ℝ) := by
    exact_mod_cast (source_i_height_directions j).2 hj
  have hc2 : 0≤(gridCoord (unitAxis iCoreVertices j 2) 2 : ℝ) := by
    exact_mod_cast (source_i_height_directions j).1
  have hm1 := mul_le_mul_of_nonneg_right h1 hc1
  have hm2 := mul_le_mul_of_nonneg_right h2 hc2
  rw [iChildMap_coordinate,iChildMap_coordinate,Fin.sum_univ_three,Fin.sum_univ_three,h0]
  linarith

 theorem iChildMap_straight_height_mono (j : Fin 49)
    {q r : ThreeSpace} (h0 : q 0=r 0) (h1 : q 1=r 1) (h2 : q 2≤r 2) :
    iChildMap j q 2≤ iChildMap j r 2 := by
  have hc2 : 0≤(gridCoord (unitAxis iCoreVertices j 2) 2 : ℝ) := by
    exact_mod_cast (source_i_height_directions j).1
  have hm2 := mul_le_mul_of_nonneg_right h2 hc2
  rw [iChildMap_coordinate,iChildMap_coordinate,Fin.sum_univ_three,Fin.sum_univ_three,h0,h1]
  linarith

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.plWarp_height_secant
#print axioms RicciVerification.Grushin.Wu.plWarp_monotone
#print axioms RicciVerification.Grushin.Wu.plBendY_monotone
#print axioms RicciVerification.Grushin.Wu.plBendZ_monotone
#print axioms RicciVerification.Grushin.Wu.plLBend_height_coordinates_mono
#print axioms RicciVerification.Grushin.Wu.source_i_height_directions
#print axioms RicciVerification.Grushin.Wu.iChildMap_bent_height_mono
#print axioms RicciVerification.Grushin.Wu.iChildMap_straight_height_mono
