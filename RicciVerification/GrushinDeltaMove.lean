module

public import RicciVerification.GrushinDeltaSupport

/-! Genuine bilipschitz realization of a finite polygon delta move.
The frame/support/edge traversal proof is adapted from canonical Tau Ceti
Geometry.Polygon.AmbientIsotopy (2026 Tau Ceti contributors, Apache-2.0),
commit c7c4564a2d2b8569c6b0b754ab2de02515355909. Its actual push is here
proved quantitatively bilipschitz using GrushinPush/GrushinTrianglePush.
No recursive Wu embedding or Euclidean Grushin map is asserted yet. -/
@[expose] public section
noncomputable section
open Set Function Filter Topology AffineMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Polygon.WuQuantitativeFrame
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual complementary projection as a continuous linear map. -/
def projCLM (F : Polygon.WuQuantitativeFrame V) : V →L[ℝ] V where
  toFun := F.proj
  map_add' := F.proj_add
  map_smul' := F.proj_smul
  cont := F.continuous_proj

@[simp] theorem projCLM_apply (F : Polygon.WuQuantitativeFrame V) (w : V) :
    F.projCLM w=F.proj w := rfl

/-- The copied canonical gauge is the explicit checked quantitative gauge. -/
theorem gauge_eq_triangleGauge (F : Polygon.WuQuantitativeFrame V) (ε : ℝ) :
    F.gauge ε=RicciVerification.Grushin.Wu.triangleGauge F.f F.g F.projCLM ε := rfl

/-- The actual canonical finite push has both global metric bounds. -/
theorem gauge_push_bilipschitz (F : Polygon.WuQuantitativeFrame V)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ C : ℝ, 1≤C ∧ ∀ x y,
      dist (RicciVerification.Grushin.Wu.push (F.gauge ε) F.γ x)
        (RicciVerification.Grushin.Wu.push (F.gauge ε) F.γ y) ≤ C*dist x y ∧
      dist x y ≤ C*dist (RicciVerification.Grushin.Wu.push (F.gauge ε) F.γ x)
        (RicciVerification.Grushin.Wu.push (F.gauge ε) F.γ y) := by
  rw [gauge_eq_triangleGauge]
  exact RicciVerification.Grushin.Wu.trianglePush_bilipschitz F.f F.g F.projCLM
    hε hε1 F.f_γ F.g_γ F.proj_γ

end Polygon.WuQuantitativeFrame

namespace Polygon
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ} {poly : Polygon V n} {i : Fin n} {c : V}

/-- A genuine finite delta move is realized by a globally bilipschitz
ambient homeomorphism, with exact corresponding edge parametrizations. -/
theorem IsDeltaMove.exists_bilipschitz_homeomorph_edgePath (hp : poly.IsSimple ℝ)
    (h : poly.IsDeltaMove ℝ i c) :
    ∃ T : V ≃ₜ V, ∃ C : ℝ, 1≤C ∧
      (∀ x y, dist (T x) (T y)≤C*dist x y ∧ dist x y≤C*dist (T x) (T y)) ∧
      ∀ (j : Fin (n+1)), ∀ s∈Icc (0 : ℝ) 1,
        T ((poly.insertVertex i (midpoint ℝ (poly i) (poly (finRotate n i)))).edgePath ℝ j s)=
          (poly.insertVertex i c).edgePath ℝ j s := by
  set a := poly i
  set b := poly (finRotate n i)
  set m := midpoint ℝ a b
  obtain ⟨F, hα, hγ⟩ := h.exists_wuFrame
  -- Choose `ε` so that the gauge is at least `1` on all the other edges.
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k, k ≠ i → ∀ x ∈ poly.edgeSet ℝ k,
      1 ≤ F.gauge ε (x -ᵥ m) := by
    rw [Filter.eventually_all]
    intro k
    by_cases hk : k = i
    · exact Eventually.of_forall fun _ h => absurd hk h
    · filter_upwards [h.wu_eventually_one_le_gauge_edgeSet hp hα hγ hk] with ε hε _ x hx
      exact hε x hx
  obtain ⟨ε, hεk, hε⟩ := (hall.and (Ioo_mem_nhdsGT one_pos)).exists
  have hv : ∀ (w : V) (r : ℝ), 0 < r → F.gauge ε (w + r • F.γ) < F.gauge ε w + r := by
    intro w r hr
    have := F.gauge_add_le hε.1 w (r • F.γ)
    rw [F.gauge_smul hr.le, F.gauge_γ hε.1 hε.2.le] at this
    nlinarith [hε.1]
  have hb : b -ᵥ m = -F.α := by
    rw [hα, right_vsub_midpoint, left_vsub_midpoint, ← neg_vsub_eq_vsub_rev a, smul_neg]
  let Φ := TauCeti.AmbientIsotopy.push (F.gauge ε) m F.γ (F.continuous_gauge ε)
    (F.gauge_nonneg hε.1 hε.2.le) hv
  obtain ⟨C,hC,hCb⟩ := F.gauge_push_bilipschitz hε.1 hε.2.le
  have heval (x : V) : Φ.finalHomeomorph x=
      RicciVerification.Grushin.Wu.push (F.gauge ε) F.γ (x-m)+m := by
    simp only [Φ,TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.push_final_apply,vsub_eq_sub,vadd_eq_add,
      RicciVerification.Grushin.Wu.push,RicciVerification.Grushin.Wu.pushWeight]
    abel
  refine ⟨Φ.finalHomeomorph,C,hC,?_,fun j s hs => ?_⟩
  · intro x y
    simpa only [heval,dist_add_right,dist_sub_right] using hCb (x-m) (y-m)
  · rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply]
    dsimp only [Φ]
    rw [TauCeti.AmbientIsotopy.push_final_apply]
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i.succ j
    · -- The second half `[m, b]` of the replaced edge goes onto the second new edge `[c, b]`.
      rw [edgePath_insertVertex_succ_self, edgePath_insertVertex_succ_self]
      have hx : lineMap m b s -ᵥ m = (-s) • F.α := by
        rw [lineMap_vsub_left, hb, smul_neg, neg_smul]
      rw [hx, F.gauge_smul_α, abs_neg, abs_of_nonneg hs.1, max_eq_left (by linarith [hs.2])]
      refine (vsub_left_cancel_iff (p := m)).1 ?_
      rw [vadd_vsub_assoc, hx, lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right b c m, hb,
        ← hγ]
      module
    · by_cases hk : k = i
      · -- The first half `[a, m]` of the replaced edge goes onto the first new edge `[a, c]`.
        subst hk
        rw [Fin.succAbove_succ_self, edgePath_insertVertex_castSucc_self,
          edgePath_insertVertex_castSucc_self]
        have hx : lineMap a m s -ᵥ m = (1 - s) • F.α := by
          rw [lineMap_vsub_right, hα]
        rw [hx, F.gauge_smul_α, abs_of_nonneg (by linarith [hs.2]), sub_sub_cancel,
          max_eq_left hs.1]
        refine (vsub_left_cancel_iff (p := m)).1 ?_
        rw [vadd_vsub_assoc, hx, lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right c a m,
          ← hα, ← hγ]
        module
      · -- The other edges are fixed.
        rw [edgePath_insertVertex_succAbove _ _ _ hk, edgePath_insertVertex_succAbove _ _ _ hk]
        have : 1 ≤ F.gauge ε (poly.edgePath ℝ k s -ᵥ m) := hεk k hk _ ⟨s, hs, rfl⟩
        rw [max_eq_right (by linarith), zero_smul, zero_vadd]

end Polygon
end
