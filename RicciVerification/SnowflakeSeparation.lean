module

public import RicciVerification.SnowflakeBumps

/-! Actual finite-color scalar features detect pairs at a controlled scale.
This verifies the quantitative middle-scale ingredient of the constructive
Assouad argument. It assumes only the displayed net/color separation data,
not a metric embedding or a conclusion about the source manifold. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Snowflake
noncomputable section
variable {X : Type*} [MetricSpace X]

theorem colorBump_eq_zero_of_far {N : ℕ} (s : Set X) (color : s → Fin N)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin N) (x : X)
    (hfar : ∀ z : s, color z = i → 2*r ≤ dist x z.val) :
    colorBump s color r i x = 0 := by
  apply le_antisymm
  · apply csSup_le (colorValues_nonempty s color r i x)
    intro a ha
    rcases ha with rfl | ⟨z,hz,rfl⟩
    · exact le_rfl
    · rw [bump_eq_zero_of_two_mul_le (hfar z hz)]
  · exact colorBump_nonneg s color hr i x

/-- A nearest net point supplies a color with positive feature at x and zero
feature at y, whenever their distance is between four and eight scales. -/
theorem colorBump_separates_at_scale {N : ℕ} (s : Set X) (color : s → Fin N)
    {r : ℝ} (hr : 0 < r)
    (hsep : ∀ v w : s, v ≠ w → color v = color w → 16*r ≤ dist v.val w.val)
    (x y : X) (z : s) (hxz : dist x z.val < r)
    (hlo : 4*r ≤ dist x y) (hhi : dist x y ≤ 8*r) :
    r < colorBump s color r (color z) x ∧ colorBump s color r (color z) y = 0 := by
  constructor
  · have hb : r < bump r z.val x :=
      (by linarith : r < 2*r-dist x z.val).trans_le (le_max_right _ _)
    exact hb.trans_le (bump_le_colorBump s color hr.le (color z) x z rfl)
  · apply colorBump_eq_zero_of_far s color hr.le
    intro w hw
    by_cases hwz : w = z
    · subst w
      have ht := dist_triangle x z.val y
      rw [dist_comm z.val y] at ht
      linarith
    · have hs := hsep z w (Ne.symm hwz) hw.symm
      have h1 := dist_triangle z.val x w.val
      have h2 := dist_triangle x y w.val
      rw [dist_comm z.val x] at h1
      linarith

/-- The actual finite-color feature family separates every pair at the
selected scale, with a lower bound independent of the metric space. -/
theorem exists_color_separates_pair {N : ℕ} (s : Set X) (color : s → Fin N)
    {r : ℝ} (hr : 0 < r)
    (hcover : ∀ x : X, ∃ z ∈ s, dist x z < r)
    (hsep : ∀ v w : s, v ≠ w → color v = color w → 16*r ≤ dist v.val w.val)
    (x y : X) (hlo : 4*r ≤ dist x y) (hhi : dist x y ≤ 8*r) :
    ∃ i : Fin N, r < |colorBump s color r i x-colorBump s color r i y| := by
  obtain ⟨z,hzs,hxz⟩ := hcover x
  let z' : s := ⟨z,hzs⟩
  obtain ⟨hx,hy⟩ := colorBump_separates_at_scale s color hr hsep x y z' hxz hlo hhi
  refine ⟨color z',?_⟩
  rw [hy,sub_zero,abs_of_nonneg (colorBump_nonneg s color hr.le (color z') x)]
  exact hx

end
end RicciVerification.Snowflake
