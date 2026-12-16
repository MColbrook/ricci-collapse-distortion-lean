module

public import RicciVerification.SnowflakePacking
public import RicciVerification.SnowflakeSeparation
import Mathlib.Tactic.Positivity

/-! Actual finite-color scale features from explicit finite ball covers.
This joins genuine maximal nets, finite packing, infinite-net coloring and
bounded distance cones. The uniform cover hypothesis is a displayed
hypothesis of this generic theorem; it has not been assumed for the paper. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Snowflake
noncomputable section
variable {X : Type*} [MetricSpace X]

/-- Five half-radius covers bound the number of net points within sixteen scales. -/
theorem net_packing_le {N : ℕ} (hcover : HasHalfBallCovers (X := X) N)
    {r : ℝ} (hr : 0 < r) (s : Set X)
    (hsep : s.Pairwise (fun a b => r ≤ dist a b))
    (x : X) (t : Finset s) (hball : ∀ y ∈ t, dist x (y : X) < 16*r) :
    t.card ≤ N^5 := by
  classical
  let u : Finset X := t.image Subtype.val
  have hu : (u : Set X).Pairwise (fun a b => r ≤ dist a b) := by
    intro a ha b hb hab
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    exact hsep v.property w.property hab
  have hb : ∀ y ∈ u, dist y x < 16*r := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    simpa only [dist_comm] using hball v hv
  have hp := finite_packing_le hcover hr 5 u x (16*r) (by positivity)
    (by norm_num; linarith) hu hb
  have hc : u.card = t.card := Finset.card_image_of_injective t Subtype.val_injective
  exact hc ▸ hp

/-- Genuine finite ball covers supply a uniformly finite-colored separated net. -/
theorem exists_colored_net {N : ℕ} (hcover : HasHalfBallCovers (X := X) N)
    {r : ℝ} (hr : 0 < r) :
    ∃ (s : Set X) (color : s → Fin (N^5+1)),
      s.Pairwise (fun a b => r ≤ dist a b) ∧
      (∀ x : X, ∃ z ∈ s, dist x z < r) ∧
      ∀ v w : s, v ≠ w → color v = color w → 16*r ≤ dist v.val w.val := by
  obtain ⟨s,hsep,hnet⟩ := exists_separated_net (X := X) hr
  obtain ⟨color,hcolor⟩ := exists_separated_coloring s (16*r) (N^5)
    (fun x t ht => net_packing_le hcover hr s hsep x t ht)
  exact ⟨s,color,hsep,hnet,hcolor⟩

/-- At every scale there is an actual uniformly finite family of bounded
one-Lipschitz scalar features that detects all pairs at that scale. -/
theorem exists_scale_features {N : ℕ} (hcover : HasHalfBallCovers (X := X) N)
    {r : ℝ} (hr : 0 < r) :
    ∃ φ : Fin (N^5+1) → X → ℝ,
      (∀ i x, 0 ≤ φ i x ∧ φ i x ≤ 2*r) ∧
      (∀ i, LipschitzWith 1 (φ i)) ∧
      ∀ x y, 4*r ≤ dist x y → dist x y ≤ 8*r →
        ∃ i, r < |φ i x-φ i y| := by
  obtain ⟨s,color,hsep,hnet,hcolor⟩ := exists_colored_net hcover hr
  refine ⟨fun i x => colorBump s color r i x,?_,?_,?_⟩
  · intro i x
    exact ⟨colorBump_nonneg s color hr.le i x,colorBump_le s color hr.le i x⟩
  · exact fun i => colorBump_lipschitz s color hr.le i
  · intro x y hlo hhi
    exact exists_color_separates_pair s color hr hnet hcolor x y hlo hhi

end
end RicciVerification.Snowflake
