module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-! Actual scalar Lipschitz features for a constructive Assouad embedding.
The functions are bounded suprema of explicit distance cones. No embedding
is assumed; the features will later be assembled at all dyadic scales. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Snowflake
noncomputable section
variable {X : Type*} [MetricSpace X]

/-- The nonnegative radius-2r distance cone around an actual centre. -/
def bump (r : ℝ) (z x : X) : ℝ := max 0 (2*r-dist x z)

theorem bump_nonneg (r : ℝ) (z x : X) : 0 ≤ bump r z x := le_max_left _ _

theorem bump_le {r : ℝ} (hr : 0 ≤ r) (z x : X) : bump r z x ≤ 2*r := by
  apply max_le
  · linarith
  · linarith [dist_nonneg (x := x) (y := z)]

theorem bump_le_bump_add_dist (r : ℝ) (z x y : X) :
    bump r z x ≤ bump r z y+dist x y := by
  apply max_le
  · exact add_nonneg (bump_nonneg r z y) dist_nonneg
  · have hb : 2*r-dist y z ≤ bump r z y := le_max_right _ _
    have ht := dist_triangle y x z
    rw [dist_comm y x] at ht
    linarith

theorem bump_eq_zero_of_two_mul_le {r : ℝ} {z x : X} (h : 2*r ≤ dist x z) :
    bump r z x = 0 := max_eq_left (by linarith)

/-- Include zero so unused colors also have a nonempty bounded value set. -/
def colorValues {N : ℕ} (s : Set X) (color : s → Fin N)
    (r : ℝ) (i : Fin N) (x : X) : Set ℝ :=
  {a | a = 0 ∨ ∃ z : s, color z = i ∧ a = bump r z.val x}

/-- One actual finite-color feature, with no arbitrary choice of a centre. -/
def colorBump {N : ℕ} (s : Set X) (color : s → Fin N)
    (r : ℝ) (i : Fin N) (x : X) : ℝ := sSup (colorValues s color r i x)

theorem colorValues_nonempty {N : ℕ} (s : Set X) (color : s → Fin N)
    (r : ℝ) (i : Fin N) (x : X) : (colorValues s color r i x).Nonempty :=
  ⟨0,Or.inl rfl⟩

theorem colorValues_bddAbove {N : ℕ} (s : Set X) (color : s → Fin N)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin N) (x : X) : BddAbove (colorValues s color r i x) := by
  refine ⟨2*r,?_⟩
  intro a ha
  rcases ha with rfl | ⟨z,hz,rfl⟩
  · linarith
  · exact bump_le hr z.val x

theorem colorBump_nonneg {N : ℕ} (s : Set X) (color : s → Fin N)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin N) (x : X) : 0 ≤ colorBump s color r i x :=
  le_csSup (colorValues_bddAbove s color hr i x) (Or.inl rfl)

theorem colorBump_le {N : ℕ} (s : Set X) (color : s → Fin N)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin N) (x : X) : colorBump s color r i x ≤ 2*r := by
  apply csSup_le (colorValues_nonempty s color r i x)
  intro a ha
  rcases ha with rfl | ⟨z,hz,rfl⟩
  · linarith
  · exact bump_le hr z.val x

theorem bump_le_colorBump {N : ℕ} (s : Set X) (color : s → Fin N)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin N) (x : X) (z : s) (hz : color z = i) :
    bump r z.val x ≤ colorBump s color r i x :=
  le_csSup (colorValues_bddAbove s color hr i x) (Or.inr ⟨z,hz,rfl⟩)

theorem colorBump_le_add_dist {N : ℕ} (s : Set X) (color : s → Fin N)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin N) (x y : X) :
    colorBump s color r i x ≤ colorBump s color r i y+dist x y := by
  apply csSup_le (colorValues_nonempty s color r i x)
  intro a ha
  rcases ha with rfl | ⟨z,hz,rfl⟩
  · exact add_nonneg (colorBump_nonneg s color hr i y) dist_nonneg
  · have hb := bump_le_bump_add_dist r z.val x y
    have hc := bump_le_colorBump s color hr i y z hz
    linarith

/-- Each finite-color feature is an actual one-Lipschitz scalar function. -/
theorem colorBump_lipschitz {N : ℕ} (s : Set X) (color : s → Fin N)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin N) : LipschitzWith 1 (colorBump s color r i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  apply abs_le.mpr
  constructor
  · linarith [colorBump_le_add_dist s color hr i y x,dist_comm x y]
  · linarith [colorBump_le_add_dist s color hr i x y]

end
end RicciVerification.Snowflake
