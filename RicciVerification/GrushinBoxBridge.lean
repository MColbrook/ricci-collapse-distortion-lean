module

public import RicciVerification.GrushinStripLipschitz

/-! Actual metric bridges and positive gaps between the rational child boxes.
These geometric estimates control different-child pairs for the genuine
finite core inverse. No compactness-to-bilipschitz inference is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
namespace RicciVerification.Grushin.Wu

theorem abs_sub_bounds_of_between {x y z : ℝ} (hz : z∈Icc (min x y) (max x y)) :
    |x-z| ≤ |x-y| ∧ |z-y| ≤ |x-y| := by
  rcases le_total x y with h | h
  · simp only [min_eq_left h,max_eq_right h] at hz
    have he : |x-y|=y-x := by rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    rw [he]
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith [hz.1,hz.2]
  · simp only [min_eq_right h,max_eq_left h] at hz
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith [hz.1,hz.2]

/-- Intersecting axis-aligned boxes have a common point between both inputs
in every coordinate. Each of the two Euclidean bridge legs costs at most 3. -/
theorem IntegerBox.actual_bridge {a b : IntegerBox} (h : ¬a.Separated b)
    {x y : UnitSpace} (hx : x∈scaledIntegerBox 14 a) (hy : y∈scaledIntegerBox 14 b) :
    ∃z : UnitSpace,z∈scaledIntegerBox 14 a ∧ z∈scaledIntegerBox 14 b ∧
      dist x z ≤ 3*dist x y ∧ dist z y ≤ 3*dist x y := by
  have hc : ∀k : Fin 3,(b.lower k : ℝ)/14 ≤ (a.upper k : ℝ)/14 ∧
      (a.lower k : ℝ)/14 ≤ (b.upper k : ℝ)/14 := by
    intro k
    have hn : b.lower k ≤ a.upper k ∧ a.lower k ≤ b.upper k := by
      by_contra hn
      apply h
      exact ⟨k,by omega⟩
    have h0 : (b.lower k : ℝ) ≤ (a.upper k : ℝ) := by exact_mod_cast hn.1
    have h1 : (a.lower k : ℝ) ≤ (b.upper k : ℝ) := by exact_mod_cast hn.2
    constructor <;> linarith
  let z : UnitSpace := WithLp.toLp 2 (fun k =>
    max (max ((a.lower k : ℝ)/14) ((b.lower k : ℝ)/14)) (min (x k) (y k)))
  have hza : z∈scaledIntegerBox 14 a := by
    intro k
    change (a.lower k : ℝ)/14 ≤ max (max _ _) _ ∧ max (max _ _) _ ≤ (a.upper k : ℝ)/14
    constructor
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact max_le (max_le ((hx k).1.trans (hx k).2) (hc k).1)
        ((min_le_left _ _).trans (hx k).2)
  have hzb : z∈scaledIntegerBox 14 b := by
    intro k
    change (b.lower k : ℝ)/14 ≤ max (max _ _) _ ∧ max (max _ _) _ ≤ (b.upper k : ℝ)/14
    constructor
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact max_le (max_le (hc k).2 ((hy k).1.trans (hy k).2))
        ((min_le_right _ _).trans (hy k).2)
  have hzbetween (k : Fin 3) : z k∈Icc (min (x k) (y k)) (max (x k) (y k)) := by
    constructor
    · exact le_max_right _ _
    · exact max_le (max_le ((hx k).1.trans (le_max_left _ _))
        ((hy k).1.trans (le_max_right _ _))) (min_le_max)
  have hcoord (k : Fin 3) : |x k-z k| ≤ dist x y ∧ |z k-y k| ≤ dist x y := by
    have hb := abs_sub_bounds_of_between (hzbetween k)
    exact ⟨hb.1.trans (coordinate_abs_sub_le_dist x y k),
      hb.2.trans (coordinate_abs_sub_le_dist x y k)⟩
  refine ⟨z,hza,hzb,?_,?_⟩
  · have hh := dist_le_coordinate_abs_sum x z
    linarith [(hcoord 0).1,(hcoord 1).1,(hcoord 2).1]
  · have hh := dist_le_coordinate_abs_sum z y
    linarith [(hcoord 0).2,(hcoord 1).2,(hcoord 2).2]

/-- Strict integer separation at scale 14 gives an actual distance gap. -/
theorem IntegerBox.actual_distance_gap {a b : IntegerBox} (h : a.Separated b)
    {x y : UnitSpace} (hx : x∈scaledIntegerBox 14 a) (hy : y∈scaledIntegerBox 14 b) :
    (1/14 : ℝ) ≤ dist x y := by
  obtain ⟨k,h | h⟩ := h
  · have hi : a.upper k+1 ≤ b.lower k := by omega
    have hr : (a.upper k : ℝ)+1 ≤ (b.lower k : ℝ) := by exact_mod_cast hi
    have hxy := coordinate_abs_sub_le_dist y x k
    rw [dist_comm] at hxy
    have hh := le_abs_self (y k-x k)
    linarith [(hx k).2,(hy k).1]
  · have hi : b.upper k+1 ≤ a.lower k := by omega
    have hr : (b.upper k : ℝ)+1 ≤ (a.lower k : ℝ) := by exact_mod_cast hi
    have hxy := coordinate_abs_sub_le_dist x y k
    have hh := le_abs_self (x k-y k)
    linarith [(hx k).1,(hy k).2]

theorem abs_sub_le_interval_width {a b x y : ℝ} (hx : x∈Icc a b) (hy : y∈Icc a b) :
    |x-y| ≤ b-a := by
  apply abs_le.mpr
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

/-- An explicit absolute bound on the actual source cylinder diameter. -/
theorem parameterCylinder_dist_le {x y : UnitSpace}
    (hx : x∈parameterCylinder) (hy : y∈parameterCylinder) : dist x y ≤ 51 := by
  have h0 := abs_sub_le_interval_width hx.1 hy.1
  have h1 := abs_sub_le_interval_width hx.2.1 hy.2.1
  have h2 := abs_sub_le_interval_width hx.2.2 hy.2.2
  have hd := dist_le_coordinate_abs_sum x y
  linarith

end RicciVerification.Grushin.Wu
end
