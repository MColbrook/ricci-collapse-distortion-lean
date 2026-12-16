module

public import RicciVerification.LatticePaths
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Actual integer H5 intrinsic epigraph slices. Coordinates use exactly
z+z'+sum x_i*y'_i, not the symmetrized convention of part of the NY paper.
The H3 slice commutes with the second x-direction and central translation
is exactly the H3 central translation. Each vertical cut boundary fiber
is a finite integer interval of cardinality |f(h Z^t,y)-f(h,y)|.
These are concrete geometric/counting identities for the NY slicing
route; no Lipschitz graph estimate, corona decomposition or uniform
vertical-perimeter inequality is postulated or concluded. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

def slicePoint (h : Point 1) (y x : ℤ) : Point 2 :=
  ⟨![h.x 0,x],![h.y 0,y],h.z⟩

def sliceBase (q : Point 2) : Point 1 :=
  ⟨fun _ => q.x 0,fun _ => q.y 0,q.z⟩

@[simp] theorem sliceBase_slicePoint (h : Point 1) (y x : ℤ) :
    sliceBase (slicePoint h y x) = h := by
  apply Point.ext
  · funext i;fin_cases i;rfl
  · funext i;fin_cases i;rfl
  · rfl

/-- The factorization H5=H3 Y2 X2 is exact in the source coordinates. -/
theorem slicePoint_reconstruct (q : Point 2) :
    slicePoint (sliceBase q) (q.y 1) (q.x 1) = q := by
  apply Point.ext
  · funext i;fin_cases i <;> rfl
  · funext i;fin_cases i <;> rfl
  · rfl

/-- Right H3 motion acts on the H3 slice, fixing the last two coordinates. -/
theorem slicePoint_mul_base (h k : Point 1) (y x : ℤ) :
    slicePoint h y x * slicePoint k 0 0 = slicePoint (h*k) y x := by
  apply Point.ext
  · funext i;fin_cases i <;> simp [slicePoint]
  · funext i;fin_cases i <;> simp [slicePoint]
  · simp [slicePoint,Fin.sum_univ_two,Fin.sum_univ_one]

/-- The slice subgroup commutes with the second x-axis. This is precisely
the extra independent horizontal direction missing from H3 itself. -/
theorem slicePoint_commutes_xAxis (h : Point 1) (t : ℤ) :
    slicePoint h 0 0 * xAxis (1 : Fin 2) t =
      xAxis (1 : Fin 2) t * slicePoint h 0 0 := by
  apply Point.ext
  · funext i;fin_cases i <;> simp [slicePoint,xAxis]
  · funext i;fin_cases i <;> simp [slicePoint,xAxis]
  · simp [slicePoint,xAxis,Fin.sum_univ_two]

theorem slicePoint_mul_central (h : Point 1) (y x t : ℤ) :
    slicePoint h y x * central 2 t = slicePoint (h * central 1 t) y x := by
  apply Point.ext
  · funext i;fin_cases i <;> simp [slicePoint,central]
  · funext i;fin_cases i <;> simp [slicePoint,central]
  · simp [slicePoint,central]

def intrinsicEpigraph (f : Point 1 → ℤ → ℤ) : Set (Point 2) :=
  {q | f (sliceBase q) (q.y 1) < q.x 1}

@[simp] theorem mem_intrinsicEpigraph_slicePoint (f : Point 1 → ℤ → ℤ)
    (h : Point 1) (y x : ℤ) :
    slicePoint h y x ∈ intrinsicEpigraph f ↔ f h y < x := by
  change f (sliceBase (slicePoint h y x)) y < x ↔ f h y < x
  rw [sliceBase_slicePoint]

def epigraphIndicator (f : Point 1 → ℤ → ℤ) (q : Point 2) : ℝ := by
  classical
  exact if q ∈ intrinsicEpigraph f then 1 else 0

def verticalBoundaryFiber (f : Point 1 → ℤ → ℤ) (h : Point 1) (y t : ℤ) : Finset ℤ :=
  Ioc (min (f h y) (f (h * central 1 t) y))
    (max (f h y) (f (h * central 1 t) y))

lemma integer_threshold_cut_abs (a b x : ℤ) :
    |(if b < x then (1 : ℝ) else 0)-(if a < x then (1 : ℝ) else 0)| =
      if x ∈ (Ioc (min a b) (max a b) : Finset ℤ) then 1 else 0 := by
  by_cases ha : a < x <;> by_cases hb : b < x <;>
    by_cases hab : a ≤ b <;>
    simp [ha,hb,Finset.mem_Ioc,min_def,max_def,hab] <;> omega

/-- Exact actual-H5 vertical indicator difference, not a surrogate profile. -/
theorem epigraph_vertical_difference (f : Point 1 → ℤ → ℤ)
    (h : Point 1) (y x t : ℤ) :
    |epigraphIndicator f (slicePoint h y x * central 2 t)-epigraphIndicator f (slicePoint h y x)| =
      if x ∈ verticalBoundaryFiber f h y t then 1 else 0 := by
  rw [slicePoint_mul_central]
  simp only [epigraphIndicator,mem_intrinsicEpigraph_slicePoint,verticalBoundaryFiber]
  exact integer_threshold_cut_abs _ _ _

lemma integer_interval_card (a b : ℤ) :
    ((Ioc (min a b) (max a b) : Finset ℤ).card : ℝ) = |(b : ℝ)-a| := by
  by_cases hab : a ≤ b
  · simp only [min_eq_left hab,max_eq_right hab]
    have hR : (a : ℝ) ≤ b := by exact_mod_cast hab
    rw [abs_of_nonneg (sub_nonneg.mpr hR)]
    exact_mod_cast Int.card_Ioc_of_le a b hab
  · have hba : b ≤ a := (lt_of_not_ge hab).le
    simp only [min_eq_right hba,max_eq_left hba]
    have hR : (b : ℝ) ≤ a := by exact_mod_cast hba
    rw [abs_of_nonpos (sub_nonpos.mpr hR),neg_sub]
    exact_mod_cast Int.card_Ioc_of_le b a hba

/-- Every vertical boundary fiber has exactly the absolute height change
as its cardinality. Arbitrary signed central translations are included. -/
theorem verticalBoundaryFiber_card (f : Point 1 → ℤ → ℤ)
    (h : Point 1) (y t : ℤ) :
    ((verticalBoundaryFiber f h y t).card : ℝ) =
      |(f (h * central 1 t) y : ℝ)-f h y| := integer_interval_card _ _

def graphVerticalPerimeter (f : Point 1 → ℤ → ℤ) (S : Finset (Point 1 × ℤ)) (t : ℤ) : ℝ :=
  ∑ b ∈ S, ((verticalBoundaryFiber f b.1 b.2 t).card : ℝ)

/-- A localized actual H5 epigraph perimeter is exactly the sum of its
H3-slice oscillations. This is the counting input for the NY L2 lifting. -/
theorem graphVerticalPerimeter_eq (f : Point 1 → ℤ → ℤ)
    (S : Finset (Point 1 × ℤ)) (t : ℤ) :
    graphVerticalPerimeter f S t = ∑ b ∈ S, |(f (b.1 * central 1 t) b.2 : ℝ)-f b.1 b.2| := by
  apply Finset.sum_congr rfl
  intro b hb
  exact verticalBoundaryFiber_card f b.1 b.2 t

#print axioms slicePoint_mul_base
#print axioms slicePoint_commutes_xAxis
#print axioms epigraph_vertical_difference
#print axioms verticalBoundaryFiber_card
#print axioms graphVerticalPerimeter_eq

end
end RicciVerification.L1Perimeter
