module

public import RicciVerification.LatticePaths
public import Mathlib.Geometry.Group.WordMetric
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

/-! The actual source word metric, obtained from Mathlib's kernel-checked
`Group.Generators.wordLength` and normed-group constructor (Hang Lu Su,
Apache-2.0). Every source lattice point is reached by the existing actual
coordinate words. The canonical signed-word convention is proved to give
exactly the source word balls. No generating or metric assertion is
assumed. This is infrastructure for the remaining NY lattice geometry. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

/-- Actual source signed horizontal words exhaust every positive-rank
integer Heisenberg group, including m=1,2. -/
theorem wordBall_exhaustive {m : ℕ} (hm : 0 < m) (g : Point m) :
    ∃ R : ℕ, g ∈ wordBall m R := by
  let R := (∑ j, (g.x j).natAbs)+(∑ j, (g.y j).natAbs)+g.z.natAbs+1
  have hR : 1 ≤ R := by dsimp [R];omega
  have hx (j : Fin m) : (g.x j).natAbs ≤ R := by
    have hb := Finset.single_le_sum (f := fun i : Fin m => (g.x i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    dsimp [R];omega
  have hy (j : Fin m) : (g.y j).natAbs ≤ R := by
    have hb := Finset.single_le_sum (f := fun i : Fin m => (g.y i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    dsimp [R];omega
  have hz : g.z.natAbs ≤ R^2 := by
    have hb : g.z.natAbs ≤ R := by dsimp [R];omega
    nlinarith
  exact ⟨2*m*R+8*R+2,coordinate_box_mem_wordBall ⟨0,hm⟩ R g hx hy hz⟩

/-- The generating condition is proved by actual source word reachability. -/
def sourceGenerators {m : ℕ} (hm : 0 < m) : Group.Generators (Point m) (Letter m) where
  val := Letter.value
  closure_eq_top := by
    apply (Subgroup.eq_top_iff' _).mpr
    intro g
    obtain ⟨R,w,hw,rfl⟩ := wordBall_exhaustive hm g
    clear hw
    induction w with
    | nil => exact (Subgroup.closure (Set.range Letter.value)).one_mem
    | cons s w ih =>
      exact (Subgroup.closure (Set.range Letter.value)).mul_mem
        (Subgroup.subset_closure (Set.mem_range_self s)) ih

@[simp] lemma sourceGenerators_val {m : ℕ} (hm : 0 < m) (s : Letter m) :
    (sourceGenerators hm).val s = s.value := rfl

def signedLetter {m : ℕ} (a : Letter m × Bool) : Letter m :=
  if a.2 then a.1 else a.1.reverse

lemma source_wordProd_eq_evaluate {m : ℕ} (hm : 0 < m) (l : List (Letter m × Bool)) :
    (sourceGenerators hm).wordProd l = evaluate (l.map signedLetter) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨s,b⟩
    cases b <;>
      simp [Group.Generators.wordProd_cons,signedLetter,ih]

lemma source_wordProd_positive {m : ℕ} (hm : 0 < m) (w : List (Letter m)) :
    (sourceGenerators hm).wordProd (w.map (fun s => (s,true))) = evaluate w := by
  rw [source_wordProd_eq_evaluate,List.map_map]
  change evaluate (w.map id) = evaluate w
  rw [List.map_id]

/-- Exact source/canonical word length equivalence, including radius zero. -/
theorem source_wordLength_le_iff {m R : ℕ} (hm : 0 < m) (g : Point m) :
    (sourceGenerators hm).wordLength g ≤ R ↔ g ∈ wordBall m R := by
  rw [Group.Generators.wordLength_le_iff]
  constructor
  · rintro ⟨l,hl,he⟩
    exact ⟨l.map signedLetter,by simpa using hl,(source_wordProd_eq_evaluate hm l).symm.trans he⟩
  · rintro ⟨w,hw,he⟩
    exact ⟨w.map (fun s => (s,true)),by simpa using hw,(source_wordProd_positive hm w).trans he⟩

/-- A genuine metric from the canonical word norm, without a global
instance that could alter existing geometric distance elaboration. -/
@[instance_reducible] def latticeWordMetric {m : ℕ} (hm : 0 < m) : MetricSpace (Point m) :=
  (sourceGenerators hm).normedGroup.toMetricSpace

/-- The supplied metric is exactly left-invariant source word distance. -/
theorem latticeWordMetric_dist {m : ℕ} (hm : 0 < m) (g h : Point m) :
    @dist (Point m) (latticeWordMetric hm).toDist g h =
      ((sourceGenerators hm).wordLength (g⁻¹*h) : ℝ) := by
  letI := (sourceGenerators hm).normedGroup
  exact dist_eq_norm_inv_mul g h

/-- Metric balls agree with actual source word balls, with the metric
instance explicit on every distance occurrence. -/
theorem latticeWordMetric_dist_one_le_iff {m R : ℕ} (hm : 0 < m) (g : Point m) :
    @dist (Point m) (latticeWordMetric hm).toDist 1 g ≤ (R : ℝ) ↔ g ∈ wordBall m R := by
  rw [latticeWordMetric_dist]
  simp only [inv_one,one_mul,Nat.cast_le]
  exact source_wordLength_le_iff hm g

/-- The source word metric has genuinely finite closed balls. -/
theorem latticeWordMetric_ball_finite {m : ℕ} (hm : 0 < m) (g : Point m) (R : ℕ) :
    {h | @dist (Point m) (latticeWordMetric hm).toDist g h ≤ (R : ℝ)}.Finite := by
  have hset : {h | @dist (Point m) (latticeWordMetric hm).toDist g h ≤ (R : ℝ)} =
      (fun h => g*h) '' wordBall m R := by
    ext h
    rw [Set.mem_image]
    constructor
    · intro hh
      refine ⟨g⁻¹*h,?_,by simp⟩
      apply (source_wordLength_le_iff hm _).mp
      change @dist (Point m) (latticeWordMetric hm).toDist g h ≤ (R : ℝ) at hh
      rw [latticeWordMetric_dist] at hh
      exact_mod_cast hh
    · rintro ⟨k,hk,rfl⟩
      change @dist (Point m) (latticeWordMetric hm).toDist g (g*k) ≤ (R : ℝ)
      rw [latticeWordMetric_dist]
      simp only [inv_mul_cancel_left]
      exact_mod_cast (source_wordLength_le_iff hm k).mpr hk
  rw [hset]
  exact (wordBall_finite m R).image _

#print axioms wordBall_exhaustive
#print axioms source_wordLength_le_iff
#print axioms latticeWordMetric_dist
#print axioms latticeWordMetric_ball_finite

end
end RicciVerification.L1Perimeter
