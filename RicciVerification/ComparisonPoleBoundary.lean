module

public import RicciVerification.ComparisonPoleCoordinates
import Mathlib.Tactic.Linarith

/-! The two points omitted by the actual meridian chart. The exact set
identity is proved before using singleton nullity in the volume argument. -/
@[expose] public section
open Set
open scoped ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace RicciVerification.Comparison
noncomputable section
attribute [local instance] Compact.poleDimension

 def poleNorth (p : ℕ) : PoleSphere p :=
  ⟨PiLp.single 2 (0 : Fin (p+2)) (1 : ℝ),by
    simp only [Metric.mem_sphere,dist_zero_right,PiLp.norm_single,norm_one]⟩

 def poleSouth (p : ℕ) : PoleSphere p := -poleNorth p

 theorem pole_height_one_iff {p : ℕ} (q : PoleSphere p) :
    (q : Compact.PoleAmbient p) 0=1 ↔ q=poleNorth p := by
  constructor
  · intro hq
    have hsplit := Compact.pole_height_sq_add_tail_norm_sq q
    have ht : Compact.poleTail p (q : Compact.PoleAmbient p)=0 := by
      apply norm_eq_zero.mp
      rw [hq] at hsplit
      nlinarith [norm_nonneg (Compact.poleTail p (q : Compact.PoleAmbient p))]
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [poleNorth] using hq
    · have h := congrArg (fun v : Cartesian.AngularAmbient p => v j) ht
      simpa [Compact.poleTail_apply,poleNorth] using h
  · rintro rfl
    simp [poleNorth]

 theorem pole_height_neg_one_iff {p : ℕ} (q : PoleSphere p) :
    (q : Compact.PoleAmbient p) 0= -1 ↔ q=poleSouth p := by
  constructor
  · intro hq
    have hn : (-q : PoleSphere p)=poleNorth p := (pole_height_one_iff (-q)).mp (by simpa using congrArg Neg.neg hq)
    have h := congrArg Neg.neg hn
    simpa [poleSouth] using h
  · rintro rfl
    simp [poleSouth,poleNorth]

 theorem poleMap_range_compl {S : ℝ} {p : ℕ} (hS : 0<S) :
    (Set.range (@poleMap S p))ᶜ = {poleNorth p,poleSouth p} := by
  ext q
  rw [Set.mem_compl_iff,poleMap_range hS]
  simp only [Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro hq
    have hb := Compact.pole_height_bounds q
    rcases not_and_or.mp hq with h | h
    · right
      apply (pole_height_neg_one_iff q).mp
      linarith
    · left
      apply (pole_height_one_iff q).mp
      linarith
  · rintro (rfl | rfl)
    · have h := (pole_height_one_iff (poleNorth p)).mpr rfl
      simp only [h,lt_self_iff_false,and_false,not_false_eq_true]
    · have h := (pole_height_neg_one_iff (poleSouth p)).mpr rfl
      simp only [h,lt_self_iff_false,false_and,not_false_eq_true]

end
end RicciVerification.Comparison

#print axioms RicciVerification.Comparison.poleNorth
#print axioms RicciVerification.Comparison.poleSouth
#print axioms RicciVerification.Comparison.pole_height_one_iff
#print axioms RicciVerification.Comparison.pole_height_neg_one_iff
#print axioms RicciVerification.Comparison.poleMap_range_compl
