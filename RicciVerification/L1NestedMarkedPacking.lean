module

public import RicciVerification.L1NestedInnerCells
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Exact finite marked-mass accounting on the CONSTRUCTED inner hierarchy.

Author: primary Codex AI. The actual nested nets/cells/labels are reused from
separately credited L1NestedBoundaryNets and L1NestedInnerCells. Canonical
finite sums, sum_range_add, group/fiber membership, casts and proof-producing
arithmetic retain the pinned Lean/Mathlib Apache 2.0 contributor notices,
including Johannes Hoelzl's finite sum interfaces.

The mass at a level is the actual sum of radius^5 over marked net points.
Fibers are literal intersections with constructed coarser cells. Their
complete sum is proved equal to the fine mass; it is not a partition premise.
A local fiber estimate with contraction theta and a second charged mark is
then summed, and exact finite-period telescoping gives the full marked mass
bound, retaining the top L levels. The half-contraction consequence is explicit.

The local geometric fiber estimate remains a formal hypothesis of this
ACCOUNTING lemma. No tilted-plane contraction, nonplanar-parent charge,
regularity, coherent stopping region, graph localization, or NY conclusion
is asserted here. Later applications must derive that local hypothesis from
actual finite-cut plane/error data and pay the displayed top-level mass.
Empty source sets, empty mark sets, L=0 and T=L are included. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1NestedMarkedPacking
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells
attribute [local instance] Classical.propDecidable

def nodeWeight (mark : ℕ → Point 2 → Prop) (j : ℕ) (p : Point 2) : ℝ :=
  if mark j p then (innerRadius j : ℝ)^5 else 0

def levelMass (B : Finset (Point 2)) (mark : ℕ → Point 2 → Prop) (j : ℕ) : ℝ :=
  ∑p∈innerNet B j,nodeWeight mark j p

def fiberMass (B : Finset (Point 2)) (mark : ℕ → Point 2 → Prop)
    (j J : ℕ) (a : Point 2) : ℝ :=
  ∑p∈innerNet B j,if p∈innerCluster B J a then nodeWeight mark j p else 0

theorem nodeWeight_nonneg (mark : ℕ → Point 2 → Prop) (j : ℕ) (p : Point 2) :
    0≤nodeWeight mark j p := by unfold nodeWeight;split_ifs <;> positivity

theorem levelMass_nonneg (B : Finset (Point 2)) (mark : ℕ → Point 2 → Prop) (j : ℕ) :
    0≤levelMass B mark j := Finset.sum_nonneg (fun p _ => nodeWeight_nonneg mark j p)

theorem fiberMass_nonneg (B : Finset (Point 2)) (mark : ℕ → Point 2 → Prop)
    (j J : ℕ) (a : Point 2) : 0≤fiberMass B mark j J a := by
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact nodeWeight_nonneg mark j p
  · exact le_rfl

/-- The coarser cells are the actual constructed label fibers. -/
theorem sum_fiberMass (B : Finset (Point 2)) (mark : ℕ → Point 2 → Prop) (j J : ℕ) :
    (∑a∈innerNet B J,fiberMass B mark j J a)=levelMass B mark j := by
  unfold fiberMass levelMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  have hpB : p∈B := innerNet_subset B j hp
  let a : InnerVertex B J := innerLabel B J ⟨p,hpB⟩
  have ha : a.val∈innerNet B J := a.property
  have hmem (q : Point 2) : p∈innerCluster B J q ↔ q=a.val := by
    constructor
    · intro h
      obtain ⟨_hp,he⟩ := (mem_innerCluster B J q p).mp h
      exact he.symm
    · intro h
      subst q
      exact (mem_innerCluster B J a.val p).mpr ⟨hpB,rfl⟩
  simp [hmem,ha]

/-- Local geometric bounds sum through literal actual hierarchy fibers. -/
theorem level_recurrence (B : Finset (Point 2)) (mark charged : ℕ → Point 2 → Prop)
    (j L : ℕ) (theta C : ℝ)
    (hf : ∀a∈innerNet B (j+L),fiberMass B mark j (j+L) a≤
      theta*nodeWeight mark (j+L) a+C*nodeWeight charged (j+L) a) :
    levelMass B mark j≤theta*levelMass B mark (j+L)+C*levelMass B charged (j+L) := by
  rw [←sum_fiberMass B mark j (j+L)]
  calc
    _ ≤ ∑a∈innerNet B (j+L),
        (theta*nodeWeight mark (j+L) a+C*nodeWeight charged (j+L) a) :=
      Finset.sum_le_sum (fun a ha => hf a ha)
    _=theta*levelMass B mark (j+L)+C*levelMass B charged (j+L) := by
      simp only [levelMass,Finset.sum_add_distrib,Finset.mul_sum]

theorem shifted_sum_le_total (f : ℕ → ℝ) (hf : ∀j,0≤f j)
    (T L : ℕ) (hL : L≤T) :
    (∑j∈Finset.range (T-L),f (j+L))≤∑j∈Finset.range T,f j := by
  have he : L+(T-L)=T := by omega
  have hs := Finset.sum_range_add f L (T-L)
  rw [he] at hs
  have hcomm : (∑j∈Finset.range (T-L),f (L+j))=
      ∑j∈Finset.range (T-L),f (j+L) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_comm L j]
  rw [hcomm] at hs
  have hfirst : 0≤∑j∈Finset.range L,f j := Finset.sum_nonneg (fun j _ => hf j)
  linarith only [hs,hfirst]

/-- Exact finite telescoping: the top L levels are retained explicitly. -/
theorem finite_period_accounting (f g : ℕ → ℝ) (hf : ∀j,0≤f j) (hg : ∀j,0≤g j)
    (T L : ℕ) (hL : L≤T) (theta C : ℝ) (htheta : 0≤theta) (hC : 0≤C)
    (hrec : ∀j∈Finset.range (T-L),f j≤theta*f (j+L)+C*g (j+L)) :
    (1-theta)*(∑j∈Finset.range T,f j)≤
      (∑j∈Finset.range L,f ((T-L)+j))+C*(∑j∈Finset.range T,g j) := by
  have hs : (∑j∈Finset.range (T-L),f j)≤
      theta*(∑j∈Finset.range (T-L),f (j+L))+
        C*(∑j∈Finset.range (T-L),g (j+L)) := by
    calc
      _ ≤ ∑j∈Finset.range (T-L),(theta*f (j+L)+C*g (j+L)) :=
        Finset.sum_le_sum (fun j hj => hrec j hj)
      _=_ := by simp only [Finset.sum_add_distrib,Finset.mul_sum]
  have hshiftF := mul_le_mul_of_nonneg_left (shifted_sum_le_total f hf T L hL) htheta
  have hshiftG := mul_le_mul_of_nonneg_left (shifted_sum_le_total g hg T L hL) hC
  have he : (T-L)+L=T := by omega
  have hsplit := Finset.sum_range_add f (T-L) L
  rw [he] at hsplit
  linarith only [hs,hshiftF,hshiftG,hsplit]

/-- All sums in this conditional accounting theorem are actual constructed net masses. -/
theorem hierarchy_period_packing (B : Finset (Point 2))
    (mark charged : ℕ → Point 2 → Prop) (T L : ℕ) (hL : L≤T)
    (theta C : ℝ) (htheta : 0≤theta) (hC : 0≤C)
    (hf : ∀j∈Finset.range (T-L),∀a∈innerNet B (j+L),
      fiberMass B mark j (j+L) a≤
        theta*nodeWeight mark (j+L) a+C*nodeWeight charged (j+L) a) :
    (1-theta)*(∑j∈Finset.range T,levelMass B mark j)≤
      (∑j∈Finset.range L,levelMass B mark ((T-L)+j))+
        C*(∑j∈Finset.range T,levelMass B charged j) := by
  apply finite_period_accounting (levelMass B mark) (levelMass B charged)
    (levelMass_nonneg B mark) (levelMass_nonneg B charged) T L hL theta C htheta hC
  intro j hj
  exact level_recurrence B mark charged j L theta C (hf j hj)

theorem hierarchy_half_packing (B : Finset (Point 2))
    (mark charged : ℕ → Point 2 → Prop) (T L : ℕ) (hL : L≤T)
    (C : ℝ) (hC : 0≤C)
    (hf : ∀j∈Finset.range (T-L),∀a∈innerNet B (j+L),
      fiberMass B mark j (j+L) a≤
        (1/2 : ℝ)*nodeWeight mark (j+L) a+C*nodeWeight charged (j+L) a) :
    (∑j∈Finset.range T,levelMass B mark j)≤
      2*(∑j∈Finset.range L,levelMass B mark ((T-L)+j))+
        2*C*(∑j∈Finset.range T,levelMass B charged j) := by
  have h := hierarchy_period_packing B mark charged T L hL (1/2) C (by norm_num) hC hf
  linarith only [h]

end
end RicciVerification.L1NestedMarkedPacking

#print axioms RicciVerification.L1NestedMarkedPacking.nodeWeight
#print axioms RicciVerification.L1NestedMarkedPacking.levelMass
#print axioms RicciVerification.L1NestedMarkedPacking.fiberMass
#print axioms RicciVerification.L1NestedMarkedPacking.nodeWeight_nonneg
#print axioms RicciVerification.L1NestedMarkedPacking.levelMass_nonneg
#print axioms RicciVerification.L1NestedMarkedPacking.fiberMass_nonneg
#print axioms RicciVerification.L1NestedMarkedPacking.sum_fiberMass
#print axioms RicciVerification.L1NestedMarkedPacking.level_recurrence
#print axioms RicciVerification.L1NestedMarkedPacking.shifted_sum_le_total
#print axioms RicciVerification.L1NestedMarkedPacking.finite_period_accounting
#print axioms RicciVerification.L1NestedMarkedPacking.hierarchy_period_packing
#print axioms RicciVerification.L1NestedMarkedPacking.hierarchy_half_packing
