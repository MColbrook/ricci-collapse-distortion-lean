module

public import RicciVerification.L1IntegerBoxVertical
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Concrete finite coordinate products and exact slab counts for actual
source integer boxes. Canonical finite products, injective source point
coordinates and elementary integer interval identities are reused. The
slabs will bound real right-generator boundaries, not an abstract proxy. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

def coordinateDecode {m : ℕ} (b : ((Fin m → ℤ) × (Fin m → ℤ)) × ℤ) : Point m :=
  ⟨b.1.1,b.1.2,b.2⟩

lemma coordinateDecode_injective (m : ℕ) : Function.Injective (@coordinateDecode m) := by
  intro a b he
  exact Prod.ext (Prod.ext (congrArg Point.x he) (congrArg Point.y he)) (congrArg Point.z he)

def coordinateProduct {m : ℕ} (X Y : Fin m → Finset ℤ) (Z : Finset ℤ) : Finset (Point m) :=
  (((Fintype.piFinset X).product (Fintype.piFinset Y)).product Z).image coordinateDecode

@[simp] theorem mem_coordinateProduct {m : ℕ} (X Y : Fin m → Finset ℤ) (Z : Finset ℤ) (q : Point m) :
    q ∈ coordinateProduct X Y Z ↔ (∀ i, q.x i ∈ X i) ∧ (∀ i, q.y i ∈ Y i) ∧ q.z ∈ Z := by
  constructor
  · intro hq
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    simp only [Finset.product_eq_sprod,Finset.mem_product,Fintype.mem_piFinset] at hb
    exact ⟨hb.1.1,hb.1.2,hb.2⟩
  · rintro ⟨hx,hy,hz⟩
    apply Finset.mem_image.mpr
    refine ⟨((q.x,q.y),q.z),?_,rfl⟩
    simp only [Finset.product_eq_sprod,Finset.mem_product,Fintype.mem_piFinset]
    exact ⟨⟨hx,hy⟩,hz⟩

/-- Exact cardinality of a genuine finite product in source coordinates. -/
theorem coordinateProduct_card {m : ℕ} (X Y : Fin m → Finset ℤ) (Z : Finset ℤ) :
    (coordinateProduct X Y Z).card=(∏ i, (X i).card)*(∏ i, (Y i).card)*Z.card := by
  rw [coordinateProduct,Finset.card_image_of_injective _ (coordinateDecode_injective m)]
  simp only [Finset.product_eq_sprod,Finset.card_product,Fintype.card_piFinset]

def signedInterval (r : ℕ) : Finset ℤ := Finset.Icc (-(r : ℤ)) (r : ℤ)
@[simp] theorem signedInterval_card (r : ℕ) : (signedInterval r).card=2*r+1 := by
  unfold signedInterval
  rw [Int.card_Icc]
  omega

def boundaryInterval (r : ℕ) : Finset ℤ := {(r : ℤ),-(r : ℤ)-1}
@[simp] theorem boundaryInterval_card (r : ℕ) : (boundaryInterval r).card=2 := by
  simp [boundaryInterval,show (r : ℤ) ≠ -(r : ℤ)-1 by omega]

lemma integerBox_eq_coordinateProduct (r : ℕ) : integerBox 2 r=
    coordinateProduct (fun _ => signedInterval r) (fun _ => signedInterval r) (signedInterval (r^2)) := by
  ext q
  rw [mem_integerBox,mem_coordinateProduct]
  simp only [signedInterval,Finset.mem_Icc,←abs_le,Nat.cast_pow]

def centralEndSlabs (r : ℕ) : Finset ℤ :=
  Finset.Icc (-(r : ℤ)^2-r) (-(r : ℤ)^2+r) ∪
    Finset.Icc ((r : ℤ)^2-r) ((r : ℤ)^2+r)

/-- Two genuine central end slabs have at most4r+2 integer levels. -/
theorem centralEndSlabs_card_le (r : ℕ) : (centralEndSlabs r).card ≤ 4*r+2 := by
  have hL : (Finset.Icc (-(r : ℤ)^2-r) (-(r : ℤ)^2+r)).card=2*r+1 := by rw [Int.card_Icc];omega
  have hU : (Finset.Icc ((r : ℤ)^2-r) ((r : ℤ)^2+r)).card=2*r+1 := by rw [Int.card_Icc];omega
  have h := Finset.card_union_le (Finset.Icc (-(r : ℤ)^2-r) (-(r : ℤ)^2+r))
    (Finset.Icc ((r : ℤ)^2-r) ((r : ℤ)^2+r))
  change _ ≤ 4*r+2
  dsimp [centralEndSlabs]
  rw [hL,hU] at h
  omega

/-- A real central interval membership change caused by an integer shift
of size at mostr is contained in the actual finite end slabs. -/
theorem interval_change_mem_centralEndSlabs (r : ℕ) (z t : ℤ) (ht : |t| ≤ (r : ℤ))
    (hChange : ¬(|z+t| ≤ (r : ℤ)^2 ↔ |z| ≤ (r : ℤ)^2)) : z ∈ centralEndSlabs r := by
  have hT := abs_le.mp ht
  have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg _
  have hL0 : 0 ≤ (r : ℤ)^2 := sq_nonneg _
  simp only [centralEndSlabs,Finset.mem_union,Finset.mem_Icc]
  simp only [abs_le] at hChange
  omega

def xBoundarySlab (j : Fin 2) (r : ℕ) : Finset (Point 2) :=
  coordinateProduct (fun i => if i=j then boundaryInterval r else signedInterval r)
    (fun _ => signedInterval r) (signedInterval (r^2))

def yBoundarySlab (j : Fin 2) (r : ℕ) : Finset (Point 2) :=
  coordinateProduct (fun _ => signedInterval r)
    (fun i => if i=j then boundaryInterval r else signedInterval r) (signedInterval (r^2+r))

def zBoundarySlabs (r : ℕ) : Finset (Point 2) :=
  coordinateProduct (fun _ => signedInterval r) (fun _ => signedInterval r) (centralEndSlabs r)

lemma xBoundarySlab_card (j : Fin 2) (r : ℕ) :
    (xBoundarySlab j r).card=2*(2*r+1)^3*(2*r^2+1) := by
  unfold xBoundarySlab
  rw [coordinateProduct_card]
  fin_cases j <;> simp [Fin.prod_univ_two] <;> ring

lemma yBoundarySlab_card (j : Fin 2) (r : ℕ) :
    (yBoundarySlab j r).card=2*(2*r+1)^3*(2*r^2+2*r+1) := by
  unfold yBoundarySlab
  rw [coordinateProduct_card]
  fin_cases j <;> simp [Fin.prod_univ_two] <;> ring

lemma zBoundarySlabs_card_le (r : ℕ) :
    (zBoundarySlabs r).card ≤ (2*r+1)^4*(4*r+2) := by
  unfold zBoundarySlabs
  rw [coordinateProduct_card]
  simp only [Fin.prod_univ_two,signedInterval_card]
  have h := Nat.mul_le_mul_left ((2*r+1)^4) (centralEndSlabs_card_le r)
  nlinarith only [h]

#print axioms coordinateProduct_card
#print axioms centralEndSlabs_card_le
#print axioms interval_change_mem_centralEndSlabs
#print axioms xBoundarySlab_card
#print axioms yBoundarySlab_card
#print axioms zBoundarySlabs_card_le

end
end RicciVerification.L1Perimeter
