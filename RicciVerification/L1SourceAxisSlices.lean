module

public import RicciVerification.LatticeBalls
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Finset.Preimage

/-! Actual finite integer slices of a source cut along signed horizontal
orbits. Coordinate homomorphisms prove injectivity for all integer powers,
including negative powers. The finite preimage is a constructed cut, not
an assumption. This follows an explicitly identified, unexecuted AI draft
from the mathematical_review role; the primary agent kernel-checks it.
Canonical homomorphism, type-tag and finite-preimage proofs are reused
from pinned Mathlib with its original Apache2 author attributions.
Only signed-generator directions are asserted here, not a corona theorem. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Lattice
noncomputable section

 def sourceXCoordinateHom {m : ℕ} (j : Fin m) : Point m →* Multiplicative ℤ where
  toFun p := Multiplicative.ofAdd (p.x j)
  map_one' := rfl
  map_mul' _ _ := rfl

 def sourceYCoordinateHom {m : ℕ} (j : Fin m) : Point m →* Multiplicative ℤ where
  toFun p := Multiplicative.ofAdd (p.y j)
  map_one' := rfl
  map_mul' _ _ := rfl

 theorem sourcePoint_x_zpow {m : ℕ} (p : Point m) (n : ℤ) (j : Fin m) :
    (p^n).x j=n*p.x j := by
  have h := congrArg (fun q : Multiplicative ℤ => q.toAdd)
    ((sourceXCoordinateHom j).map_zpow p n)
  change (p^n).x j=((Multiplicative.ofAdd (p.x j))^n).toAdd at h
  simpa only [toAdd_zpow,toAdd_ofAdd,Int.zsmul_eq_mul] using h

 theorem sourcePoint_y_zpow {m : ℕ} (p : Point m) (n : ℤ) (j : Fin m) :
    (p^n).y j=n*p.y j := by
  have h := congrArg (fun q : Multiplicative ℤ => q.toAdd)
    ((sourceYCoordinateHom j).map_zpow p n)
  change (p^n).y j=((Multiplicative.ofAdd (p.y j))^n).toAdd at h
  simpa only [toAdd_zpow,toAdd_ofAdd,Int.zsmul_eq_mul] using h

 theorem source_axis_orbit_injective {m : ℕ} (a : Point m) (s : Letter m) :
    Function.Injective (fun n : ℤ => a*s.value^n) := by
  intro n k h
  cases s with
  | xPos j =>
    have hc := congrArg (fun p : Point m => p.x j) h
    simpa [sourcePoint_x_zpow,Letter.value] using hc
  | xNeg j =>
    have hc := congrArg (fun p : Point m => p.x j) h
    simpa [sourcePoint_x_zpow,Letter.value] using hc
  | yPos j =>
    have hc := congrArg (fun p : Point m => p.y j) h
    simpa [sourcePoint_y_zpow,Letter.value] using hc
  | yNeg j =>
    have hc := congrArg (fun p : Point m => p.y j) h
    simpa [sourcePoint_y_zpow,Letter.value] using hc

 def sourceAxisSlice {m : ℕ} (A : Finset (Point m)) (a : Point m) (s : Letter m) : Finset ℤ :=
    A.preimage (fun n : ℤ => a*s.value^n) (source_axis_orbit_injective a s).injOn

 theorem mem_sourceAxisSlice {m : ℕ} (A : Finset (Point m)) (a : Point m)
    (s : Letter m) (n : ℤ) : n∈sourceAxisSlice A a s ↔ a*s.value^n∈A := by
  simp only [sourceAxisSlice,Finset.mem_preimage]

 theorem source_axis_preimage_finite {m : ℕ} (A : Finset (Point m)) (a : Point m) (s : Letter m) :
    ({n : ℤ | a*s.value^n∈A} : Set ℤ).Finite := by
  exact Set.Finite.preimage (source_axis_orbit_injective a s).injOn A.finite_toSet

end
end RicciVerification.Lattice

#print axioms RicciVerification.Lattice.sourceXCoordinateHom
#print axioms RicciVerification.Lattice.sourceYCoordinateHom
#print axioms RicciVerification.Lattice.sourcePoint_x_zpow
#print axioms RicciVerification.Lattice.sourcePoint_y_zpow
#print axioms RicciVerification.Lattice.source_axis_orbit_injective
#print axioms RicciVerification.Lattice.sourceAxisSlice
#print axioms RicciVerification.Lattice.mem_sourceAxisSlice
#print axioms RicciVerification.Lattice.source_axis_preimage_finite