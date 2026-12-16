module

public import RicciVerification.LatticeBalls
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Exact integer dilations for the actual source lattice group. Horizontal
coordinates scale by k and the central coordinate by k squared. The group
homomorphism, composition and nonzero-scale injectivity are proved for
all integer scales and all ranks. Concrete group laws are reused from
LatticeBalls; pinned Mathlib finite sums, ring and cancellation retain
original author and Apache2 attribution. No tiling or compactness theorem
is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset
open scoped BigOperators
namespace RicciVerification.Lattice
noncomputable section

 def integerDilate {m : ℕ} (k : ℤ) (p : Point m) : Point m :=
    ⟨fun j => k*p.x j,fun j => k*p.y j,k*k*p.z⟩

 theorem integerDilate_one {m : ℕ} (k : ℤ) : integerDilate k (1 : Point m)=1 := by
  apply Point.ext
  · funext j;simp [integerDilate]
  · funext j;simp [integerDilate]
  · simp [integerDilate]

 theorem integerDilate_mul {m : ℕ} (k : ℤ) (p q : Point m) :
    integerDilate k (p*q)=integerDilate k p*integerDilate k q := by
  apply Point.ext
  · funext j;change k*(p.x j+q.x j)=k*p.x j+k*q.x j;ring
  · funext j;change k*(p.y j+q.y j)=k*p.y j+k*q.y j;ring
  · change k*k*(p.z+q.z+∑j,p.x j*q.y j)=
      k*k*p.z+k*k*q.z+∑j,(k*p.x j)*(k*q.y j)
    have hs : (∑j,(k*p.x j)*(k*q.y j))=k*k*(∑j,p.x j*q.y j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hs]
    ring

 def integerDilationHom (m : ℕ) (k : ℤ) : Point m →* Point m where
  toFun p := integerDilate k p
  map_one' := integerDilate_one k
  map_mul' p q := integerDilate_mul k p q

 theorem integerDilate_comp {m : ℕ} (k l : ℤ) (p : Point m) :
    integerDilate k (integerDilate l p)=integerDilate (k*l) p := by
  apply Point.ext
  · funext j;change k*(l*p.x j)=(k*l)*p.x j;ring
  · funext j;change k*(l*p.y j)=(k*l)*p.y j;ring
  · change k*k*(l*l*p.z)=(k*l)*(k*l)*p.z
    ring

 theorem integerDilate_injective {m : ℕ} {k : ℤ} (hk : k≠0) :
    Function.Injective (integerDilate (m := m) k) := by
  intro p q h
  apply Point.ext
  · funext j
    have he := congrArg (fun a : Point m => a.x j) h
    change k*p.x j=k*q.x j at he
    exact mul_left_cancel₀ hk he
  · funext j
    have he := congrArg (fun a : Point m => a.y j) h
    change k*p.y j=k*q.y j at he
    exact mul_left_cancel₀ hk he
  · have he := congrArg (fun a : Point m => a.z) h
    change (k*k)*p.z=(k*k)*q.z at he
    exact mul_left_cancel₀ (mul_ne_zero hk hk) he

end
end RicciVerification.Lattice

#print axioms RicciVerification.Lattice.integerDilate
#print axioms RicciVerification.Lattice.integerDilate_one
#print axioms RicciVerification.Lattice.integerDilate_mul
#print axioms RicciVerification.Lattice.integerDilationHom
#print axioms RicciVerification.Lattice.integerDilate_comp
#print axioms RicciVerification.Lattice.integerDilate_injective
