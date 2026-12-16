module

public import RicciVerification.L1ProjectedOrbitSlices
import Mathlib.Tactic.Ring

/-! Balanced integer one-parameter subgroups in every projected direction.
The factor two makes the quadratic central correction integral for all
integer direction vectors. The exact group law and power formula are
proved, including negative parameters. No continuum kinematic formula
or corona estimate is asserted. Pinned Mathlib sum, ring and group-hom
proof infrastructure is reused with its original Apache2 attribution. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped BigOperators
namespace RicciVerification.Lattice
noncomputable section

 def balancedOrbitPoint {m : ℕ} (u v : Fin m → ℤ) (n : ℤ) : Point m :=
    ⟨fun j => 2*n*u j,fun j => 2*n*v j,2*n*n*(∑j,u j*v j)⟩

 theorem balancedOrbitPoint_zero {m : ℕ} (u v : Fin m → ℤ) :
    balancedOrbitPoint u v 0=1 := by
  apply Point.ext
  · funext j;simp [balancedOrbitPoint]
  · funext j;simp [balancedOrbitPoint]
  · simp [balancedOrbitPoint]

 theorem balancedOrbitPoint_add {m : ℕ} (u v : Fin m → ℤ) (n k : ℤ) :
    balancedOrbitPoint u v (n+k)=balancedOrbitPoint u v n*balancedOrbitPoint u v k := by
  apply Point.ext
  · funext j;change 2*(n+k)*u j=2*n*u j+2*k*u j;ring
  · funext j;change 2*(n+k)*v j=2*n*v j+2*k*v j;ring
  · change 2*(n+k)*(n+k)*(∑j,u j*v j)=
      2*n*n*(∑j,u j*v j)+2*k*k*(∑j,u j*v j)+∑j,(2*n*u j)*(2*k*v j)
    have he : (∑j,(2*n*u j)*(2*k*v j))=4*n*k*(∑j,u j*v j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    ring

 def balancedOrbitHom {m : ℕ} (u v : Fin m → ℤ) : Multiplicative ℤ →* Point m where
  toFun q := balancedOrbitPoint u v q.toAdd
  map_one' := balancedOrbitPoint_zero u v
  map_mul' n k := balancedOrbitPoint_add u v n.toAdd k.toAdd

 def balancedStep {m : ℕ} (u v : Fin m → ℤ) : Point m := balancedOrbitPoint u v 1

 theorem balancedStep_zpow {m : ℕ} (u v : Fin m → ℤ) (n : ℤ) :
    balancedStep u v^n=balancedOrbitPoint u v n := by
  have h := (balancedOrbitHom u v).map_zpow (Multiplicative.ofAdd (1 : ℤ)) n
  change balancedOrbitPoint u v ((Multiplicative.ofAdd (1 : ℤ))^n).toAdd=
    balancedStep u v^n at h
  simpa only [toAdd_zpow,toAdd_ofAdd,Int.zsmul_eq_mul,mul_one] using h.symm

 theorem balancedStep_projection_nonzero {m : ℕ} (u v : Fin m → ℤ)
    (huv : u≠0 ∨ v≠0) : (balancedStep u v).x≠0 ∨ (balancedStep u v).y≠0 := by
  rcases huv with hu|hv
  · left
    intro hx
    apply hu
    funext j
    have he := congrFun hx j
    change 2*1*u j=0 at he
    change u j=0
    omega
  · right
    intro hy
    apply hv
    funext j
    have he := congrFun hy j
    change 2*1*v j=0 at he
    change v j=0
    omega

 theorem balanced_orbit_injective {m : ℕ} (a : Point m) (u v : Fin m → ℤ)
    (huv : u≠0 ∨ v≠0) : Function.Injective (fun n : ℤ => a*balancedStep u v^n) := by
  exact projected_orbit_injective a (balancedStep u v) (balancedStep_projection_nonzero u v huv)

 theorem balancedOrbitPoint_central_balance {m : ℕ} (u v : Fin m → ℤ) (n : ℤ) :
    2*(balancedOrbitPoint u v n).z=
      ∑j,(balancedOrbitPoint u v n).x j*(balancedOrbitPoint u v n).y j := by
  change 2*(2*n*n*(∑j,u j*v j))=∑j,(2*n*u j)*(2*n*v j)
  calc
    _ = (4*n*n)*(∑j,u j*v j) := by ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

end
end RicciVerification.Lattice

#print axioms RicciVerification.Lattice.balancedOrbitPoint
#print axioms RicciVerification.Lattice.balancedOrbitPoint_zero
#print axioms RicciVerification.Lattice.balancedOrbitPoint_add
#print axioms RicciVerification.Lattice.balancedOrbitHom
#print axioms RicciVerification.Lattice.balancedStep
#print axioms RicciVerification.Lattice.balancedStep_zpow
#print axioms RicciVerification.Lattice.balancedStep_projection_nonzero
#print axioms RicciVerification.Lattice.balanced_orbit_injective
#print axioms RicciVerification.Lattice.balancedOrbitPoint_central_balance
