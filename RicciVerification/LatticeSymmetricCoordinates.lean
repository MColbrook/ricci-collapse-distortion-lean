module

public import RicciVerification.LatticeBalancedDirections
import Mathlib.Tactic.Ring

/-! Exact doubled symmetric central coordinates for the actual source
lattice law. Balanced right orbits have affine central coordinate in this
chart. Doubling keeps all coordinates integral. This is algebra only,
without continuum direction measure, compactness or classification.
Pinned Mathlib ring/finite-sum proofs retain their author/Apache2 notices. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset
open scoped BigOperators
namespace RicciVerification.Lattice
noncomputable section

 def doubledSymmetricZ {m : ℕ} (p : Point m) : ℤ := 2*p.z-∑j,p.x j*p.y j

 theorem doubledSymmetricZ_mul {m : ℕ} (h k : Point m) :
    doubledSymmetricZ (h*k)=doubledSymmetricZ h+doubledSymmetricZ k+
      ∑j,(h.x j*k.y j-h.y j*k.x j) := by
  have hprod : (∑j,(h.x j+k.x j)*(h.y j+k.y j))=
      (∑j,h.x j*h.y j)+(∑j,k.x j*k.y j)+
        (∑j,h.x j*k.y j)+(∑j,h.y j*k.x j) := by
    calc
      _ = ∑j,(h.x j*h.y j+k.x j*k.y j+h.x j*k.y j+h.y j*k.x j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib]
  simp only [doubledSymmetricZ,mul_x,mul_y,mul_z,hprod,Finset.sum_sub_distrib]
  ring

 theorem doubledSymmetricZ_balanced {m : ℕ} (u v : Fin m → ℤ) (n : ℤ) :
    doubledSymmetricZ (balancedOrbitPoint u v n)=0 := by
  exact sub_eq_zero.mpr (balancedOrbitPoint_central_balance u v n)

 theorem doubledSymmetricZ_right_balanced {m : ℕ} (a : Point m)
    (u v : Fin m → ℤ) (n : ℤ) :
    doubledSymmetricZ (a*balancedStep u v^n)=doubledSymmetricZ a+
      2*n*(∑j,(a.x j*v j-a.y j*u j)) := by
  rw [balancedStep_zpow,doubledSymmetricZ_mul,doubledSymmetricZ_balanced]
  have he : (∑j,(a.x j*(2*n*v j)-a.y j*(2*n*u j)))=
      2*n*(∑j,(a.x j*v j-a.y j*u j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simpa only [balancedOrbitPoint,zero_add,add_zero] using congrArg (fun z : ℤ => doubledSymmetricZ a+z) he

end
end RicciVerification.Lattice

#print axioms RicciVerification.Lattice.doubledSymmetricZ
#print axioms RicciVerification.Lattice.doubledSymmetricZ_mul
#print axioms RicciVerification.Lattice.doubledSymmetricZ_balanced
#print axioms RicciVerification.Lattice.doubledSymmetricZ_right_balanced
