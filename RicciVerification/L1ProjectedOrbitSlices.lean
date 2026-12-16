module

public import RicciVerification.L1SourceAxisSlices

/-! Finite cut slices on any source-group integer orbit whose horizontal
projection is nonzero. Arbitrary central drift is allowed, so these are
not all asserted to be horizontal lines. Coordinate homomorphisms and
finite preimages reuse the pinned Mathlib proofs attributed upstream. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RicciVerification.Lattice
noncomputable section

 theorem projected_orbit_injective_of_x {m : ℕ} (a g : Point m) (j : Fin m)
    (hj : g.x j≠0) : Function.Injective (fun n : ℤ => a*g^n) := by
  intro n k h
  have hc := congrArg (fun p : Point m => p.x j) h
  simp only [mul_x,sourcePoint_x_zpow] at hc
  exact mul_right_cancel₀ hj (add_left_cancel hc)

 theorem projected_orbit_injective_of_y {m : ℕ} (a g : Point m) (j : Fin m)
    (hj : g.y j≠0) : Function.Injective (fun n : ℤ => a*g^n) := by
  intro n k h
  have hc := congrArg (fun p : Point m => p.y j) h
  simp only [mul_y,sourcePoint_y_zpow] at hc
  exact mul_right_cancel₀ hj (add_left_cancel hc)

 theorem projected_orbit_injective {m : ℕ} (a g : Point m)
    (hg : g.x≠0 ∨ g.y≠0) : Function.Injective (fun n : ℤ => a*g^n) := by
  rcases hg with hx|hy
  · obtain ⟨j,hj⟩ : ∃j,g.x j≠0 := by
      by_contra h
      push_neg at h
      exact hx (funext h)
    exact projected_orbit_injective_of_x a g j hj
  · obtain ⟨j,hj⟩ : ∃j,g.y j≠0 := by
      by_contra h
      push_neg at h
      exact hy (funext h)
    exact projected_orbit_injective_of_y a g j hj

 def projectedOrbitSlice {m : ℕ} (A : Finset (Point m)) (a g : Point m)
    (hg : g.x≠0 ∨ g.y≠0) : Finset ℤ :=
    A.preimage (fun n : ℤ => a*g^n) (projected_orbit_injective a g hg).injOn

 theorem mem_projectedOrbitSlice {m : ℕ} (A : Finset (Point m)) (a g : Point m)
    (hg : g.x≠0 ∨ g.y≠0) (n : ℤ) :
    n∈projectedOrbitSlice A a g hg ↔ a*g^n∈A := by
  simp only [projectedOrbitSlice,Finset.mem_preimage]

 theorem projected_orbit_preimage_finite {m : ℕ} (A : Finset (Point m)) (a g : Point m)
    (hg : g.x≠0 ∨ g.y≠0) : ({n : ℤ | a*g^n∈A} : Set ℤ).Finite := by
  exact Set.Finite.preimage (projected_orbit_injective a g hg).injOn A.finite_toSet

end
end RicciVerification.Lattice

#print axioms RicciVerification.Lattice.projected_orbit_injective_of_x
#print axioms RicciVerification.Lattice.projected_orbit_injective_of_y
#print axioms RicciVerification.Lattice.projected_orbit_injective
#print axioms RicciVerification.Lattice.projectedOrbitSlice
#print axioms RicciVerification.Lattice.mem_projectedOrbitSlice
#print axioms RicciVerification.Lattice.projected_orbit_preimage_finite
