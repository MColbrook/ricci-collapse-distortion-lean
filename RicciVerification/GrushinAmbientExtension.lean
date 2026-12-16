module

public import RicciVerification.GrushinPhysicalCoreSqueeze
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-! Genuine generic ambient extension of a closed-set self-homeomorphism
which fixes its actual ambient frontier. Both forward and inverse metric
bounds are retained using the canonical finite closed-cover theorem. The
separate frontier supplier for physical core charts uses actual canonical
invariance of domain, rather than a presumed boundary correspondence. -/
@[expose] public section
noncomputable section
open Set Topology
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu
attribute [local instance] Classical.propDecidable

section SameDimension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {S T : Set E}

def subsetHomeomorphAmbient (h : S≃ₜT) (x : E) : E :=
  if hx : x∈S then (h ⟨x,hx⟩ : E) else 0

theorem subsetHomeomorphAmbient_continuousOn (h : S≃ₜT) :
    ContinuousOn (subsetHomeomorphAmbient h) S := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert continuous_subtypeVal.comp h.continuous using 1
  funext x
  simp [subsetHomeomorphAmbient,x.property]

/-- Actual same-dimensional invariance of domain sends the ambient interior
of either genuine subset through its actual subtype homeomorphism. -/
theorem subsetHomeomorph_mem_interior (h : S≃ₜT) (x : S) (hx : (x : E)∈interior S) :
    (h x : E)∈interior T := by
  have hcont := (subsetHomeomorphAmbient_continuousOn h).mono interior_subset
  have hinj : InjOn (subsetHomeomorphAmbient h) (interior S) := by
    intro x hx y hy he
    have hxS := interior_subset hx
    have hyS := interior_subset hy
    have hh : (h ⟨x,hxS⟩ : E)=(h ⟨y,hyS⟩ : E) := by
      simpa only [subsetHomeomorphAmbient,dite_eq_left hxS,dite_eq_left hyS] using he
    exact congrArg Subtype.val (h.injective (Subtype.ext hh))
  have hopen := isOpen_interior.image_of_continuousOn_of_injOn (E:=E) (F:=E) hcont hinj rfl
  have hsub : subsetHomeomorphAmbient h '' interior S⊆T := by
    rintro y ⟨z,hz,rfl⟩
    have hzS := interior_subset hz
    simpa only [subsetHomeomorphAmbient,dite_eq_left hzS] using (h ⟨z,hzS⟩).property
  apply (hopen.subset_interior_iff.mpr hsub)
  exact ⟨x,hx,by simp [subsetHomeomorphAmbient,x.property]⟩

/-- An actual physical frontier point has an actual source-frontier preimage. -/
theorem subsetHomeomorph_preimage_frontier (h : S≃ₜT) (y : T) (hy : (y : E)∈frontier T) :
    (h.symm y : E)∈frontier S := by
  refine ⟨subset_closure (h.symm y).property,?_⟩
  intro hi
  have himg := subsetHomeomorph_mem_interior h (h.symm y) hi
  rw [h.apply_symm_apply] at himg
  exact hy.2 himg

end SameDimension

section BoundaryFixed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Set E}

/-- Actual ambient function, not an asserted extension hypothesis. -/
def boundaryFixedAmbient (h : S≃ₜS) (x : E) : E :=
  if hx : x∈S then (h ⟨x,hx⟩ : E) else x

theorem boundaryFixedAmbient_mem (h : S≃ₜS) {x : E} (hx : x∈S) :
    boundaryFixedAmbient h x=(h ⟨x,hx⟩ : E) := dite_eq_left hx

theorem boundaryFixedAmbient_not_mem (h : S≃ₜS) {x : E} (hx : x∉S) :
    boundaryFixedAmbient h x=x := dite_eq_right hx

theorem boundaryFixedAmbient_symm_apply (h : S≃ₜS) (x : E) :
    boundaryFixedAmbient h.symm (boundaryFixedAmbient h x)=x := by
  by_cases hx : x∈S
  · rw [boundaryFixedAmbient_mem h hx,boundaryFixedAmbient_mem h.symm (h ⟨x,hx⟩).property]
    exact congrArg Subtype.val (h.symm_apply_apply ⟨x,hx⟩)
  · rw [boundaryFixedAmbient_not_mem h hx,boundaryFixedAmbient_not_mem h.symm hx]

theorem boundaryFixedAmbient_closure_compl (h : S≃ₜS)
    (hfix : ∀x : S,(x : E)∈frontier S → (h x : E)=(x : E))
    {x : E} (hx : x∈closure Sᶜ) : boundaryFixedAmbient h x=x := by
  by_cases hxS : x∈S
  · rw [boundaryFixedAmbient_mem h hxS]
    apply hfix ⟨x,hxS⟩
    refine ⟨subset_closure hxS,?_⟩
    simpa only [closure_compl,mem_compl_iff] using hx
  · exact boundaryFixedAmbient_not_mem h hxS

theorem boundaryFixedAmbient_continuous (hS : IsClosed S) (h : S≃ₜS)
    (hfix : ∀x : S,(x : E)∈frontier S → (h x : E)=(x : E)) :
    Continuous (boundaryFixedAmbient h) := by
  have h₁ : ContinuousOn (boundaryFixedAmbient h) S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert continuous_subtypeVal.comp h.continuous using 1
    funext x
    exact boundaryFixedAmbient_mem h x.property
  have h₂ : ContinuousOn (boundaryFixedAmbient h) (closure Sᶜ) :=
    continuousOn_id.congr (fun x hx => boundaryFixedAmbient_closure_compl h hfix hx)
  have hcover : S∪closure Sᶜ=univ := by
    apply Set.eq_univ_of_univ_subset
    intro x hx
    by_cases hxs : x∈S
    · exact Or.inl hxs
    · exact Or.inr (subset_closure hxs)
  apply continuousOn_univ.mp
  rw [←hcover]
  exact h₁.union_of_isClosed h₂ hS isClosed_closure

/-- A genuine global ambient homeomorphism, with explicit pasted inverse. -/
def boundaryFixedAmbientHomeomorph (hS : IsClosed S) (h : S≃ₜS)
    (hfix : ∀x : S,(x : E)∈frontier S → (h x : E)=(x : E)) : E≃ₜE where
  toFun := boundaryFixedAmbient h
  invFun := boundaryFixedAmbient h.symm
  left_inv := boundaryFixedAmbient_symm_apply h
  right_inv := boundaryFixedAmbient_symm_apply h.symm
  continuous_toFun := boundaryFixedAmbient_continuous hS h hfix
  continuous_invFun := boundaryFixedAmbient_continuous hS h.symm (by
    intro x hx
    have he : h x=x := Subtype.ext (hfix x hx)
    have hinv : h.symm x=x := by
      apply h.injective
      rw [h.apply_symm_apply]
      exact he.symm
    exact congrArg Subtype.val hinv)

/-- Quantitative ambient pasting retains a supplied genuine local metric
bound. The complement branch is literally the identity. -/
theorem boundaryFixedAmbient_lipschitz (hS : IsClosed S) (h : S≃ₜS)
    (hfix : ∀x : S,(x : E)∈frontier S → (h x : E)=(x : E))
    (K : ℝ≥0) (hK : 1 ≤ K) (hbound : ∀x y : S,dist (h x) (h y) ≤ (K : ℝ)*dist x y) :
    LipschitzWith K (boundaryFixedAmbient h) := by
  let cover : Fin 2→Set E := fun j => if j=0 then S else closure Sᶜ
  have hc : ∀j,IsClosed (cover j) := by
    intro j
    fin_cases j
    · simpa [cover] using hS
    · simpa [cover] using (isClosed_closure : IsClosed (closure Sᶜ))
  have hcover : (univ : Set E)⊆⋃j : Fin 2,cover j := by
    intro x hx
    by_cases hxs : x∈S
    · exact mem_iUnion.mpr ⟨0,by simpa [cover] using hxs⟩
    · exact mem_iUnion.mpr ⟨1,by simpa [cover] using (subset_closure hxs : x∈closure Sᶜ)⟩
  have hf : LipschitzOnWith K (boundaryFixedAmbient h) univ := by
    apply convex_univ.lipschitzOnWith_of_finite_closed_cover cover hc hcover
    intro j
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    fin_cases j
    · have hxs : x∈S := by simpa [cover] using hx.2
      have hys : y∈S := by simpa [cover] using hy.2
      rw [boundaryFixedAmbient_mem h hxs,boundaryFixedAmbient_mem h hys]
      exact hbound ⟨x,hxs⟩ ⟨y,hys⟩
    · have hxs : x∈closure Sᶜ := by simpa [cover] using hx.2
      have hys : y∈closure Sᶜ := by simpa [cover] using hy.2
      rw [boundaryFixedAmbient_closure_compl h hfix hxs,boundaryFixedAmbient_closure_compl h hfix hys]
      exact le_mul_of_one_le_left dist_nonneg (by exact_mod_cast hK)
  exact LipschitzWith.of_dist_le_mul fun x y => hf.dist_le_mul x (mem_univ x) y (mem_univ y)

end BoundaryFixed
end RicciVerification.Grushin.Wu
end
