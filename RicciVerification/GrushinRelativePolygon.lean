module

public import RicciVerification.GrushinCoreBox

/-! Finite composition of actual bilipschitz maps with prescribed support.
All maps fix the complement of the same open set. This property is retained
under inversion and composition, with finite quantitative metric constants.
The polygon boundary parametrization argument is adapted from Tau Ceti
Geometry.Polygon.AmbientIsotopy (2026 contributors, Apache-2.0), exact pinned
commit c7c4564a2d2b8569c6b0b754ab2de02515355909. -/
@[expose] public section
noncomputable section
open Set Function AffineMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Grushin.Wu
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An actual quantitative ambient realization, fixing the whole complement
of the specified support and taking exactly one set onto the other. -/
def HasRelativeRealization (U A B : Set V) : Prop :=
  ∃T : V≃ₜV, ∃C : ℝ, 1≤C ∧
    (∀x y,dist (T x) (T y)≤C*dist x y ∧ dist x y≤C*dist (T x) (T y)) ∧
    (∀x∉U,T x=x) ∧ T '' A=B

namespace HasRelativeRealization
variable {U A B D : Set V}

theorem refl (U A : Set V) : HasRelativeRealization U A A :=
  ⟨Homeomorph.refl V,1,by norm_num,by simp,by simp,by simp⟩

theorem symm (h : HasRelativeRealization U A B) : HasRelativeRealization U B A := by
  obtain ⟨T,C,hC,hCb,hfix,hT⟩ := h
  refine ⟨T.symm,C,hC,?_,?_,?_⟩
  · intro x y
    have hh := hCb (T.symm x) (T.symm y)
    simpa only [Homeomorph.apply_symm_apply] using And.intro hh.2 hh.1
  · intro x hx
    calc
      T.symm x=T.symm (T x) := congrArg T.symm (hfix x hx).symm
      _ =x := T.symm_apply_apply x
  · rw [←hT,Set.image_image]
    simp

theorem trans (h : HasRelativeRealization U A B) (h' : HasRelativeRealization U B D) :
    HasRelativeRealization U A D := by
  obtain ⟨T,C,hC,hCb,hfix,hT⟩ := h
  obtain ⟨S,E,hE,hEb,sfix,hS⟩ := h'
  have hC0 : 0≤C := (by norm_num : (0 : ℝ)≤1).trans hC
  have hE0 : 0≤E := (by norm_num : (0 : ℝ)≤1).trans hE
  refine ⟨T.trans S,C*E,?_,?_,?_,?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hE)]
  · intro x y
    change dist (S (T x)) (S (T y))≤C*E*dist x y ∧
      dist x y≤C*E*dist (S (T x)) (S (T y))
    constructor
    · calc
        dist (S (T x)) (S (T y))≤E*dist (T x) (T y) := (hEb _ _).1
        _ ≤ E*(C*dist x y) := mul_le_mul_of_nonneg_left (hCb x y).1 hE0
        _ =C*E*dist x y := by ring
    · calc
        dist x y≤C*dist (T x) (T y) := (hCb x y).2
        _ ≤C*(E*dist (S (T x)) (S (T y))) := mul_le_mul_of_nonneg_left (hEb _ _).2 hC0
        _ =C*E*dist (S (T x)) (S (T y)) := by ring
  · intro x hx
    change S (T x)=x
    rw [hfix x hx,sfix x hx]
  · rw [←hS,←hT,Set.image_image]
    rfl

end HasRelativeRealization

/-- Relative actual delta maps take the full polygon boundary exactly onto
the inserted polygon boundary, retaining complement fixation. -/
theorem relative_delta_boundary {n : ℕ} {p : Polygon ThreeSpace n}
    {i : Fin n} {c : ThreeSpace} (hp : p.IsSimple ℝ) (h : p.IsDeltaMove ℝ i c)
    (ha : p i∈coreOpenBox) (hb : p (finRotate n i)∈coreOpenBox)
    (hc : c∈coreOpenBox) :
    HasRelativeRealization coreOpenBox (p.boundary ℝ) ((p.insertVertex i c).boundary ℝ) := by
  obtain ⟨T,C,hC,hCb,hfix,hT⟩ := core_delta_relative hp h ha hb hc
  refine ⟨T,C,hC,hCb,hfix,?_⟩
  have hmid : midpoint ℝ (p i) (p (finRotate n i))=p.edgePath ℝ i 2⁻¹ := by
    rw [midpoint,invOf_eq_inv,Polygon.edgePath]
  have hbdry : p.boundary ℝ=
      (p.insertVertex i (midpoint ℝ (p i) (p (finRotate n i)))).boundary ℝ := by
    rw [hmid,Polygon.boundary_insertVertex_edgePath p i ⟨by norm_num,by norm_num⟩]
  have hcomp : T ∘
      (p.insertVertex i (midpoint ℝ (p i) (p (finRotate n i)))).boundaryParam=
        (p.insertVertex i c).boundaryParam := by
    funext t
    rw [Function.comp_apply,Polygon.boundaryParam_eq_edgePath_edgeIndexAt,
      Polygon.boundaryParam_eq_edgePath_edgeIndexAt]
    exact hT _ _ ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  rw [hbdry,←Polygon.range_boundaryParam,←Set.range_comp,hcomp,Polygon.range_boundaryParam]

/-- A map fixing the complement of U preserves every larger set K exactly. -/
theorem image_eq_self_of_relative_fix {U K : Set V} (T : V≃ₜV)
    (hfix : ∀x∉U,T x=x) (hUK : U⊆K) : T '' K=K := by
  apply Set.Subset.antisymm
  · rintro y ⟨x,hx,rfl⟩
    by_contra hTx
    have hTxU : T x∉U := fun h => hTx (hUK h)
    have heq : T x=x := T.injective (hfix (T x) hTxU)
    exact hTx (heq.symm ▸ hx)
  · intro y hy
    refine ⟨T.symm y,?_,T.apply_symm_apply y⟩
    by_contra hTy
    have hTyU : T.symm y∉U := fun h => hTy (hUK h)
    have h := hfix (T.symm y) hTyU
    rw [T.apply_symm_apply] at h
    exact hTy (h ▸ hy)

/-- If U lies in the interior of a block, a relative map fixes its whole
boundary pointwise. -/
theorem frontier_fixed_of_relative_fix {U K : Set V} (T : V≃ₜV)
    (hfix : ∀x∉U,T x=x) (hUK : U⊆interior K) :
    ∀x∈frontier K,T x=x := by
  intro x hx
  exact hfix x (fun h => hx.2 (hUK h))

end RicciVerification.Grushin.Wu
end
