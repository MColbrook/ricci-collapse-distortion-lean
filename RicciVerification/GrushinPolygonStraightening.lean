module

public import RicciVerification.GrushinDeltaMove

/-! Quantitative realization of genuine finite polygon move chains.
The boundary-image and move-chain inductions are adapted from canonical
Tau Ceti Geometry.Polygon.AmbientIsotopy (2026 Tau Ceti contributors,
Apache-2.0). Each elementary delta move now uses a proved bilipschitz
ambient homeomorphism. Finite composition and inversion retain one finite
constant. This is a finite geometric supplier, not Wu's recursive embedding.
-/
@[expose] public section
noncomputable section
open Set Function Filter Topology AffineMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Polygon
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ} {poly : Polygon V n} {i : Fin n} {c : V}

/-- The actual finite delta-move homeomorphism maps the entire polygon boundary. -/
theorem IsDeltaMove.exists_bilipschitz_homeomorph_image_boundary (hp : poly.IsSimple ℝ)
    (h : poly.IsDeltaMove ℝ i c) :
    ∃ T : V ≃ₜ V, ∃ C : ℝ, 1≤C ∧
      (∀ x y, dist (T x) (T y)≤C*dist x y ∧ dist x y≤C*dist (T x) (T y)) ∧
      T '' poly.boundary ℝ=(poly.insertVertex i c).boundary ℝ := by
  obtain ⟨T,C,hC,hCb,hT⟩ := h.exists_bilipschitz_homeomorph_edgePath hp
  refine ⟨T,C,hC,hCb,?_⟩
  have hmid : midpoint ℝ (poly i) (poly (finRotate n i))=poly.edgePath ℝ i 2⁻¹ := by
    rw [midpoint,invOf_eq_inv,Polygon.edgePath]
  have hbdry : poly.boundary ℝ=
      (poly.insertVertex i (midpoint ℝ (poly i) (poly (finRotate n i)))).boundary ℝ := by
    rw [hmid,boundary_insertVertex_edgePath poly i ⟨by norm_num,by norm_num⟩]
  have hcomp : T ∘
      (poly.insertVertex i (midpoint ℝ (poly i) (poly (finRotate n i)))).boundaryParam=
        (poly.insertVertex i c).boundaryParam := by
    funext t
    rw [Function.comp_apply,boundaryParam_eq_edgePath_edgeIndexAt,
      boundaryParam_eq_edgePath_edgeIndexAt]
    exact hT _ _ ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  rw [hbdry,← range_boundaryParam,← Set.range_comp,hcomp,range_boundaryParam]

end Polygon

namespace TauCeti.SimplePolygon
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every actual finite combinatorial polygon equivalence is realized by a
bilipschitz ambient homeomorphism; no quantitative topological extension
principle is assumed. The finite constant is produced by move induction. -/
theorem CombinatoriallyEquivalent.exists_bilipschitz_homeomorph_image_boundary
    {p q : SimplePolygon ℝ V} (h : CombinatoriallyEquivalent p q) :
    ∃ T : V ≃ₜ V, ∃ C : ℝ, 1≤C ∧
      (∀ x y, dist (T x) (T y)≤C*dist x y ∧ dist x y≤C*dist (T x) (T y)) ∧
      T '' p.toPolygon.boundary ℝ=q.toPolygon.boundary ℝ := by
  refine CombinatoriallyEquivalent.induction
    (motive := fun p q => ∃ T : V ≃ₜ V, ∃ C : ℝ, 1≤C ∧
      (∀ x y, dist (T x) (T y)≤C*dist x y ∧ dist x y≤C*dist (T x) (T y)) ∧
      T '' p.toPolygon.boundary ℝ=q.toPolygon.boundary ℝ)
    (fun {p _} hpq => ?_)
    (fun p => ⟨Homeomorph.refl V,1,by norm_num,by simp,by simp⟩)
    (fun _ ih => ?_) (fun _ _ ih₁ ih₂ => ?_) h
  · cases hpq with
    | rotate => exact ⟨Homeomorph.refl V,1,by norm_num,by simp,by simp⟩
    | deltaMove i c h => exact h.exists_bilipschitz_homeomorph_image_boundary p.isSimple
    | subdivide i c hc hq =>
      have hb : (p.toPolygon.insertVertex i c).boundary ℝ=p.toPolygon.boundary ℝ := by
        obtain ⟨s,hs,rfl⟩ := hc
        exact Polygon.boundary_insertVertex_edgePath p.toPolygon i hs
      exact ⟨Homeomorph.refl V,1,by norm_num,by simp,by simp [hb]⟩
  · obtain ⟨T,C,hC,hCb,hT⟩ := ih
    refine ⟨T.symm,C,hC,?_,?_⟩
    · intro x y
      have hh := hCb (T.symm x) (T.symm y)
      simpa only [Homeomorph.apply_symm_apply] using And.intro hh.2 hh.1
    · rw [← hT,Set.image_image]
      simp
  · obtain ⟨T,C,hC,hCb,hT⟩ := ih₁
    obtain ⟨U,D,hD,hDb,hU⟩ := ih₂
    have hC0 : 0≤C := (by norm_num : (0 : ℝ)≤1).trans hC
    have hD0 : 0≤D := (by norm_num : (0 : ℝ)≤1).trans hD
    refine ⟨T.trans U,C*D,?_,?_,?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hD)]
    · intro x y
      change dist (U (T x)) (U (T y))≤C*D*dist x y ∧
        dist x y≤C*D*dist (U (T x)) (U (T y))
      constructor
      · calc
          dist (U (T x)) (U (T y))≤D*dist (T x) (T y) := (hDb _ _).1
          _ ≤ D*(C*dist x y) := mul_le_mul_of_nonneg_left (hCb x y).1 hD0
          _ = C*D*dist x y := by ring
      · calc
          dist x y≤C*dist (T x) (T y) := (hCb x y).2
          _ ≤ C*(D*dist (U (T x)) (U (T y))) := mul_le_mul_of_nonneg_left (hDb _ _).2 hC0
          _ = C*D*dist (U (T x)) (U (T y)) := by ring
    · rw [← hU,← hT,Set.image_image]
      rfl

end TauCeti.SimplePolygon
end
