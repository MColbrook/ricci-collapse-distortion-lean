module

public import RicciVerification.GrushinFinitePolygon
public import RicciVerification.GrushinRelativeDeltaMove

/-! A common genuine open region for finite Wu core delta moves.
The region has compact frontier and excludes the source entrance and exit
faces. Actual coordinate certificates place every triangle strictly inside
it, so the resulting finite maps fix the whole complement pointwise.
No recursive tube construction is asserted here. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

/-- The actual R^3 open box used only for the finite inner-core moves. -/
def coreOpenBox : Set ThreeSpace :=
  {x | x 0∈Ioo (-3 : ℝ) 3 ∧ x 1∈Ioo (-3 : ℝ) 3 ∧ x 2∈Ioo (0 : ℝ) (13/2)}

/-- The closed coordinate box containing its closure. -/
def coreClosedBox : Set ThreeSpace :=
  {x | x 0∈Icc (-3 : ℝ) 3 ∧ x 1∈Icc (-3 : ℝ) 3 ∧ x 2∈Icc (0 : ℝ) (13/2)}

theorem coreOpenBox_isOpen : IsOpen coreOpenBox := by
  exact ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
    ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))))

theorem coreOpenBox_convex : Convex ℝ coreOpenBox := by
  exact ((convex_Ioo (-3 : ℝ) 3).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 0)).inter
    (((convex_Ioo (-3 : ℝ) 3).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 1)).inter
      ((convex_Ioo (0 : ℝ) (13/2)).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 2)))

theorem coreClosedBox_isClosed : IsClosed coreClosedBox := by
  exact ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))))

theorem coreClosedBox_norm_le {x : ThreeSpace} (hx : x∈coreClosedBox) : ‖x‖≤10 := by
  rcases hx with ⟨⟨h0a,h0b⟩,⟨h1a,h1b⟩,⟨h2a,h2b⟩⟩
  have hnorm := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at hnorm
  have h0 : (x 0)^2≤9 := by nlinarith [sq_nonneg (x 0+3),sq_nonneg (x 0-3)]
  have h1 : (x 1)^2≤9 := by nlinarith [sq_nonneg (x 1+3),sq_nonneg (x 1-3)]
  have h2 : (x 2)^2≤(13/2 : ℝ)^2 := by nlinarith
  nlinarith [norm_nonneg x]

theorem coreClosedBox_isCompact : IsCompact coreClosedBox := by
  apply (isCompact_closedBall (0 : ThreeSpace) 10).of_isClosed_subset coreClosedBox_isClosed
  intro x hx
  simpa only [Metric.mem_closedBall,dist_zero_right] using coreClosedBox_norm_le hx

theorem coreOpenBox_frontier_isCompact : IsCompact (frontier coreOpenBox) := by
  apply coreClosedBox_isCompact.of_isClosed_subset isClosed_frontier
  apply frontier_subset_closure.trans
  apply closure_minimal _ coreClosedBox_isClosed
  intro x hx
  exact ⟨⟨hx.1.1.le,hx.1.2.le⟩,⟨hx.2.1.1.le,hx.2.1.2.le⟩,
    ⟨hx.2.2.1.le,hx.2.2.2.le⟩⟩

/-- Vertex inclusion certifies inclusion of the entire actual delta triangle. -/
theorem delta_triangle_subset_coreOpenBox {n : ℕ} {p : Polygon ThreeSpace n}
    {i : Fin n} {c : ThreeSpace} (h : p.IsDeltaMove ℝ i c)
    (ha : p i∈coreOpenBox) (hb : p (finRotate n i)∈coreOpenBox)
    (hc : c∈coreOpenBox) : h.triangle.closedInterior ⊆ coreOpenBox := by
  rw [←Affine.Simplex.convexHull_eq_closedInterior]
  refine convexHull_min ?_ coreOpenBox_convex
  rintro x ⟨j,rfl⟩
  fin_cases j
  · simpa [h.triangle_points] using ha
  · simpa [h.triangle_points] using hb
  · simpa [h.triangle_points] using hc

/-- A genuine finite core delta has a bilipschitz realization fixing the
entire complement of the common inner box pointwise. -/
theorem core_delta_relative {n : ℕ} {p : Polygon ThreeSpace n}
    {i : Fin n} {c : ThreeSpace} (hp : p.IsSimple ℝ) (h : p.IsDeltaMove ℝ i c)
    (ha : p i∈coreOpenBox) (hb : p (finRotate n i)∈coreOpenBox)
    (hc : c∈coreOpenBox) :
    ∃T : ThreeSpace≃ₜThreeSpace, ∃C : ℝ, 1≤C ∧
      (∀x y,dist (T x) (T y)≤C*dist x y ∧ dist x y≤C*dist (T x) (T y)) ∧
      (∀x∉coreOpenBox,T x=x) ∧
      ∀(j : Fin (n+1)),∀s∈Icc (0 : ℝ) 1,
        T ((p.insertVertex i (midpoint ℝ (p i) (p (finRotate n i)))).edgePath ℝ j s)=
          (p.insertVertex i c).edgePath ℝ j s :=
  h.exists_relative_bilipschitz_homeomorph_edgePath hp coreOpenBox_isOpen
    coreOpenBox_frontier_isCompact (coreOpenBox_convex.midpoint_mem ha hb)
    (delta_triangle_subset_coreOpenBox h ha hb hc)

end RicciVerification.Grushin.Wu
end
