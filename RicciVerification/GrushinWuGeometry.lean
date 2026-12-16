module

public import RicciVerification.GrushinWuCore

/-! Actual Euclidean geometry of the finite Wu polygon cores.
The exact rational source data are in GrushinWuCore. Here the points live
in literal EuclideanSpace R (Fin 3), with its L2 norm. Each full core has
Euclidean polygonal length 49, and nonadjacent original edges are disjoint.
Finite integer checks reduce in the Lean kernel; no native evaluator is
trusted. Recursive tube maps and their limit remain further work. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace RicciVerification.Grushin.Wu
noncomputable section

/-- Read one coordinate of the exact doubled integer source data. -/
def gridCoord (a : GridPoint) (i : Fin 3) : ℤ := ![a.1,a.2.1,a.2.2] i

/-- The actual R^3 point with the source coordinates. -/
def corePoint (a : GridPoint) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => (gridCoord a i : ℝ)/2)

@[simp] theorem corePoint_apply (a : GridPoint) (i : Fin 3) :
    corePoint a i=(gridCoord a i : ℝ)/2 := rfl

/-- Squared integer length of a doubled source edge. -/
def gridSquaredStep (a b : GridPoint) : ℤ :=
  (a.1-b.1)^2+(a.2.1-b.2.1)^2+(a.2.2-b.2.2)^2

/-- The actual Euclidean squared distance is the exact scaled integer expression. -/
theorem corePoint_dist_sq (a b : GridPoint) :
    dist (corePoint a) (corePoint b)^2=(gridSquaredStep a b : ℝ)/4 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
  norm_num [Fin.sum_univ_succ,PiLp.sub_apply,corePoint,gridCoord,gridSquaredStep]
  push_cast
  ring

private theorem core_subdivision_sq_steps :
    ((subdividedCore iCoreVertices).zip (subdividedCore iCoreVertices).tail).all
      (fun ab => decide (gridSquaredStep ab.1 ab.2=1))=true ∧
    ((subdividedCore lCoreVertices).zip (subdividedCore lCoreVertices).tail).all
      (fun ab => decide (gridSquaredStep ab.1 ab.2=1))=true := by decide

/-- Euclidean polygonal length of the actual half-unit subdivision. -/
def coreEuclideanLength (xs : List GridPoint) : ℝ :=
  (((subdividedCore xs).zip (subdividedCore xs).tail).map
    (fun ab => dist (corePoint ab.1) (corePoint ab.2))).sum

private theorem coreEuclideanLength_eq (xs : List GridPoint)
    (hlen : (subdividedCore xs).length=99)
    (hstep : ((subdividedCore xs).zip (subdividedCore xs).tail).all
      (fun ab => decide (gridSquaredStep ab.1 ab.2=1))=true) : coreEuclideanLength xs=49 := by
  have he : (((subdividedCore xs).zip (subdividedCore xs).tail).map
      (fun ab => dist (corePoint ab.1) (corePoint ab.2)))=
      (((subdividedCore xs).zip (subdividedCore xs).tail).map (fun _ => (1/2 : ℝ))) := by
    apply List.map_congr_left
    intro ab hab
    have hs : gridSquaredStep ab.1 ab.2=1 := of_decide_eq_true ((List.all_eq_true.mp hstep) ab hab)
    apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ)≤1/2)).mp
    rw [corePoint_dist_sq,hs]
    norm_num
  unfold coreEuclideanLength
  rw [he]
  norm_num [List.length_zip,List.length_tail,hlen]

/-- Both source polygons really have Euclidean polygonal length forty-nine. -/
theorem core_euclidean_lengths : coreEuclideanLength iCoreVertices=49 ∧
    coreEuclideanLength lCoreVertices=49 :=
  ⟨coreEuclideanLength_eq _ core_subdivision_lengths.1 core_subdivision_sq_steps.1,
   coreEuclideanLength_eq _ core_subdivision_lengths.2 core_subdivision_sq_steps.2⟩

/-- A strict coordinate separation of two exact source edge boxes. -/
def GridBoxesSeparated (a b c d : GridPoint) : Prop :=
  ∃ i : Fin 3,
    max (gridCoord a i) (gridCoord b i)<min (gridCoord c i) (gridCoord d i) ∨
    max (gridCoord c i) (gridCoord d i)<min (gridCoord a i) (gridCoord b i)

instance (a b c d : GridPoint) : Decidable (GridBoxesSeparated a b c d) :=
  inferInstanceAs (Decidable (∃ i : Fin 3, _ ∨ _))

private theorem segment_coordinate_bounds {a b x : EuclideanSpace ℝ (Fin 3)}
    (hx : x∈segment ℝ a b) (i : Fin 3) :
    min (a i) (b i)≤x i ∧ x i≤max (a i) (b i) := by
  rcases hx with ⟨s,t,hs,ht,hst,rfl⟩
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  constructor
  · calc
      min (a i) (b i)=(s+t)*min (a i) (b i) := by rw [hst,one_mul]
      _ ≤ s*a i+t*b i := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
  · calc
      s*a i+t*b i ≤ s*max (a i) (b i)+t*max (a i) (b i) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
      _ = max (a i) (b i) := by rw [← add_mul,hst,one_mul]

private theorem corePoint_strict_box {a b c d : GridPoint} {i : Fin 3}
    (h : max (gridCoord a i) (gridCoord b i)<min (gridCoord c i) (gridCoord d i)) :
    max (corePoint a i) (corePoint b i)<min (corePoint c i) (corePoint d i) := by
  have hac : gridCoord a i<gridCoord c i := (le_max_left _ _).trans_lt (h.trans_le (min_le_left _ _))
  have had : gridCoord a i<gridCoord d i := (le_max_left _ _).trans_lt (h.trans_le (min_le_right _ _))
  have hbc : gridCoord b i<gridCoord c i := (le_max_right _ _).trans_lt (h.trans_le (min_le_left _ _))
  have hbd : gridCoord b i<gridCoord d i := (le_max_right _ _).trans_lt (h.trans_le (min_le_right _ _))
  refine max_lt (lt_min ?_ ?_) (lt_min ?_ ?_)
  all_goals rw [corePoint_apply,corePoint_apply]; apply (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ)<2)).2
  · exact_mod_cast hac
  · exact_mod_cast had
  · exact_mod_cast hbc
  · exact_mod_cast hbd

/-- The verified exact box gaps imply genuine disjoint Euclidean segments. -/
theorem core_segments_disjoint_of_boxes {a b c d : GridPoint} (h : GridBoxesSeparated a b c d) :
    Disjoint (segment ℝ (corePoint a) (corePoint b)) (segment ℝ (corePoint c) (corePoint d)) := by
  rcases h with ⟨i,h | h⟩
  · apply Set.disjoint_left.mpr
    intro x hx hy
    have ha := segment_coordinate_bounds hx i
    have hb := segment_coordinate_bounds hy i
    have hh := corePoint_strict_box h
    linarith
  · apply Set.disjoint_left.mpr
    intro x hx hy
    have ha := segment_coordinate_bounds hx i
    have hb := segment_coordinate_bounds hy i
    have hh := corePoint_strict_box h
    linarith

private theorem core_original_box_gaps :
    (∀ i j : Fin 24, i.val+1<j.val → GridBoxesSeparated
      (iCoreVertices[i.val]?.getD (0,0,0)) (iCoreVertices[i.val+1]?.getD (0,0,0))
      (iCoreVertices[j.val]?.getD (0,0,0)) (iCoreVertices[j.val+1]?.getD (0,0,0))) ∧
    (∀ i j : Fin 24, i.val+1<j.val → GridBoxesSeparated
      (lCoreVertices[i.val]?.getD (0,0,0)) (lCoreVertices[i.val+1]?.getD (0,0,0))
      (lCoreVertices[j.val]?.getD (0,0,0)) (lCoreVertices[j.val+1]?.getD (0,0,0))) := by decide

/-- All nonadjacent original I-core edges are genuinely disjoint in R^3. -/
theorem iCore_nonadjacent_disjoint (i j : Fin 24) (hij : i.val+1<j.val) :
    Disjoint
      (segment ℝ (corePoint (iCoreVertices[i.val]?.getD (0,0,0)))
        (corePoint (iCoreVertices[i.val+1]?.getD (0,0,0))))
      (segment ℝ (corePoint (iCoreVertices[j.val]?.getD (0,0,0)))
        (corePoint (iCoreVertices[j.val+1]?.getD (0,0,0)))) :=
  core_segments_disjoint_of_boxes (core_original_box_gaps.1 i j hij)

/-- All nonadjacent original L-core edges are genuinely disjoint in R^3. -/
theorem lCore_nonadjacent_disjoint (i j : Fin 24) (hij : i.val+1<j.val) :
    Disjoint
      (segment ℝ (corePoint (lCoreVertices[i.val]?.getD (0,0,0)))
        (corePoint (lCoreVertices[i.val+1]?.getD (0,0,0))))
      (segment ℝ (corePoint (lCoreVertices[j.val]?.getD (0,0,0)))
        (corePoint (lCoreVertices[j.val+1]?.getD (0,0,0)))) :=
  core_segments_disjoint_of_boxes (core_original_box_gaps.2 i j hij)

end
end RicciVerification.Grushin.Wu
