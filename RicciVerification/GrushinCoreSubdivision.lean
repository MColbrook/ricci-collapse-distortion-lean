module

public import RicciVerification.GrushinReferenceArcParameter
public import Mathlib.Data.Fintype.Pi

/-! Exact kernel-checked source-core subdivision into its 98 half-unit edges.
The pure finite certificates refer to the original doubled integer lists;
canonical affine segment images turn them into actual Euclidean set equalities.
No native evaluation or geometric regular-neighbourhood claim is used. -/
@[expose] public section
noncomputable section
open Set AffineMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

private theorem real_interval_unit_subdivision (n : ℕ) :
    Icc (0 : ℝ) (n+1)=⋃j : Fin (n+1),Icc (j.val : ℝ) ((j.val : ℝ)+1) := by
  induction n with
  | zero =>
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨0,by simpa using hx⟩
    · intro hx
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
      fin_cases j
      simpa using hj
  | succ n ih =>
    rw [Set.iUnion_fin_add_one_eq_iUnion_castSucc]
    simp only [Fin.val_last,Nat.cast_add,Nat.cast_one]
    change Icc (0 : ℝ) ((n : ℝ)+1+1)=
      (⋃j : Fin (n+1),Icc (j.val : ℝ) ((j.val : ℝ)+1)) ∪
        Icc ((n : ℝ)+1) ((n : ℝ)+1+1)
    rw [←ih,Icc_union_Icc_eq_Icc (by positivity) (by linarith)]

private theorem affine_unit_subdivision {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ→ᵃ[ℝ]E) (n : ℕ) :
    segment ℝ (f 0) (f (n+1))=⋃j : Fin (n+1),segment ℝ (f j.val) (f ((j.val : ℝ)+1)) := by
  have himage := congrArg (fun s : Set ℝ => f '' s) (real_interval_unit_subdivision n)
  simp only [Set.image_iUnion] at himage
  have hfull : f '' Icc (0 : ℝ) (n+1)=segment ℝ (f 0) (f (n+1)) := by
    rw [←segment_eq_Icc (by positivity : (0 : ℝ) ≤ n+1),image_segment]
  have hsmall (j : Fin (n+1)) : f '' Icc (j.val : ℝ) ((j.val : ℝ)+1)=
      segment ℝ (f j.val) (f ((j.val : ℝ)+1)) := by
    rw [←segment_eq_Icc (by linarith : (j.val : ℝ) ≤ (j.val : ℝ)+1),image_segment]
  simpa only [hfull,hsmall] using himage

/-- Canonical equal subdivisions cover the entire actual affine segment. -/
theorem segment_finite_subdivision {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) (N : ℕ) (hN : 0 < N) :
    segment ℝ a b=⋃j : Fin N,segment ℝ
      (lineMap a b ((j.val : ℝ)/N)) (lineMap a b (((j.val : ℝ)+1)/N)) := by
  cases N with
  | zero => omega
  | succ n =>
    let f : ℝ→ᵃ[ℝ]E := (lineMap a b).comp (lineMap (0 : ℝ) (1/(n+1 : ℝ)))
    have hf (t : ℝ) : f t=lineMap a b (t/(n+1 : ℝ)) := by
      change lineMap a b (lineMap (0 : ℝ) (1/(n+1 : ℝ)) t)=_
      apply congrArg (lineMap a b)
      simp [AffineMap.lineMap_apply_module,div_eq_mul_inv]
    have h := affine_unit_subdivision f n
    simpa only [hf,zero_div,AffineMap.lineMap_apply_zero,
      div_self (by positivity : (n+1 : ℝ)≠0),AffineMap.lineMap_apply_one,Nat.cast_add,Nat.cast_one] using h

def subdivisionCoreVertices (k : Fin 2) : List GridPoint := if k=0 then iCoreVertices else lCoreVertices

def subdivisionCoarseVertex (k : Fin 2) (i : ℕ) : GridPoint :=
  ((subdivisionCoreVertices k)[i]?).getD (0,0,0)

def subdivisionEdgeLength (k : Fin 2) (i : Fin 24) : ℕ :=
  gridStepLength (subdivisionCoarseVertex k i.val) (subdivisionCoarseVertex k (i.val+1))

def subdivisionEdgeOffset (k : Fin 2) (i : Fin 24) : ℕ :=
  (((subdivisionCoreVertices k).zip (subdivisionCoreVertices k).tail).take i.val |>.map
    (fun ab => gridStepLength ab.1 ab.2)).sum

def subdivisionHalfVertex (k : Fin 2) (i : ℕ) : GridPoint :=
  ((subdividedCore (subdivisionCoreVertices k))[i]?).getD (0,0,0)

/-- Every arithmetic claim is reduced in the ordinary Lean kernel. -/
theorem source_core_subdivision_certificate :
    (∀(k : Fin 2)(i : Fin 24),0 < subdivisionEdgeLength k i ∧
      subdivisionEdgeOffset k i+subdivisionEdgeLength k i ≤ 98 ∧
      ∀(j : Fin (subdivisionEdgeLength k i+1))(r : Fin 3),
        (subdivisionEdgeLength k i : ℤ)*gridCoord (subdivisionHalfVertex k (subdivisionEdgeOffset k i+j.val)) r=
          ((subdivisionEdgeLength k i : ℤ)-(j.val : ℤ))*gridCoord (subdivisionCoarseVertex k i.val) r+
            (j.val : ℤ)*gridCoord (subdivisionCoarseVertex k (i.val+1)) r) ∧
    (∀(k : Fin 2)(j : Fin 98),∃i : Fin 24,subdivisionEdgeOffset k i ≤ j.val ∧
      j.val < subdivisionEdgeOffset k i+subdivisionEdgeLength k i) := by decide

theorem subdivisionHalfVertex_eq_lineMap (k : Fin 2) (i : Fin 24)
    (j : Fin (subdivisionEdgeLength k i+1)) :
    corePoint (subdivisionHalfVertex k (subdivisionEdgeOffset k i+j.val))=
      lineMap (corePoint (subdivisionCoarseVertex k i.val))
        (corePoint (subdivisionCoarseVertex k (i.val+1))) ((j.val : ℝ)/subdivisionEdgeLength k i) := by
  have hn : (subdivisionEdgeLength k i : ℝ)≠0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt (source_core_subdivision_certificate.1 k i).1)
  ext r
  have hr : (subdivisionEdgeLength k i : ℝ)*(gridCoord (subdivisionHalfVertex k (subdivisionEdgeOffset k i+j.val)) r : ℝ)=
      ((subdivisionEdgeLength k i : ℝ)-(j.val : ℝ))*(gridCoord (subdivisionCoarseVertex k i.val) r : ℝ)+
        (j.val : ℝ)*(gridCoord (subdivisionCoarseVertex k (i.val+1)) r : ℝ) := by
    exact_mod_cast (source_core_subdivision_certificate.1 k i).2.2 j r
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,corePoint_apply]
  field_simp [hn]
  nlinarith

def halfCoreSegment (k : Fin 2) (j : Fin 98) : Set UnitSpace :=
  segment ℝ (corePoint (subdivisionHalfVertex k j.val))
    (corePoint (subdivisionHalfVertex k (j.val+1)))

theorem subdivisionCoarseSegment_eq_union (k : Fin 2) (i : Fin 24) :
    segment ℝ (corePoint (subdivisionCoarseVertex k i.val))
      (corePoint (subdivisionCoarseVertex k (i.val+1)))=
        ⋃j : Fin (subdivisionEdgeLength k i),segment ℝ
          (corePoint (subdivisionHalfVertex k (subdivisionEdgeOffset k i+j.val)))
          (corePoint (subdivisionHalfVertex k (subdivisionEdgeOffset k i+(j.val+1)))) := by
  rw [segment_finite_subdivision _ _ _ (source_core_subdivision_certificate.1 k i).1]
  apply congrArg Set.iUnion
  funext j
  have h0 := subdivisionHalfVertex_eq_lineMap k i ⟨j.val,by omega⟩
  have h1 := subdivisionHalfVertex_eq_lineMap k i ⟨j.val+1,by omega⟩
  simp only [Nat.cast_add,Nat.cast_one] at h1
  rw [←h0,←h1]

theorem source_coarse_union_eq_half_union (k : Fin 2) :
    (⋃i : Fin 24,segment ℝ (corePoint (subdivisionCoarseVertex k i.val))
      (corePoint (subdivisionCoarseVertex k (i.val+1))))=⋃j : Fin 98,halfCoreSegment k j := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rw [subdivisionCoarseSegment_eq_union] at hi
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
    have hsum : subdivisionEdgeOffset k i+j.val < 98 := by
      have hb := (source_core_subdivision_certificate.1 k i).2.1
      omega
    refine Set.mem_iUnion.mpr ⟨⟨subdivisionEdgeOffset k i+j.val,hsum⟩,?_⟩
    simpa only [halfCoreSegment,Nat.add_assoc] using hj
  · intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨i,hi0,hi1⟩ := source_core_subdivision_certificate.2 k j
    have hrem : j.val-subdivisionEdgeOffset k i < subdivisionEdgeLength k i := by omega
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    rw [subdivisionCoarseSegment_eq_union]
    refine Set.mem_iUnion.mpr ⟨⟨j.val-subdivisionEdgeOffset k i,hrem⟩,?_⟩
    have he : subdivisionEdgeOffset k i+(j.val-subdivisionEdgeOffset k i)=j.val := by omega
    have he' : subdivisionEdgeOffset k i+(j.val-subdivisionEdgeOffset k i+1)=j.val+1 := by omega
    simpa only [he,he',halfCoreSegment] using hj

end RicciVerification.Grushin.Wu
end
