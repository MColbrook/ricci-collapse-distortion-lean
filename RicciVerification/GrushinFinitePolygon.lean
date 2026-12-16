module

public import RicciVerification.GrushinPolygonStraightening
public import RicciVerification.GrushinWuGeometry

/-! Proof-producing coordinate certificates for finite Euclidean polygon moves.
Every geometric conclusion is derived from actual canonical affine segments
and barycentric simplices in literal EuclideanSpace R (Fin 3). The finite
coordinate obligations are later solved by Lean linear arithmetic; an
external rational search only proposes moves and is not trusted. -/
@[expose] public section
noncomputable section
open Set AffineMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace RicciVerification.Grushin.Wu
abbrev ThreeSpace := EuclideanSpace ℝ (Fin 3)

/-- Affine independence from the genuine coordinate linear-relation criterion. -/
theorem affineIndependent_triple_of_coordinates (a b c : ThreeSpace)
    (h : ∀ x y z : ℝ, x+y+z=0 →
      (∀ j : Fin 3, x*a j+y*b j+z*c j=0) → x=0 ∧ y=0 ∧ z=0) :
    AffineIndependent ℝ ![a,b,c] := by
  apply (affineIndependent_iff_of_fintype ℝ ![a,b,c]).2
  intro w hw hvec j
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hvec
  have hsum : w 0+w 1+w 2=0 := by simpa only [Fin.sum_univ_three] using hw
  have hcoords : ∀ k : Fin 3, w 0*a k+w 1*b k+w 2*c k=0 := by
    intro k
    have hh := congrArg (fun v : ThreeSpace => v k) hvec
    simpa [Fin.sum_univ_three,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using hh
  obtain ⟨h0,h1,h2⟩ := h (w 0) (w 1) (w 2) hsum hcoords
  fin_cases j <;> assumption

/-- A concrete coordinate certificate implies the actual delta-move condition. -/
theorem isDeltaMove_of_coordinate_relations {n : ℕ} (p : Polygon ThreeSpace n)
    (i : Fin n) (c : ThreeSpace)
    (hi : AffineIndependent ℝ ![p i,p (finRotate n i),c])
    (h : ∀ k : Fin n, k≠i → ∀ t a b d : ℝ,
      0≤t → t≤1 → 0≤a → 0≤b → 0≤d → a+b+d=1 →
      (∀ j : Fin 3,
        (1-t)*(p k) j+t*(p (finRotate n k)) j=
          a*(p i) j+b*(p (finRotate n i)) j+d*c j) →
      (a=1 ∧ b=0 ∧ d=0) ∨ (a=0 ∧ b=1 ∧ d=0)) :
    p.IsDeltaMove ℝ i c := by
  refine ⟨hi,?_⟩
  intro k hk x hx
  rcases hx.1 with ⟨t,ht,htx⟩
  rcases hx.2 with ⟨w,hw,h01,hwx⟩
  have hw3 : (∑ j : Fin 3, w j)=1 := hw
  have hsum : w 0+w 1+w 2=1 := by simpa only [Fin.sum_univ_three] using hw3
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simpa using hw)] at hwx
  have hrep : x=w 0•p i+w 1•p (finRotate n i)+w 2•c := by
    change (∑ j : Fin 3, w j•(![p i,p (finRotate n i),c] j))=x at hwx
    symm
    simpa only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using hwx
  have hcoords : ∀ j : Fin 3,
      (1-t)*(p k) j+t*(p (finRotate n k)) j=
        w 0*(p i) j+w 1*(p (finRotate n i)) j+w 2*c j := by
    intro j
    have hh := congrArg (fun v : ThreeSpace => v j) (htx.trans hrep)
    simp only [Polygon.edgePath,AffineMap.lineMap_apply,vadd_eq_add,vsub_eq_sub,
      PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at hh
    linear_combination hh
  have hc := h k hk t (w 0) (w 1) (w 2) ht.1 ht.2
    (h01 0).1 (h01 1).1 (h01 2).1 hsum hcoords
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rcases hc with ⟨ha,hb,hd⟩ | ⟨ha,hb,hd⟩
  · left
    simpa only [ha,hb,hd,one_smul,zero_smul,add_zero] using hrep
  · right
    simpa only [ha,hb,hd,one_smul,zero_smul,add_zero,zero_add] using hrep

end RicciVerification.Grushin.Wu
end
