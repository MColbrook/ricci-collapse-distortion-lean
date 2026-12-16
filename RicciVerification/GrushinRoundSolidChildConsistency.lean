module

public import RicciVerification.GrushinRoundSolidChildCoordinates

/-! Exhaustive overlap classification for the49 CLOSED source children.
The actual child-limit values agree on every overlap, including filled
axis caps. Thus the fixed-point equation holds for any incident child
at strict inner radius, independently of the chosen cell. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidCell_overlap (j l : Fin 49) (a b : ℝ) (ha : a∈Icc (0 : ℝ) 1) (hb : b∈Icc (0 : ℝ) 1)
    (he : (j.val : ℝ)+a=(l.val : ℝ)+b) :
    j=l ∨ (∃i : Fin 48,j=i.castSucc ∧ l=i.succ ∧ a=1 ∧ b=0) ∨
      (∃i : Fin 48,l=i.castSucc ∧ j=i.succ ∧ a=0 ∧ b=1) := by
  by_cases hjl : j=l
  · exact Or.inl hjl
  · have hJ : (j.val : ℝ)≤(l.val : ℝ)+1 := by linarith only [he,ha.1,hb.2]
    have hL : (l.val : ℝ)≤(j.val : ℝ)+1 := by linarith only [he,ha.2,hb.1]
    have hJN : j.val≤l.val+1 := by exact_mod_cast hJ
    have hLN : l.val≤j.val+1 := by exact_mod_cast hL
    have hne : j.val≠l.val := fun h => hjl (Fin.ext h)
    have hstep : j.val+1=l.val ∨ l.val+1=j.val := by omega
    rcases hstep with hstep | hstep
    · let i : Fin 48 := ⟨j.val,by have hh:=l.isLt;omega⟩
      have hi : j=i.castSucc := by apply Fin.ext;rfl
      have hl : l=i.succ := by apply Fin.ext;change l.val=j.val+1;omega
      have hR : (l.val : ℝ)=(j.val : ℝ)+1 := by exact_mod_cast hstep.symm
      exact Or.inr (Or.inl ⟨i,hi,hl,by linarith only [he,hR,ha.2,hb.1],by linarith only [he,hR,ha.2,hb.1]⟩)
    · let i : Fin 48 := ⟨l.val,by have hh:=j.isLt;omega⟩
      have hi : l=i.castSucc := by apply Fin.ext;rfl
      have hj : j=i.succ := by apply Fin.ext;change j.val=l.val+1;omega
      have hR : (j.val : ℝ)=(l.val : ℝ)+1 := by exact_mod_cast hstep.symm
      exact Or.inr (Or.inr ⟨i,hi,hj,by linarith only [he,hR,ha.1,hb.2],by linarith only [he,hR,ha.1,hb.2]⟩)

 theorem roundSolidChildLimit_adjacent_caps (k : Bool) (i : Fin 48) (q p : roundSolidCylinder)
    (hc : crossCoordinates (q : UnitSpace)=crossCoordinates (p : UnitSpace))
    (hq : (q : UnitSpace) 2=1) (hp : (p : UnitSpace) 2=0) :
    roundSolidChildLimit k i.castSucc q=roundSolidChildLimit k i.succ p := by
  have eq := roundSolidCylinder_eq_cap q true hq
  have ep : p=roundSolidCapPoint (crossCoordinates (q : UnitSpace)) q.property.1 false := by
    apply Subtype.ext
    rw [roundSolidCapPoint_apply]
    change (p : UnitSpace)=joinCrossHeight (crossCoordinates (q : UnitSpace)) 0
    calc
      _ = joinCrossHeight (crossCoordinates (p : UnitSpace)) ((p : UnitSpace) 2) :=
        (joinCrossHeight_crossCoordinates (p : UnitSpace)).symm
      _ = _ := by rw [← hc,hp]
  calc
    _ = roundSolidChildLimit k i.castSucc (roundSolidCapPoint (crossCoordinates (q : UnitSpace)) q.property.1 true) :=
      congrArg (roundSolidChildLimit k i.castSucc) eq
    _ = roundSolidChildLimit k i.succ (roundSolidCapPoint (crossCoordinates (q : UnitSpace)) q.property.1 false) :=
      roundSolidChildLimit_filled_cap_seam k i _ _
    _ = _ := congrArg (roundSolidChildLimit k i.succ) ep.symm

 theorem roundSolidChildLimit_consistent (k : Bool) (j l : Fin 49) (q p : roundSolidCylinder)
    (he : roundSolidSourceChild j q=roundSolidSourceChild l p) :
    roundSolidChildLimit k j q=roundSolidChildLimit k l p := by
  have hc := roundSolidSourceChild_overlap_cross j l q p he
  have hh := roundSolidSourceChild_overlap_height j l q p he
  rcases roundSolidCell_overlap j l ((q : UnitSpace) 2) ((p : UnitSpace) 2) q.property.2 p.property.2 hh with hsame | hnext | hprev
  · subst l
    have hqp := roundSolidSourceChild_injective j he
    rw [hqp]
  · rcases hnext with ⟨i,rfl,rfl,hq,hp⟩
    exact roundSolidChildLimit_adjacent_caps k i q p hc hq hp
  · rcases hprev with ⟨i,rfl,rfl,hq,hp⟩
    exact (roundSolidChildLimit_adjacent_caps k i p q hc.symm hp hq).symm

 theorem roundSolidLimit_sourceChild_inner (k : Bool) (j : Fin 49) (q : roundSolidCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖<1) :
    roundSolidLimit k (roundSolidSourceChild j q)=roundSolidChildLimit k j q := by
  let w := roundSolidSourceChild j q
  have hw : ‖crossCoordinates (w : UnitSpace)‖<(1/49 : ℝ) := by
    rw [roundSolidSourceChild_cross_norm]
    linarith only [hq]
  have hf := roundSolidLimit_inner k w hw
  change roundSolidLimit k w=roundSolidChildLimit k (roundHeightCell (roundSolidLevel w)) (roundSolidChildPreimage w hw.le) at hf
  exact hf.trans (roundSolidChildLimit_consistent k _ j _ q (roundSolidSourceChild_preimage w hw.le))

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidCell_overlap
#print axioms RicciVerification.Grushin.Wu.roundSolidChildLimit_adjacent_caps
#print axioms RicciVerification.Grushin.Wu.roundSolidChildLimit_consistent
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_sourceChild_inner
