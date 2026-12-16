module

public import RicciVerification.HeisenbergCoordinateBoxApproximation
public import RicciVerification.HeisenbergFiniteTileModels
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Fintype.Pi

/-! Actual local L1 objects for cuts and a finite alphabet prototype family.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream coordinate boxes, tile lifts, finite profiles and
common-ambient L1 planning and is excluded from independent complete-body
reviews of this implementation. The author ran no Lean, SSH, native checks,
logs or Comparator.

The measure is exactly ordinary product volume restricted to the fixed
closed coordinateBox m H. A globally integrable real function is sent to
the canonical Integrable.toL1 quotient for that measure. The exact distance
formula is proved from Integrable.toL1_sub and the canonical Bochner
L1.norm_of_fun_eq_integral_norm, rather than assumed as an isometry premise.
No additional finite-volume or sigma-finiteness hypothesis is needed.

The cut is the ACTUAL scaledCutFunction. Each prototype is the ACTUAL
alphabetTileProfile at one fixed positive reference scale. The finite
L1 family is the image of all codes, with cardinal at most (n+1)^Q.card.
It is selected before cuts or later varying scale evaluations. Natural
m,H,n=0 and empty Q are included; the positive real cut/prototype scales
remain explicit. Distinct codes need not give distinct L1 objects, and
no arbitrary-code attainment is asserted. This is representation and a
finite family, not compactness, classification or the Naor--Young endpoint.

The canonical L1 quotient API retains Zhouhang Zhou's Apache2 attribution.
The real Bochner integral and exact norm identity retain Zhouhang Zhou's,
Yury Kudryashov's, Sebastien Gouezel's, Remy Degenne's and the original
Mathlib contributors' Apache2 attribution. Restriction, finite ranges,
finite subtype/function cardinality and owned actual cut/profile suppliers
retain their separately recorded original provenance. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace RicciVerification.HeisenbergCutL1Representation
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes
open HeisenbergCoordinateBoxApproximation HeisenbergFiniteTileModels

def boxMeasure (m H : ℕ) : Measure (CoordinateSpace m) :=
  (volume : Measure (CoordinateSpace m)).restrict (coordinateBox m H)

abbrev LocalL1 (m H : ℕ) :=
  MeasureTheory.Lp ℝ 1 (boxMeasure m H)

/-- The quotient distance formula follows from the canonical norm of toL1. -/
theorem integrable_toL1_dist_eq_integral_norm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X→ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
    dist (hf.toL1 f) (hg.toL1 g)=(∫x : X,‖f x-g x‖ ∂μ) := by
  calc
    _=‖(hf.sub hg).toL1 (f-g)‖ := by
      rw [Integrable.toL1_sub f g hf hg,dist_eq_norm]
    _=(∫x : X,‖(f-g) x‖ ∂μ) :=
      L1.norm_of_fun_eq_integral_norm (hf.sub hg)
    _=_ := rfl

/-- Restrict actual global integrability, then form the actual L1 quotient. -/
def toLocalL1 {m : ℕ} (H : ℕ) (f : CoordinateSpace m→ℝ)
    (hf : Integrable f (volume : Measure (CoordinateSpace m))) : LocalL1 m H :=
  (show Integrable f (boxMeasure m H) from hf.integrableOn).toL1 f

theorem coe_toLocalL1 {m : ℕ} (H : ℕ) (f : CoordinateSpace m→ℝ)
    (hf : Integrable f (volume : Measure (CoordinateSpace m))) :
    (toLocalL1 H f hf : CoordinateSpace m→ℝ)=ᵐ[boxMeasure m H] f := by
  have hlocal : Integrable f (boxMeasure m H) := hf.integrableOn
  exact hlocal.coeFn_toL1

theorem norm_toLocalL1 {m : ℕ} (H : ℕ) (f : CoordinateSpace m→ℝ)
    (hf : Integrable f (volume : Measure (CoordinateSpace m))) :
    ‖toLocalL1 H f hf‖=(∫x in coordinateBox m H,‖f x‖ ∂volume) := by
  have hlocal : Integrable f (boxMeasure m H) := hf.integrableOn
  exact L1.norm_of_fun_eq_integral_norm hlocal

theorem dist_toLocalL1 {m : ℕ} (H : ℕ) (f g : CoordinateSpace m→ℝ)
    (hf : Integrable f (volume : Measure (CoordinateSpace m)))
    (hg : Integrable g (volume : Measure (CoordinateSpace m))) :
    dist (toLocalL1 H f hf) (toLocalL1 H g hg)=
      (∫x in coordinateBox m H,‖f x-g x‖ ∂volume) := by
  exact integrable_toL1_dist_eq_integral_norm (boxMeasure m H) f g
    (show Integrable f (boxMeasure m H) from hf.integrableOn)
    (show Integrable g (boxMeasure m H) from hg.integrableOn)

theorem toLocalL1_eq_iff {m : ℕ} (H : ℕ) (f g : CoordinateSpace m→ℝ)
    (hf : Integrable f (volume : Measure (CoordinateSpace m)))
    (hg : Integrable g (volume : Measure (CoordinateSpace m))) :
    toLocalL1 H f hf=toLocalL1 H g hg ↔ f=ᵐ[boxMeasure m H] g := by
  exact Integrable.toL1_eq_toL1_iff f g
    (show Integrable f (boxMeasure m H) from hf.integrableOn)
    (show Integrable g (boxMeasure m H) from hg.integrableOn)

def localCut {m : ℕ} (H : ℕ) (r : ℝ) (hr : 0<r)
    (A : Finset (Lattice.Point m)) : LocalL1 m H :=
  toLocalL1 H (scaledCutFunction r A) (integrable_scaledCutFunction hr A)

def localPrototype {m : ℕ} (H : ℕ) (Q : Finset (Lattice.Point m)) (n : ℕ)
    (s0 : ℝ) (hs0 : 0<s0) (code : Q→Fin (n+1)) : LocalL1 m H :=
  toLocalL1 H (alphabetTileProfile Q n code s0)
    (integrable_alphabetTileProfile hs0 Q n code)

theorem dist_localCut_localCut {m : ℕ} (H : ℕ)
    (r t : ℝ) (hr : 0<r) (ht : 0<t)
    (A B : Finset (Lattice.Point m)) :
    dist (localCut H r hr A) (localCut H t ht B)=
      (∫x in coordinateBox m H,
        ‖scaledCutFunction r A x-scaledCutFunction t B x‖ ∂volume) :=
  dist_toLocalL1 H (scaledCutFunction r A) (scaledCutFunction t B)
    (integrable_scaledCutFunction hr A) (integrable_scaledCutFunction ht B)

theorem dist_localCut_localPrototype {m : ℕ} (H : ℕ)
    (r : ℝ) (hr : 0<r) (A : Finset (Lattice.Point m))
    (Q : Finset (Lattice.Point m)) (n : ℕ) (s0 : ℝ) (hs0 : 0<s0)
    (code : Q→Fin (n+1)) :
    dist (localCut H r hr A) (localPrototype H Q n s0 hs0 code)=
      (∫x in coordinateBox m H,
        ‖scaledCutFunction r A x-alphabetTileProfile Q n code s0 x‖ ∂volume) :=
  dist_toLocalL1 H (scaledCutFunction r A) (alphabetTileProfile Q n code s0)
    (integrable_scaledCutFunction hr A)
    (integrable_alphabetTileProfile hs0 Q n code)

theorem dist_localPrototype_localPrototype {m : ℕ} (H : ℕ)
    (Q : Finset (Lattice.Point m)) (n : ℕ)
    (s t : ℝ) (hs : 0<s) (ht : 0<t) (code code' : Q→Fin (n+1)) :
    dist (localPrototype H Q n s hs code) (localPrototype H Q n t ht code')=
      (∫x in coordinateBox m H,
        ‖alphabetTileProfile Q n code s x-alphabetTileProfile Q n code' t x‖ ∂volume) :=
  dist_toLocalL1 H (alphabetTileProfile Q n code s) (alphabetTileProfile Q n code' t)
    (integrable_alphabetTileProfile hs Q n code)
    (integrable_alphabetTileProfile ht Q n code')

/-- The fixed-reference-scale family is chosen before cuts or later scales. -/
def localPrototypeFamily {m : ℕ} (H : ℕ) (Q : Finset (Lattice.Point m)) (n : ℕ)
    (s0 : ℝ) (hs0 : 0<s0) : Set (LocalL1 m H) :=
  Set.range (localPrototype H Q n s0 hs0)

theorem localPrototype_mem_family {m : ℕ} (H : ℕ) (Q : Finset (Lattice.Point m))
    (n : ℕ) (s0 : ℝ) (hs0 : 0<s0) (code : Q→Fin (n+1)) :
    localPrototype H Q n s0 hs0 code∈localPrototypeFamily H Q n s0 hs0 :=
  ⟨code,rfl⟩

theorem localPrototypeFamily_finite {m : ℕ} (H : ℕ)
    (Q : Finset (Lattice.Point m)) (n : ℕ) (s0 : ℝ) (hs0 : 0<s0) :
    (localPrototypeFamily H Q n s0 hs0).Finite :=
  Set.finite_range (localPrototype H Q n s0 hs0)

theorem localPrototypeFamily_card_le {m : ℕ} (H : ℕ)
    (Q : Finset (Lattice.Point m)) (n : ℕ) (s0 : ℝ) (hs0 : 0<s0) :
    Nat.card (localPrototypeFamily H Q n s0 hs0)≤(n+1)^Q.card := by
  classical
  let π : (Q→Fin (n+1))→localPrototypeFamily H Q n s0 hs0 :=
    fun code => ⟨localPrototype H Q n s0 hs0 code,⟨code,rfl⟩⟩
  have hπ : Function.Surjective π := by
    rintro ⟨f,hf⟩
    rcases hf with ⟨code,hcode⟩
    refine ⟨code,?_⟩
    exact Subtype.ext hcode
  calc
    Nat.card (localPrototypeFamily H Q n s0 hs0)≤Nat.card (Q→Fin (n+1)) :=
      Nat.card_le_card_of_surjective π hπ
    _=(n+1)^Q.card := by
      rw [Nat.card_eq_fintype_card]
      simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]

theorem exists_finite_localPrototype_family {m : ℕ} (H : ℕ)
    (Q : Finset (Lattice.Point m)) (n : ℕ) (s0 : ℝ) (hs0 : 0<s0) :
    ∃P : Set (LocalL1 m H),P.Finite ∧ Nat.card P≤(n+1)^Q.card ∧
      ∀code : Q→Fin (n+1),localPrototype H Q n s0 hs0 code∈P := by
  refine ⟨localPrototypeFamily H Q n s0 hs0,
    localPrototypeFamily_finite H Q n s0 hs0,
    localPrototypeFamily_card_le H Q n s0 hs0,?_⟩
  exact localPrototype_mem_family H Q n s0 hs0

theorem localPrototype_zero_resolution {m : ℕ} (H : ℕ)
    (Q : Finset (Lattice.Point m)) (s0 : ℝ) (hs0 : 0<s0)
    (code : Q→Fin (0+1)) :
    localPrototype H Q 0 s0 hs0 code=0 := by
  apply norm_eq_zero.mp
  change ‖toLocalL1 H (alphabetTileProfile Q 0 code s0)
    (integrable_alphabetTileProfile hs0 Q 0 code)‖=0
  rw [norm_toLocalL1]
  have he : alphabetTileProfile Q 0 code s0=(fun _x : CoordinateSpace m => (0 : ℝ)) :=
    congrFun (alphabetTileProfile_zero_resolution Q code) s0
  rw [he]
  simp only [norm_zero,integral_zero]

theorem localPrototype_empty_labels {m : ℕ} (H n : ℕ)
    (s0 : ℝ) (hs0 : 0<s0)
    (code : (∅ : Finset (Lattice.Point m))→Fin (n+1)) :
    localPrototype H ∅ n s0 hs0 code=0 := by
  apply norm_eq_zero.mp
  change ‖toLocalL1 H (alphabetTileProfile ∅ n code s0)
    (integrable_alphabetTileProfile hs0 ∅ n code)‖=0
  rw [norm_toLocalL1]
  have he : alphabetTileProfile ∅ n code s0=(fun _x : CoordinateSpace m => (0 : ℝ)) := by
    classical
    funext x
    simp [alphabetTileProfile,finiteTileModel]
  rw [he]
  simp only [norm_zero,integral_zero]

end
end RicciVerification.HeisenbergCutL1Representation

#print axioms RicciVerification.HeisenbergCutL1Representation.boxMeasure
#print axioms RicciVerification.HeisenbergCutL1Representation.LocalL1
#print axioms RicciVerification.HeisenbergCutL1Representation.integrable_toL1_dist_eq_integral_norm
#print axioms RicciVerification.HeisenbergCutL1Representation.toLocalL1
#print axioms RicciVerification.HeisenbergCutL1Representation.coe_toLocalL1
#print axioms RicciVerification.HeisenbergCutL1Representation.norm_toLocalL1
#print axioms RicciVerification.HeisenbergCutL1Representation.dist_toLocalL1
#print axioms RicciVerification.HeisenbergCutL1Representation.toLocalL1_eq_iff
#print axioms RicciVerification.HeisenbergCutL1Representation.localCut
#print axioms RicciVerification.HeisenbergCutL1Representation.localPrototype
#print axioms RicciVerification.HeisenbergCutL1Representation.dist_localCut_localCut
#print axioms RicciVerification.HeisenbergCutL1Representation.dist_localCut_localPrototype
#print axioms RicciVerification.HeisenbergCutL1Representation.dist_localPrototype_localPrototype
#print axioms RicciVerification.HeisenbergCutL1Representation.localPrototypeFamily
#print axioms RicciVerification.HeisenbergCutL1Representation.localPrototype_mem_family
#print axioms RicciVerification.HeisenbergCutL1Representation.localPrototypeFamily_finite
#print axioms RicciVerification.HeisenbergCutL1Representation.localPrototypeFamily_card_le
#print axioms RicciVerification.HeisenbergCutL1Representation.exists_finite_localPrototype_family
#print axioms RicciVerification.HeisenbergCutL1Representation.localPrototype_zero_resolution
#print axioms RicciVerification.HeisenbergCutL1Representation.localPrototype_empty_labels