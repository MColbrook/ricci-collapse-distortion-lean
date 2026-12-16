module

public import RicciVerification.GrushinPushHomeomorph

/-! Exact finite polygon data in Wu's 49-block construction.
The half-path and its two reflections are transcribed from p. 643 of
Jang-Mei Wu, Bilipschitz embedding of Grushin plane in R^3 (2015),
DOI 10.2422/2036-2145.201208_008; signs were read from the rendered
publisher PDF. Coordinates are doubled integers. All finite checks use
kernel reduction (`decide`), not native execution. This verifies the core
data only; recursive tube embeddings are not asserted. -/
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace RicciVerification.Grushin.Wu

/-- Integer coordinates twice the actual Euclidean coordinates. -/
abbrev GridPoint := ℤ × ℤ × ℤ

/-- The actual half-core polygon from the source appendix. -/
def halfCoreVertices : List GridPoint :=
  [(0,0,0),(0,0,3),(0,2,3),(-4,2,3),(-4,-4,3),(4,-4,3),
   (4,0,3),(4,0,5),(4,-4,5),(-4,-4,5),(-4,0,5),(-2,0,5),(-2,0,7)]

/-- Reflection in the plane with actual third coordinate 7/2. -/
def reflectICore (x : GridPoint) : GridPoint := (x.1,x.2.1,14-x.2.2)

/-- Reflection in the plane with actual second plus third coordinate 7/2. -/
def reflectLCore (x : GridPoint) : GridPoint := (x.1,7-x.2.2,7-x.2.1)

/-- The full I-core polygon, traversed in its inherited order. -/
def iCoreVertices : List GridPoint :=
  halfCoreVertices ++ halfCoreVertices.reverse.tail.map reflectICore

/-- The full L-core polygon, traversed in its inherited order. -/
def lCoreVertices : List GridPoint :=
  halfCoreVertices ++ halfCoreVertices.reverse.tail.map reflectLCore

/-- Integer Manhattan length, equal to Euclidean length on each axis edge. -/
def gridStepLength (a b : GridPoint) : ℕ :=
  (b.1-a.1).natAbs+(b.2.1-a.2.1).natAbs+(b.2.2-a.2.2).natAbs

/-- Exact doubled length of a finite axis polygon. -/
def doubledCoreLength (xs : List GridPoint) : ℕ :=
  ((xs.zip xs.tail).map (fun ab => gridStepLength ab.1 ab.2)).sum

/-- Signed half-unit direction of an axis edge. -/
def gridDirection (a b : GridPoint) : GridPoint :=
  (Int.sign (b.1-a.1),Int.sign (b.2.1-a.2.1),Int.sign (b.2.2-a.2.2))

/-- All half-unit steps after the initial point of one axis edge. -/
def gridEdgeTail (a b : GridPoint) : List GridPoint :=
  (List.range (gridStepLength a b)).map fun n =>
    let t := (n : ℤ)+1
    let d := gridDirection a b
    (a.1+t*d.1,a.2.1+t*d.2.1,a.2.2+t*d.2.2)

/-- The actual finite half-unit subdivision, including its initial point. -/
def subdividedCore (xs : List GridPoint) : List GridPoint :=
  match xs with
  | [] => []
  | a :: _ => a :: ((xs.zip xs.tail).flatMap (fun ab => gridEdgeTail ab.1 ab.2))

/-- Centres of the forty-nine consecutive unit I/L pieces. -/
def coreUnitCentres (xs : List GridPoint) : List GridPoint :=
  (List.range 49).map fun n => (subdividedCore xs)[2*n+1]?.getD (0,0,0)

/-- The source 7^3 unit cubes have precisely these doubled centre coordinates. -/
def IsUnitCubeCentre (a : GridPoint) : Prop :=
  -6≤a.1 ∧ a.1≤6 ∧ -6≤a.2.1 ∧ a.2.1≤6 ∧ 1≤a.2.2 ∧ a.2.2≤13 ∧
    a.1 % 2=0 ∧ a.2.1 % 2=0 ∧ a.2.2 % 2=1

instance (a : GridPoint) : Decidable (IsUnitCubeCentre a) := inferInstanceAs (Decidable (_ ∧ _))

/-- Both source polygons have forty-nine genuine unit pieces. -/
theorem core_lengths : doubledCoreLength halfCoreVertices=49 ∧
    doubledCoreLength iCoreVertices=98 ∧ doubledCoreLength lCoreVertices=98 := by decide

/-- Both unit subdivisions have exactly ninety-eight half-unit steps. -/
theorem core_subdivision_lengths :
    (subdividedCore iCoreVertices).length=99 ∧ (subdividedCore lCoreVertices).length=99 := by decide

/-- The complete core endpoints equal the directed source I and L endpoints. -/
theorem core_endpoints :
    (subdividedCore iCoreVertices).head?=some (0,0,0) ∧
    (subdividedCore iCoreVertices).getLast?=some (0,0,14) ∧
    (subdividedCore lCoreVertices).head?=some (0,0,0) ∧
    (subdividedCore lCoreVertices).getLast?=some (0,7,7) := by decide

/-- Every successive subdivided edge has exactly one half-unit axis step. -/
theorem core_half_steps :
    ((subdividedCore iCoreVertices).zip (subdividedCore iCoreVertices).tail).all
      (fun ab => decide (gridStepLength ab.1 ab.2=1))=true ∧
    ((subdividedCore lCoreVertices).zip (subdividedCore lCoreVertices).tail).all
      (fun ab => decide (gridStepLength ab.1 ab.2=1))=true := by decide

/-- Every unit piece passes through one of the source unit-cube centres. -/
theorem core_unit_centres :
    (coreUnitCentres iCoreVertices).length=49 ∧
    (coreUnitCentres lCoreVertices).length=49 ∧
    (coreUnitCentres iCoreVertices).all (fun a => decide (IsUnitCubeCentre a))=true ∧
    (coreUnitCentres lCoreVertices).all (fun a => decide (IsUnitCubeCentre a))=true := by decide

/-- The forty-nine chosen cubes are distinct within each source core. -/
theorem core_unit_centres_nodup :
    (coreUnitCentres iCoreVertices).Nodup ∧ (coreUnitCentres lCoreVertices).Nodup := by decide

/-- Neither half-unit vertex sequence visits the same vertex twice. -/
theorem core_subdivision_nodup :
    (subdividedCore iCoreVertices).Nodup ∧ (subdividedCore lCoreVertices).Nodup := by decide

end RicciVerification.Grushin.Wu
