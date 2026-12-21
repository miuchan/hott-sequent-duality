import CubicalSignatureNativeCompiledFiniteTableMaps
import CubicalSignatureNativeCompiledBinaryTableExample
import CubicalSignatureNativeIndexedCompiledTower
import CubicalSignatureNativeCompiledVerticalExample

namespace NatCubical.Glue.Sections.SignatureNativeMixedCompiledFiniteTables

open SignatureNativeCompiledBinaryTableExample (model vertex distinct)
open SignatureNativeCompiledVerticalExample (stages)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (clockGuard_iff)
open SignatureNativeGuardedCellFilling (faceContext)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativeCompiledAttachmentTower (rawSeed rawGuard)
open SignatureNativeCompiledFiniteTableTower (Discrete Values)
open SignatureNativeIndexedGuardedOperations (signature FamilyAlgebra)
open SignatureNativePrefixArityContinuity (finiteBound)
open SignatureNativePrefixRecursiveCellTower (Algebra Object)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps)
open RelativeMapHomotopy (endPosition)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

noncomputable section

abbrev Label := ULift.{1} Bool
def size (label : Label) : Nat := if label.down then 2 else 1
abbrev Slots (label : Label) := Fin (size label)

private def zeroSlot (label : Label) : Slots label :=
  ⟨0, by cases label with | up bit => cases bit <;> decide⟩

def pick (label : Label) : Map (faceContext clockGuard.{0}) (Discrete (Slots label)) :=
  ⟨fun _ => ⟨zeroSlot label⟩, fun _ _ => rfl⟩

abbrev rules (label : Label) := SignatureNativeCompiledFiniteTableTower.compiled clockGuard (pick label)
abbrev theories (label : Label) := SignatureNativeCompiledFiniteTableTower.theory clockGuard (pick label)
abbrev charts (label : Label) := SignatureNativeCompiledFiniteTableTower.firstChart clockGuard (pick label) model
abbrev actions (label : Label) := SignatureNativeCompiledFiniteTableMaps.guardedAction clockGuard (pick label)

private abbrev carrier : Object SignatureNativeCompiledTableTower.Index.{0} :=
  rawSeed (entry := SignatureNativeCompiledTableTower.entry) model

abbrev Observed (label : Label) := Product (Values (Slots label) carrier.total) (faceContext clockGuard)

def chosenClock (side : Bool) : (faceContext clockGuard.{0}).At 0 :=
  ⟨(show Clock.{0}.At 0 from ⟨endPosition side⟩), (clockGuard_iff.{0} _).mpr ⟨side, rfl⟩⟩

def namedValues (label : Label) (slot : Slots label) : carrier.total.At 0 := vertex (decide (slot.val ≠ 0))

def signedInput (label : Label) (side : Bool) : (rawGuard (rules label) model).total.At 0 :=
  (charts label).guards.backward.apply ((SignatureNativeCompiledFiniteTableTower.guardIso clockGuard (pick label) carrier).backward.apply
    (namedValues label, chosenClock side))

/-- Both labels retain the complete original table, with different numbers
    of independent slots, at each original signed clock. -/
theorem reads_table (label : Label) (side : Bool) :
    (SignatureNativeCompiledFiniteTableTower.guardIso clockGuard (pick label) carrier).forward.apply
      ((charts label).guards.forward.apply (signedInput label side)) = (namedValues label, chosenClock side) :=
  (congrArg (SignatureNativeCompiledFiniteTableTower.guardIso clockGuard (pick label) carrier).forward.apply
    ((charts label).guards.forward_backward _)).trans
    ((SignatureNativeCompiledFiniteTableTower.guardIso clockGuard (pick label) carrier).forward_backward _)

theorem reads_boundary (label : Label) (side : Bool) :
    ((rules label).boundary.map model).apply (signedInput label side) = vertex false := by
  have raw := congrArg (fun map => map.apply (signedInput label side)) (charts label).onBoundary
  exact raw.trans ((SignatureNativeCompiledFiniteTableTower.boundary_reads clockGuard (pick label) carrier _).trans
    (congrArg (fun (table : (Observed label).At 0) => table.1 (pick label |>.apply table.2).down) (reads_table label side)))

theorem widths : size ⟨false⟩ = 1 ∧ size ⟨true⟩ = 2 := ⟨rfl, rfl⟩

theorem two_slots_distinct : namedValues ⟨true⟩ ⟨0, by decide⟩ ≠ namedValues ⟨true⟩ ⟨1, by decide⟩ :=
  distinct

private def evaluate (label : Label) : SignatureNativePrefixRecursiveCellTower.Move
    ((theories label).input.obj carrier) carrier where
  val := ⟨fun point => ((SignatureNativeCompiledFiniteTableTower.arityIso clockGuard (pick label) carrier).forward.apply point).1
    (zeroSlot label), fun point sub =>
    congrArg (fun table => table.1 (zeroSlot label))
      ((SignatureNativeCompiledFiniteTableTower.arityIso clockGuard (pick label) carrier).forward.natural point sub)⟩
  property := Map.equal_of_apply_eq fun point => by
    cases carrier.project.apply (((SignatureNativeCompiledFiniteTableTower.arityIso clockGuard (pick label) carrier).forward.apply point).1
      (zeroSlot label))
    cases ((theories label).input.obj carrier).project.apply point
    rfl

/-- The shared raw target really carries both chosen-slot operations. -/
def nativeTarget : Algebra (signature theories) :=
  FamilyAlgebra.name theories ⟨carrier, evaluate, fun label => Map.equal_of_apply_eq fun point =>
    (SignatureNativeCompiledFiniteTableTower.boundary_reads clockGuard (pick label) carrier point).symm⟩

private theorem noLast (a : stages.Index) : ∃ b, stages.before a b := ⟨a + 1, Nat.lt_succ_self a⟩

private theorem least (a : stages.Index) : stages.atOrBefore 0 a := by
  cases a with
  | zero => exact .inl rfl
  | succ a => exact .inr (Nat.zero_lt_succ a)

abbrev chart := SignatureNativeIndexedCompiledTower.chart rules model theories charts
abbrev action : GuardedAction (signature theories) :=
  SignatureNativeIndexedGuardedMapSpaces.joinedGuardedAction theories actions

/-- One- and two-slot compiled operations complete together on the same
    actual carrier, using the finite bound of each original slot set. -/
def complete := SignatureNativeIndexedCompiledTower.complete (O := stages) rules model theories charts 0 noLast
  (fun label {_} system => SignatureNativeCompiledFiniteTableTower.input_continuous clockGuard (pick label) system
    (finiteBound (fun i : Slots label => i) (fun i => ⟨i, rfl⟩)))
  (fun label {_} system => SignatureNativeCompiledFiniteTableTower.guard_continuous clockGuard (pick label) system
    (finiteBound (fun i : Slots label => i) (fun i => ⟨i, rfl⟩)))

def mappingIso (target : Algebra (signature theories)) :
    Iso (StrictMaps action.input complete.algebra target) (chart.AttachmentCubes action target) :=
  SignatureNativeIndexedCompiledTower.mappingIso rules model theories charts actions least complete target

abbrev nativeAllRanks := mappingIso nativeTarget

end
end NatCubical.Glue.Sections.SignatureNativeMixedCompiledFiniteTables
