import CubicalSignatureNativeCompiledAttachmentTower
import CubicalSignatureNativePrefixTables
import CubicalSignatureNativePrefixBinaryRawTableFree

namespace NatCubical.Glue.Sections.SignatureNativeCompiledTableTower

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external totals)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixTables (tabulate tabulateParameter readSlot)
open SignatureNativePrefixRelativeMapSpaces (Product fst snd tensor)
open SignatureNativeArityMotionTables (Tables mapTables)
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawSeed rawCell rawGuard rawAttached seedLeg cellLeg)
open SignatureNativePrefixRecursiveCellTower (Algebra)
open SignatureNativeGuardRelativeAlgebraMaps (binaryTableGuardedAction)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open DependentProduct (Section)

universe u

noncomputable section

abbrev Index : Context.{u} := onePoint.{u+1}

private theorem index_eq {d : Nat} (first next : Index.{u}.At d) : first = next := by
  cases first
  cases next
  rfl

abbrev paths : Paths (SignatureNativeGuardedCellModelsPullbacks.nativeCarrier Index.{u}) :=
  SignatureNativePrefixPaths.native Index.{u}

abbrev index : Shape paths.{u} := external paths Index

/-- The original native total is already a selected small family over
    the declared terminal result index. -/
def entry : Endpoint index.{u} where
  family X := X.total
  change f := f.total
  map_id _ := rfl
  map_comp _ _ := rfl

def motions : Motions entry.{u} where
  value f := (paths f).totalLine
  projects _ := Map.equal_of_apply_eq fun _ => index_eq _ _
  lower f := (paths f).total_lower
  upper f := (paths f).total_upper
  graph f := (paths f).total_graph

variable {K Q : Context.{u}} (q : Map Q K)

private abbrev values : Shape paths.{u} := totals paths

/-- Keep the native total and the generalized external slot as two
    separate coordinates throughout every prefix motion. -/
def atSlot (Q : Context.{u}) : Shape paths.{u} where
  space X := Product (values.space X) Q
  change f := tensor (values.change f) (Map.identityMap Q)
  change_id X := Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun map => map.apply point.1) (values.change_id X)) rfl
  change_comp f g := Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun map => map.apply point.1) (values.change_comp f g)) rfl
  motion f := ⟨fun point => ((values.motion f).apply point.1, Q.restrict point.2 CubeSub.weaken),
    fun point sub => Prod.ext ((values.motion f).natural point.1 sub) (restrict_weaken_lift Q point.2 sub)⟩
  motion_lower f := Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun map => map.apply point.1) (values.motion_lower f)) (restrict_weaken_close Q point.2 false)
  motion_upper f := Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun map => map.apply point.1) (values.motion_upper f)) (restrict_weaken_close Q point.2 true)
  motion_graph f := Map.equal_of_apply_eq fun point =>
    Prod.ext (congrArg (fun map => map.apply point.1) (values.motion_graph f)) rfl

def coordinate (Q : Context.{u}) : Morphism (atSlot Q) (external paths Q) where
  map X := snd (values.space X) Q
  natural _ := rfl
  preserves _ := rfl

def slotValue (Q : Context.{u}) : Morphism (atSlot Q) (total entry motions) where
  map X := fst (values.space X) Q
  natural _ := rfl
  preserves _ := rfl

abbrev input : Shape paths.{u} := tabulate q (coordinate Q)
abbrev parameter : Morphism (input q) (external paths K) := tabulateParameter q (coordinate Q)

variable (face : CofibrantParameterFace Cofibrations.original K)
  (select : Map (faceContext face) Q) (selects : select.thenMap q = inclusion face)

private abbrev guarded := guardShape (input q) (parameter q) face

private def guardClock : Morphism (guarded q face) (external paths (faceContext face)) where
  map X := ⟨fun point => ⟨((parameter q).map X).apply point.val, point.property⟩, fun _ _ => Subtype.ext rfl⟩
  natural _ := rfl
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point.val) ((parameter q).preserves f)).symm

private def constantMap {S T : Context.{u}} (map : Map S T) : Morphism (external paths S) (external paths T) where
  map _ := map
  natural _ := rfl
  preserves _ := Map.equal_of_apply_eq fun point => map.natural point CubeSub.weaken

abbrev chosen : Morphism (guarded q face) (external paths Q) :=
  (guardClock q face).thenMap (constantMap select)

include selects in
private theorem chosen_fits (X : Model Index.{u}) :
    ((chosen q face select).map X).thenMap q =
      ((guardInclusion (input q) (parameter q) face).map X).thenMap (SignatureNativeArityMotionTables.parameter q) :=
  congrArg ((guardClock q face).map X).thenMap selects

def boundary : Morphism (guarded q face) (total entry motions) :=
  (readSlot q (coordinate Q) (guardInclusion (input q) (parameter q) face) (chosen q face select)
    (chosen_fits q face select selects)).thenMap (slotValue Q)

def result : Morphism (input q) index.{u} where
  map _ := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  natural _ := rfl
  preserves _ := rfl

/-- Compile the actual generalized external table and evaluate the
    chosen slot on the original clock guard. -/
def rule : Rule entry motions where
  profile := K
  input := input q
  parameter := parameter q
  face := face
  result := result q
  boundary := boundary q face select selects
  describes := Morphism.ext (funext fun _ =>
    Map.equal_of_apply_eq fun _ => index_eq _ _)

open SignatureNativePrefixGuardedRawTableRule (rawSignature)
open SignatureNativePrefixRawArityMonos (expectedTable)

abbrev rawTheory := rawSignature (A := Index) q face select selects

variable (X : Model Index.{u})

private abbrev original := rawSeed (entry := entry) X
private abbrev rawInput := ((rawTheory q face select selects).input.obj (original X)).total
private abbrev rawFace := ((rawTheory q face select selects).guard.obj (original X)).total

private def indexAtSlot : Map ((atSlot Q).space X) (Product Index Q) :=
  tensor X.total.family.projection (Map.identityMap Q)

private theorem table_fits {d : Nat} (table : ((input q).space X).At d) :
    (mapTables q (a := (coordinate Q).map X) (b := snd Index Q) (indexAtSlot (Q := Q) X) rfl).apply table =
      (expectedTable (A := Index) q).apply (PUnit.unit, table.1) := by
  refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
  intro e probe slot named
  exact Prod.ext (index_eq _ _) (table.2.atArgument probe slot named)

private def nameTable : Map ((input q).space X) (rawInput q face select selects X) where
  apply table := ⟨((PUnit.unit, table.1), table), table_fits q X table⟩
  natural _ _ := Subtype.ext (Prod.ext (Prod.ext (index_eq _ _) rfl) rfl)

private def readTable : Map (rawInput q face select selects X) ((input q).space X) :=
  ⟨fun point => point.val.2, fun _ _ => rfl⟩

private theorem read_clock {d : Nat} (point : (rawInput q face select selects X).At d) :
    ((readTable q face select selects X).apply point).1 = point.val.1.2 :=
  congrArg Sigma.fst point.property

/-- The generalized table is exactly the original raw dependent table:
    its duplicated terminal result index contributes no choice. -/
def cellIso : Iso (rawCell (rule q face select selects) X).total (rawInput q face select selects X) where
  forward := nameTable q face select selects X
  backward := readTable q face select selects X
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext (Prod.ext (index_eq _ _)
    (read_clock q face select selects X point)) rfl)

/-- Membership in the actual written guard is the same at the two
    copies of the recorded external parameter. -/
def guardIso : Iso (rawGuard (rule q face select selects) X).total (rawFace q face select selects X) where
  forward := ⟨fun point => ⟨(nameTable q face select selects X).apply point.val, point.property⟩,
    fun point sub => Subtype.ext ((nameTable q face select selects X).natural point.val sub)⟩
  backward := ⟨fun point => ⟨(readTable q face select selects X).apply point.val, by
      change face.Holds (((readTable q face select selects X).apply point.val).1)
      exact (read_clock q face select selects X point.val).symm ▸
        (show face.Holds point.val.val.1.2 from point.property)⟩,
    fun point sub => Subtype.ext ((readTable q face select selects X).natural point.val sub)⟩
  backward_forward _ := Subtype.ext rfl
  forward_backward point := Subtype.ext ((cellIso q face select selects X).forward_backward point.val)

/-- The chart is computed from the typed table and its original
    selected-slot boundary. It requires no carrier chart or guard
    comparison from the caller. -/
def firstChart : FirstStageChart (rule q face select selects) X (rawTheory q face select selects) where
  cells := cellIso q face select selects X
  guards := guardIso q face select selects X
  result := Map.equal_of_apply_eq fun _ => index_eq _ _
  onGuard := rfl
  onBoundary := rfl

section Binary

private def bits : Context.{u} where
  At _ := ULift Bool
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent _ _ _ _ := rfl

abbrev binarySlots (K : Context.{u}) : Map (Product bits K) K := snd bits K

def firstSlot (face : CofibrantParameterFace Cofibrations.original K) : Map (faceContext face) (Product bits K) :=
  ⟨fun point => (⟨false⟩, point.val), fun _ _ => rfl⟩


abbrev binaryRule : Rule entry motions := rule (binarySlots K) face (firstSlot face) rfl

abbrev binaryTheory := SignatureNativePrefixBinaryRawTable.theory face

def binaryFirstChart : FirstStageChart (binaryRule face) X (binaryTheory face) :=
  firstChart (binarySlots K) face (firstSlot face) rfl X

private def compose {A D E : Context.{u}} (first : Iso A D) (later : Iso D E) : Iso A E where
  forward := first.forward.thenMap later.forward
  backward := later.backward.thenMap first.backward
  backward_forward point := (congrArg first.backward.apply (later.backward_forward (first.forward.apply point))).trans
    (first.backward_forward point)
  forward_backward point := (congrArg later.forward.apply (first.forward_backward (later.backward.apply point))).trans
    (later.forward_backward point)

/-- The binary specialization really has two independent coordinates
    from the original recursive carrier and one external clock. -/
def binaryInput : Iso (rawCell (binaryRule face) X).total
    (Product (Product (original X).total (original X).total) K) :=
  compose (binaryFirstChart face X).cells (SignatureNativePrefixBinaryRawTable.arityIso face (original X))

def binaryGuard : Iso (rawGuard (binaryRule face) X).total
    (Product (Product (original X).total (original X).total) (faceContext face)) :=
  compose (binaryFirstChart face X).guards (SignatureNativePrefixBinaryRawTable.guardIso face (original X))

theorem binaryBoundary_first {d : Nat} (point : (rawGuard (binaryRule face) X).total.At d) :
    ((binaryRule face).boundary.map X).apply point = ((binaryGuard face X).forward.apply point).1.1 :=
  (congrArg (fun map => map.apply point) (binaryFirstChart face X).onBoundary).trans
    (SignatureNativePrefixBinaryRawTable.boundary_reads face (original X)
      ((binaryFirstChart face X).guards.forward.apply point))

open SignatureNativePathInputRule (Clock clockGuard)

abbrev signedRule : Rule entry.{u} motions := binaryRule (K := Clock.{u}) clockGuard

variable {O : OrdinalShape.{u}} (start : O.Index) (noLast : ∀ stage, ∃ later, O.before stage later)

abbrev history := SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.history
  (O := O) (binaryTheory face) (binaryFirstChart face X).stage start

/-- In the binary case the two coordinate representatives and the
    original clock yield the arity and guard continuity of the actual
    ordinal completion starting from the compiled attachment. -/
abbrev completion : (history face X start).Complete :=
  SignatureNativePrefixBinaryRawTable.completion face (binaryFirstChart face X).stage start noLast

variable {start} (least : ∀ stage, O.atOrBefore start stage)

/-- All-rank strict maps of the completed binary algebra are the
    original compiled seed and attachment requests. -/
def mappingIso (target : Algebra (binaryTheory face)) :
    Iso (StrictMaps (binaryTableGuardedAction face).input (completion face X start noLast).algebra target)
      ((binaryFirstChart face X).AttachmentCubes (binaryTableGuardedAction face) target) :=
  (binaryFirstChart face X).completionIso (binaryTableGuardedAction face) target least (completion face X start noLast)

abbrev attachmentUnit : SignatureNativePrefixRecursiveCellTower.Move (rawAttached (binaryRule face) X)
    (completion face X start noLast).algebra.carrier :=
  (binaryFirstChart face X).attachmentUnit least (completion face X start noLast)

theorem attachmentUnit_seed :
    (seedLeg (binaryRule face) X).thenDo (attachmentUnit face X noLast least) =
      (binaryFirstChart face X).seedUnit least (completion face X start noLast) :=
  (binaryFirstChart face X).attachmentUnit_seed least (completion face X start noLast)

theorem attachmentUnit_cell :
    (cellLeg (binaryRule face) X).thenDo (attachmentUnit face X noLast least) =
      (binaryFirstChart face X).cellMove.thenDo ((completion face X start noLast).algebra.evaluate
        ((binaryFirstChart face X).seedUnit least (completion face X start noLast))) :=
  (binaryFirstChart face X).attachmentUnit_cell least (completion face X start noLast)

end Binary

end
end NatCubical.Glue.Sections.SignatureNativeCompiledTableTower
