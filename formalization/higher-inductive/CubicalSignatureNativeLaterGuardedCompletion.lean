import CubicalSignatureNativeWrittenCubicalFreeModels
import CubicalSignatureNativeRelativeKanMappingUniform
import CubicalSignatureNativeRelativeRestrictionHomotopy
import CubicalSignatureNativePrefixRecursiveCellAcyclic
import CubicalSignatureNativeGuardRelativeAlgebraMaps
import CubicalSignatureNativePrefixSliceTestHomotopies

namespace NatCubical.Glue.Sections.SignatureNativeLaterGuardedCompletion

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor Signature Algebra Preserves)
open SignatureNativePrefixRecursiveCellAcyclic (underAlgebra advance_acyclic)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open SignatureNativeRecursiveAlgebraMapSpaces (ArityAction constantCube)
open SignatureNativePrefixRelativeMapSpaces (Space atZero fromZero restrict_zero)
open SignatureNativePathInputRule
  (evaluateCube evaluateCube_natural evaluateCube_map evaluateCube_constant evaluateCube_endpoint newestClock)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)

universe u

noncomputable section

variable {A : Context.{u}} {X Y : Object A}

def endMove (line : RelativeMapHomotopy X.project Y.project) (side : Bool) : Move X Y :=
  ⟨(line.atEnd side).value, Map.equal_of_apply_eq (line.atEnd side).over⟩

private def nameLine (line : RelativeMapHomotopy X.project Y.project) :
    (Space X.project Y.project).At 1 where
  val := {
    apply point := evaluateCube Y.total (line.line point.1) point.2
    natural point sub := (evaluateCube_natural Y.total (line.line point.1) point.2 sub).trans
      (congrArg (fun value => evaluateCube Y.total value ((representable 1).restrict point.2 sub))
        (line.natural point.1 sub)) }
  property := Map.equal_of_apply_eq fun point =>
    (evaluateCube_map Y.project (line.line point.1) point.2).trans
      ((congrArg (fun value => evaluateCube A value point.2) (line.lineAt point.1)).trans
        (evaluateCube_constant A (X.project.apply point.1) point.2))

private theorem clock_end {d : Nat} (clock : (representable 0).At d) (side : Bool) :
    (representable 1).restrict (newestClock d) (CubeSub.close side) =
      (cubeMap (CubeSub.close side : CubeSub 1 0)).apply clock := by
  induction clock using Quot.ind with
  | mk raw =>
    apply congrArg (Quot.mk _)
    funext axis
    refine Fin.cases ?_ (fun impossible => nomatch impossible) axis
    cases side <;> rfl

private theorem nameLine_end (line : RelativeMapHomotopy X.project Y.project) (side : Bool) :
    (Space X.project Y.project).restrict (nameLine line) (CubeSub.close side) = constantCube 0 (endMove line side) := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  rintro d ⟨point, clock⟩
  change evaluateCube Y.total (line.line point) ((cubeMap (CubeSub.close side : CubeSub 1 0)).apply clock) =
    Y.total.restrict (line.line point) (CubeSub.close side)
  rw [← clock_end clock side]
  exact evaluateCube_endpoint Y.total (line.line point) side

private def readLine (cube : (Space X.project Y.project).At 1) :
    RelativeMapHomotopy X.project Y.project where
  line {d} point := cube.val.apply (X.total.restrict point CubeSub.weaken, newestClock d)
  lineAt point :=
    (congrArg (fun map => map.apply (X.total.restrict point CubeSub.weaken, newestClock _)) cube.property).trans
      (X.project.natural point CubeSub.weaken).symm
  natural point sub := (cube.val.natural _ sub.lift).trans
    (congrArg cube.val.apply (Prod.ext (restrict_weaken_lift X.total point sub) rfl))

private theorem readLine_end (cube : (Space X.project Y.project).At 1) (side : Bool) :
    ((readLine cube).atEnd side).value =
      (atZero X.project Y.project ((Space X.project Y.project).restrict cube (CubeSub.close side))).val := by
  apply Map.equal_of_apply_eq
  intro d point
  change Y.total.restrict (cube.val.apply (X.total.restrict point CubeSub.weaken, newestClock d)) (CubeSub.close side) = _
  exact (cube.val.natural _ _).trans
    (congrArg cube.val.apply (Prod.ext (restrict_weaken_close X.total point side)
      (clock_end (Quot.mk _ (Fin.elim0 : CubeSub 0 d)) side)))

variable {arity : Endofunctor A}

/-- A cubical action on evaluated arities transports a whole relative line
    while keeping the fixed result parameter. -/
def arityLine (action : ArityAction arity) (line : RelativeMapHomotopy X.project Y.project) :
    RelativeMapHomotopy (arity.obj X).project (arity.obj Y).project :=
  readLine (action.apply.apply (nameLine line))

theorem arityLine_end (action : ArityAction arity)
    (line : RelativeMapHomotopy X.project Y.project) (side : Bool) :
    ((arityLine action line).atEnd side).value = (arity.map (endMove line side)).val :=
  (readLine_end _ side).trans
    (congrArg (fun cube => (atZero (arity.obj X).project (arity.obj Y).project cube).val)
      (((action.apply.natural (nameLine line) (CubeSub.close side)).trans
        (congrArg action.apply.apply (nameLine_end line side))).trans (action.constant 0 (endMove line side))))

open SignatureNativePrefixRelativeMapSpaces (restrict)
open SignatureNativeRelativeRestrictionHomotopy (toMember toMember_upper toMember_same_lower)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (ContractedFibres)

private def retraction (unit : Move X Y)
    (old : ContractedFibres (restrict X.project X.project Y.project unit.val unit.property)) : Move Y X :=
  atZero Y.project X.project (old.centre.apply (fromZero X.project X.project (Move.id X)))

private theorem retraction_exact (unit : Move X Y)
    (old : ContractedFibres (restrict X.project X.project Y.project unit.val unit.property)) :
    unit.thenDo (retraction unit old) = Move.id X :=
  Subtype.ext ((restrict_zero X.project X.project Y.project unit.val unit.property _).symm.trans
    (congrArg (fun cube => (atZero X.project X.project cube).val) (old.sectionAt _)))

private theorem arityLine_end_of (action : ArityAction arity) (line : RelativeMapHomotopy X.project Y.project)
    (side : Bool) (move : Move X Y) (reads : (line.atEnd side).value = move.val) :
    ((arityLine action line).atEnd side).value = (arity.map move).val :=
  (arityLine_end action line side).trans (congrArg (fun selected => (arity.map selected).val) (Subtype.ext reads))

/-- If restriction out of the extension has contracted fibres at the
    original and extended displays, any evaluated cubical arity carries
    the unit to a test weak equivalence. -/
theorem arity_unit_weak {test : Tests.{u}} (homotopies : Laws test) (action : ArityAction arity)
    (unit : Move X Y)
    (old : ContractedFibres (restrict X.project X.project Y.project unit.val unit.property))
    (next : ContractedFibres (restrict X.project Y.project Y.project unit.val unit.property)) :
    test.weak (arity.map unit).val := by
  let back := retraction unit old
  let composite := back.thenDo unit
  have source : (arity.map unit).val.thenMap (arity.map back).val = Map.identityMap (arity.obj X).total :=
    (arity.map_comp_val unit back).symm.trans
      (congrArg Subtype.val ((congrArg arity.map (retraction_exact unit old)).trans (arity.map_id X)))
  have same : unit.val.thenMap composite.val = unit.val.thenMap (Move.id Y).val :=
    congrArg (fun move : Move X X => (move.thenDo unit).val) (retraction_exact unit old)
  let first := toMember unit.val unit.property next composite
  let last := toMember unit.val unit.property next (Move.id Y)
  have firstEnd := arityLine_end_of action first true composite (toMember_upper unit.val unit.property next composite)
  have lastEnd := arityLine_end_of action last true (Move.id Y)
    (toMember_upper unit.val unit.property next (Move.id Y))
  have startSame : ((arityLine action first).atEnd false).value = ((arityLine action last).atEnd false).value :=
    (arityLine_end action first false).trans
      ((congrArg (fun move => (arity.map move).val)
        (Subtype.ext (toMember_same_lower unit.val unit.property next same))).trans
        (arityLine_end action last false).symm)
  have lastWeak : test.weak ((arityLine action last).atEnd true).value :=
    ((lastEnd.trans (congrArg Subtype.val (arity.map_id Y))).symm ▸ homotopies.identity _)
  have target : test.weak ((arity.map back).val.thenMap (arity.map unit).val) := by
    change test.weak ((arity.map back).thenDo (arity.map unit)).val
    rw [← arity.map_comp]
    exact firstEnd ▸ (homotopies.sameCylinder (arityLine action first)).mp
      (startSame ▸ (homotopies.sameCylinder (arityLine action last)).mpr lastWeak)
  exact homotopies.inverseWeak (arity.map unit).val (arity.map back).val (source.symm ▸ homotopies.identity _) target

open SignatureNativeRelativeKanSmallness (Small nativeModel nativeSeedUnit nativeSeedUnit_over nativeSeedUnit_mono)
open SignatureNativeRelativeKanMappingUniform (nativeContracted)

variable {theory : Signature A} (old : Algebra theory)

/-- A subsequent operation on the new display, extending the old
    operation on every original input. The native guard is unchanged. -/
structure Extension (unit : Move old.carrier Y) where
  operation : Move (theory.input.obj Y) Y
  agrees : (theory.includeGuard Y).val.thenMap operation.val = (theory.boundary Y).val
  old_inputs : (theory.input.map unit).val.thenMap operation.val = old.operation.val.thenMap unit.val

def Extension.algebra {unit : Move old.carrier Y} (extension : Extension old unit) : Algebra theory :=
  ⟨Y, extension.operation, extension.agrees⟩

theorem Extension.preserves {unit : Move old.carrier Y} (extension : Extension old unit) :
    Preserves theory old (extension.algebra old) unit :=
  extension.old_inputs.symm

/-- The actual relative successor attaches one original cell with its
    guard and old input overlaps. A retraction of this attaching stage
    constructs the required operation on the new carrier itself. -/
theorem extension_of_weak {test : Tests.{u}} (attachments : SignatureNativePrefixRecursiveCellAcyclic.Laws test.weak)
    (lifting : TestLifting test) (unit : Move old.carrier Y) (monic : Mono unit.val)
    (fibrant : test.relative Y.project)
    (inputWeak : test.weak (theory.input.map unit).val) (guardWeak : test.weak (theory.guard.map unit).val) :
    Nonempty (Extension old unit) := by
  let stage := underAlgebra old unit monic
  let later := stage.advance
  obtain ⟨monoLater, weakLater⟩ := advance_acyclic attachments stage inputWeak guardWeak
  obtain ⟨back, fixes, over⟩ := (lifting.relative_iff Y.project).mp fibrant later.inclusion.val monoLater weakLater
    (Map.identityMap Y.total) later.after.project later.inclusion.property.symm
  let operation : Move (theory.input.obj Y) Y := later.operation.thenDo ⟨back, over⟩
  exact ⟨⟨operation, (congrArg (fun map => map.thenMap back) later.boundary_eq).trans
    (congrArg (theory.boundary Y).val.thenMap fixes),
    (congrArg (fun map => map.thenMap back) stage.keeps_previous).trans
      (congrArg stage.operation.val.thenMap fixes)⟩⟩

variable (smallBase : Small.{u} A) (smallOld : Small.{u} old.carrier.total)

abbrev completed : Object A :=
  ⟨(nativeModel old.carrier smallBase smallOld).family.total,
    (nativeModel old.carrier smallBase smallOld).family.projection⟩

def completionUnit : Move old.carrier (completed old smallBase smallOld) :=
  ⟨nativeSeedUnit old.carrier smallBase smallOld, nativeSeedUnit_over old.carrier smallBase smallOld⟩

/-- Install the subsequent guarded operation on the actual small
    completion of the earlier display. This works for an arity that
    depends on the whole display, including its newly completed cubes. -/
theorem extend_completion {test : Tests.{u}}
    (homotopies : Laws test) (attachments : SignatureNativePrefixRecursiveCellAcyclic.Laws test.weak)
    (lifting : TestLifting test) (action : GuardedAction theory)
    (chosen : Kan Cofibrations.original old.carrier.project)
    (fibrant : test.relative (completed old smallBase smallOld).project) :
    Nonempty (Extension old (completionUnit old smallBase smallOld)) := by
  let unit := completionUnit old smallBase smallOld
  let target := completed old smallBase smallOld
  let oldFibres := nativeContracted old.carrier old.carrier smallBase smallOld chosen
  let nextFibres := nativeContracted old.carrier target smallBase smallOld (nativeModel old.carrier smallBase smallOld).kan
  exact extension_of_weak old attachments lifting unit
    (fun _ => nativeSeedUnit_mono old.carrier smallBase smallOld) fibrant
    (arity_unit_weak homotopies action.input unit oldFibres nextFibres)
    (arity_unit_weak homotopies action.guard unit oldFibres nextFibres)

section Written

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativeGeneratedCompiledTower (ArityChart)
open SignatureNativeRawBoundaryDescent (Overlap)
open SignatureNativeRawCubicalBoundaryActions (Stable Respects guardAction)
open SignatureNativeRecursiveAlgebraMapSpaces (variableAction)
open SignatureNativeWrittenCubicalFreeModels (action)

universe v

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm}
  {target : Target entry host site written} {full : Guard scope.base} {I : Type v}
  (presentation : Presentation (motion := motion) target full I) (model : P.models.Obj)
  {F : Endofunctor (D.space model)} (parameter : Parameter F scope.base)
  (chart : ArityChart presentation.rule model parameter)
  (faces : ∀ i, SignatureNativeRawValueReads.Face model presentation parameter chart i)
  (overlap : Overlap parameter (fun i => (faces i).expression)) (recipe : Generated F)
  (input : ArityAction F) (stable : Stable parameter input)
  (checks : ∀ i, Respects (faces i).expression (guardAction input parameter stable (presentation.clauses i).face) variableAction)

include input stable checks in
/-- The compiled written boundary supplies the input and original guard
    actions used for extension. The same checked clause expressions
    give the entire guard of the new operation. -/
theorem extend_written_completion {test : Tests.{u}}
    (homotopies : Laws test) (attachments : SignatureNativePrefixRecursiveCellAcyclic.Laws test.weak)
    (lifting : TestLifting test)
    (original : Algebra (SignatureNativeWrittenCubicalFreeModels.theory presentation model parameter chart faces overlap recipe))
    (base : Small.{u} (D.space model)) (seed : Small.{u} original.carrier.total)
    (chosen : Kan Cofibrations.original original.carrier.project)
    (fibrant : test.relative (completed original base seed).project) :
    Nonempty (Extension original (completionUnit original base seed)) :=
  extend_completion original base seed homotopies attachments lifting
    (action presentation model parameter chart faces overlap recipe input stable checks) chosen fibrant

end Written
end
end NatCubical.Glue.Sections.SignatureNativeLaterGuardedCompletion
