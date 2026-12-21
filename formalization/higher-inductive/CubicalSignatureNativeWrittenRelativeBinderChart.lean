import CubicalSignatureNativeWrittenBinderCharts
import CubicalSignatureNativeRawBoundaryExpressions
import CubicalSignatureNativeWrittenApplicationCharts

namespace NatCubical.Glue.Sections.SignatureNativeWrittenRelativeBinderChart

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices projection totals)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint binder ends prior)
open SignatureNativePrefixIdentityInputs (read write read_write write_read)
open SignatureNativePrefixRecursiveCellTower (Object Endofunctor Move)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativePrefixRawArityMonos (Comparison compatible variableArity vertical productArity)
open SignatureNativeRawBoundaryExpressions (endpoint)
open SignatureNativePathInputExactness (Vertical)
open SignatureNativeWrittenBinderCharts (SiteChart nativeCarrierChart)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativePrefixDisplayPresentation (native)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written lower upper : RawTerm} (code : CodeRead host site written)
  (first : Endpoint code lower) (last : Endpoint code upper) (X : P.models.Obj)

private abbrev A := (indices P.paths).space X
private abbrev seed := rawSeed (entry := (native P.paths).endpoint) X

variable (original : SiteChart site code.index (seed X))

/-- A checked endpoint is already represented by a natural raw
expression at the original open site. The comparison reads its
actual native value at the selected seed. -/
structure EndpointReads where
  value : Bool → Comparison original.arity (variableArity (A X))
  reads : ∀ side, original.comparison.cells.forward.thenMap ((value side).value (seed X)).val =
    ((ends code first last side).map X).thenMap (nativeCarrierChart (P := P.paths) (X := X)).cells.forward

private abbrev Sides := ULift.{u,0} Bool
private abbrev endsObject (A : Context.{u}) := productArity (fun _ : Sides.{u} => variableArity A)

/-- Store the entire pair of natural endpoint expressions over their
one original result index. -/
private def endpoints {A : Context.{u}} {input : Endofunctor A}
    (sides : Bool → Comparison input (variableArity A)) : Comparison input (endsObject A) where
  value X := ⟨⟨fun point => ⟨((input.obj X).project.apply point, fun side => ((sides side.down).value X).val.apply point),
    fun side => congrArg (fun m => m.apply point) ((sides side.down).value X).property⟩,
    fun point sub => Subtype.ext (Prod.ext ((input.obj X).project.natural point sub)
      (funext fun side => ((sides side.down).value X).val.natural point sub))⟩, rfl⟩
  natural f := Subtype.ext (Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun m => m.apply point) (input.map f).property).symm
    (funext fun side => congrArg (fun m => m.val.apply point) ((sides side.down).natural f))))

variable (names : EndpointReads code first last X original)

private abbrev requested := endpoints names.value
private abbrev observed := endpoints (fun side => endpoint (A := A X) side)

/-- Lift the actual dependent identity binder: the old argument and
the full vertical path compare against the very same checked pair. -/
abbrev raw := compatible (requested code first last X original names) (observed X)

abbrev result := (prior code first last).thenMap code.index

private abbrev nativeShape := SignatureNativePrefixSourceIdentity.nativeArity code first last
private abbrev carrierCells := (nativeCarrierChart (P := P.paths) (X := X)).cells

private def forwardAt {d : Nat} (point : ((nativeShape code first last).space X).At d) :
    ((raw code first last X original names).obj (seed X)).total.At d := by
  let argument := read (projection P.paths) code.index (ends code first last) point
  let below := original.comparison.cells.forward.apply argument.parameter
  let line := (carrierCells X).forward.apply argument.line
  have base : (original.arity.obj (seed X)).project.apply below = (code.index.map X).apply argument.parameter :=
    congrArg (fun m => m.apply argument.parameter) original.comparison.result
  let named : (Vertical (seed X).project).At d :=
    ⟨((original.arity.obj (seed X)).project.apply below, line),
      (congrArg (fun m => m.apply argument.line) (nativeCarrierChart (P := P.paths) (X := X)).result).trans
        (argument.projects.trans (congrArg ((A X).restrict · CubeSub.weaken) base.symm))⟩
  refine ⟨(below, named), Subtype.ext (Prod.ext rfl ?_)⟩
  funext side
  exact ((carrierCells X).forward.natural argument.line (CubeSub.close side.down)).trans
    ((congrArg (carrierCells X).forward.apply (argument.endpoint side.down)).trans
      (congrArg (fun m => m.apply argument.parameter) (names.reads side.down)).symm)

private theorem backward_endpoint {d : Nat} (point : ((raw code first last X original names).obj (seed X)).total.At d)
    (side : Bool) :
    ((totals P.paths).space X).restrict ((carrierCells X).backward.apply point.val.2.val.2) (CubeSub.close side) =
      ((ends code first last side).map X).apply (original.comparison.cells.backward.apply point.val.1) := by
  let argument := original.comparison.cells.backward.apply point.val.1
  have compare := congrFun (congrArg (fun result => result.val.2) point.property) (⟨side⟩ : Sides.{u})
  have oldRead := congrArg (fun m => m.apply argument) (names.reads side)
  have restored := original.comparison.cells.forward_backward point.val.1
  exact ((carrierCells X).backward.natural point.val.2.val.2 (CubeSub.close side)).trans
    ((congrArg (carrierCells X).backward.apply compare).trans
      ((congrArg (fun value => (carrierCells X).backward.apply (((names.value side).value (seed X)).val.apply value))
          restored.symm).trans
        ((congrArg (carrierCells X).backward.apply oldRead).trans
          ((carrierCells X).backward_forward (((ends code first last side).map X).apply argument)))))

private def backwardAt {d : Nat} (point : ((raw code first last X original names).obj (seed X)).total.At d) :
    ((nativeShape code first last).space X).At d := by
  refine write (projection P.paths) code.index (ends code first last) {
    parameter := original.comparison.cells.backward.apply point.val.1
    line := (carrierCells X).backward.apply point.val.2.val.2
    endpoint := backward_endpoint code first last X original names point
    projects := ?_ }
  have index := congrArg (fun probe => probe.val.1) point.property
  exact (congrArg (fun m => m.apply point.val.2.val.2)
      (nativeCarrierChart (P := P.paths) (X := X)).backward_result).trans
    (point.val.2.property.trans (congrArg ((A X).restrict · CubeSub.weaken)
      (index.trans (congrArg (fun m => m.apply point.val.1) original.comparison.backward_result).symm)))

/-- Exact fixed-slice chart for the original written member-identity
binder. It retains the old lexical argument and every probe of the
whole checked relative proof, with both endpoint equations. -/
def iso : Iso ((nativeShape code first last).space X) ((raw code first last X original names).obj (seed X)).total where
  forward := ⟨forwardAt code first last X original names, fun point sub =>
    Subtype.ext (Prod.ext (original.comparison.cells.forward.natural point.val.1 sub) (Subtype.ext (Prod.ext
      (((original.arity.obj (seed X)).project.natural (original.comparison.cells.forward.apply point.val.1) sub).trans
        (congrArg (original.arity.obj (seed X)).project.apply (original.comparison.cells.forward.natural point.val.1 sub)))
      ((carrierCells X).forward.natural point.val.2 sub.lift))))⟩
  backward := ⟨backwardAt code first last X original names, fun point sub =>
    Subtype.ext (Prod.ext (original.comparison.cells.backward.natural point.val.1 sub)
      ((carrierCells X).backward.natural point.val.2.val.2 sub.lift))⟩
  backward_forward point := Subtype.ext (Prod.ext (original.comparison.cells.backward_forward point.val.1)
    ((carrierCells X).backward_forward point.val.2))
  forward_backward point := Subtype.ext (Prod.ext (original.comparison.cells.forward_backward point.val.1)
    (Subtype.ext (Prod.ext
      ((congrArg (original.arity.obj (seed X)).project.apply (original.comparison.cells.forward_backward point.val.1)).trans
        (congrArg (fun value => value.val.1) point.property).symm)
      ((carrierCells X).forward_backward point.val.2.val.2))))

private def rawParameter : Parameter (raw code first last X original names) scope.base where
  map Y := ⟨fun point => (original.parameter.map Y).apply point.val.1,
    fun point sub => (original.parameter.map Y).natural point.val.1 sub⟩
  natural f := Map.equal_of_apply_eq fun point => congrArg (fun m => m.apply point.val.1) (original.parameter.natural f)

def relativeChart : SiteChart (binder code first last) (result code first last) (seed X) where
  arity := raw code first last X original names
  generated := .compare (requested code first last X original names) (observed X)
    original.generated .path (.product _ (fun _ => .carrier))
  parameter := rawParameter code first last X original names
  comparison := ⟨iso code first last X original names,
    Map.equal_of_apply_eq fun point => congrArg (fun m => m.apply point.val.1) original.comparison.result⟩
  profile := Map.equal_of_apply_eq fun point => congrArg (fun m => m.apply point.val.1) original.profile

/-- The old raw value really is the original lexical argument under the
written relative binder, without changing its evaluated coordinates. -/
def priorMove : Move ((relativeChart code first last X original names).arity.obj (seed X))
    (original.arity.obj (seed X)) :=
  SignatureNativeSliceShapeCharts.rawCompatibleLeft (seed := seed X)
    (requested code first last X original names) (observed X)

theorem reads_prior :
    (relativeChart code first last X original names).comparison.cells.forward.thenMap
        (priorMove code first last X original names).val =
      ((prior code first last).map X).thenMap original.comparison.cells.forward := rfl

theorem reads_line {d : Nat} (point : ((nativeShape code first last).space X).At d) :
    ((iso code first last X original names).forward.apply point).val.2.val.2 = (carrierCells X).forward.apply point.val.2 :=
  rfl

/-- The original argument and its whole member-identity proof are
strict natural projections of the raw dependent pair. -/
def oldArgument : Comparison (raw code first last X original names) original.arity :=
  SignatureNativeRawBoundaryExpressions.compatibleLeft (requested code first last X original names) (observed X)

def wholeArgument : Comparison (raw code first last X original names) vertical :=
  SignatureNativeRawBoundaryExpressions.compatibleRight (requested code first last X original names) (observed X)

/-- Both actual checked endpoints compute on every raw carrier by
specializing the whole proof in its corresponding signed face. -/
theorem argument_endpoint (side : Bool) :
    SignatureNativeRawBoundaryExpressions.thenMap (wholeArgument code first last X original names) (endpoint side) =
      SignatureNativeRawBoundaryExpressions.thenMap (oldArgument code first last X original names) (names.value side) := by
  apply SignatureNativeRawSubstitutionExpressions.comparison_ext
  intro model
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  exact congrFun (congrArg (fun endpoints => endpoints.val.2) point.property) (⟨side⟩ : Sides.{u})

section MemberEndpoints

open SignatureSurface (MemberAt)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativeWrittenApplicationCharts (nativeRead)
open SignatureNativeRawValueReads (Realization)

variable (lowerMember : Member host site lower) (upperMember : Member host site upper)
  {lowerChosen upperChosen : MemberAt code.code.name}
  (lowerSelected : host.atMember code.code lowerMember.lexical = some lowerChosen)
  (upperSelected : host.atMember code.code upperMember.lexical = some upperChosen)
  (lowerIndex : ∀ Y, lowerMember.index.map Y = code.index.map Y)
  (upperIndex : ∀ Y, upperMember.index.map Y = code.index.map Y)
  (lowerRaw : Realization X (nativeRead lowerMember) original.comparison.cells.forward)
  (upperRaw : Realization X (nativeRead upperMember) original.comparison.cells.forward)

/-- The actual earlier checked members and their existing raw
realizations give the endpoint reads of the relative binder. Passing
through the active carrier display adds no new observation premise. -/
def EndpointReads.ofMembers :
    EndpointReads code (lowerMember.endpoint code lowerSelected lowerIndex)
      (upperMember.endpoint code upperSelected upperIndex) X original where
  value
    | false => lowerRaw.expression
    | true => upperRaw.expression
  reads
    | false => lowerRaw.agrees
    | true => upperRaw.agrees

end MemberEndpoints

end
end NatCubical.Glue.Sections.SignatureNativeWrittenRelativeBinderChart
