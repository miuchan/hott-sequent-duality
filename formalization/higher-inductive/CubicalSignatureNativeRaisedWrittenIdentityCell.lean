import CubicalSignatureNativeWrittenRelativeBinderChart
import CubicalSignatureNativeRaisedGeneratedGuardedDensity
import CubicalSignatureNativePrefixSourceIdentityCells

namespace NatCubical.Glue.Sections.SignatureNativeRaisedWrittenIdentityCell

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeCompiledTelescope (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices projection)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint sourceType)
open SignatureNativePrefixSourceIdentityCells (declaration source_checks)
open SignatureNativePrefixIdentityCells (Part name argument clock site)
open SignatureNativeWrittenBinderCharts (SiteChart)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixRecursiveCellTower (Object Endofunctor Move)
open SignatureNativePrefixRawArityMonos (Comparison parameterArity parameter variableArity)
open SignatureNativePrefixRecursiveFixedGuards (guard)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativeGeneratedCompiledTower (ArityChart guardIso firstChart)
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawSeed rawBoundary)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (readSign readSign_restrict)
open SignatureNativeRaisedGeneratedGuardedDensity (guardedRule)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

section Raw

variable {A : Context.{u}} {F : Endofunctor A}
  (ends : Bool → Comparison F (variableArity A))

private abbrev rawArity (F : Endofunctor A) := parameterArity F Clock.{u}
private abbrev rawClock (F : Endofunctor A) := parameter F Clock.{u}
private abbrev rawGuard (F : Endofunctor A) := guard (rawArity F) (rawClock F) clockGuard

private abbrev signAt {X : Object A} {d : Nat} (point : ((rawGuard F).obj X).total.At d) :=
  readSign point.val.2.down

/-- The two signed boundary expressions of a written identity result
are evaluated at the unchanged, complete original argument. -/
def boundary : Comparison (rawGuard F) (variableArity A) where
  value X := ⟨⟨fun point => ((ends (signAt point)).value X).val.apply point.val.1,
    fun point sub => by
      have same := readSign_restrict.{u} point.val.2.down point.property sub
      exact (((ends (signAt point)).value X).val.natural point.val.1 sub).trans
        (congrArg (fun sign => ((ends sign).value X).val.apply ((F.obj X).total.restrict point.val.1 sub)) same.symm)⟩,
    Map.equal_of_apply_eq fun point => congrArg (fun m => m.apply point.val.1) ((ends (signAt point)).value X).property⟩
  natural f := Subtype.ext (Map.equal_of_apply_eq fun point =>
    congrArg (fun move => move.val.apply point.val.1) ((ends (signAt point)).natural f))

end Raw

section Native

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {location : SignatureNativePrefixLexicalSites.Site P.paths scope} {domain lower upper : RawTerm}
  (type : CodeRead host location domain) (first : Endpoint type lower) (last : Endpoint type upper)

private abbrev compiled := declaration type first last
private abbrev result := native P.paths

/-- The original identity cell compiler, carried in the active
carrier's chosen small display. The source clock and native boundary
are the original compiler's maps. -/
def activeRule : SignatureNativePrefixGuardedEndpoints.Rule (result (P := P)).endpoint
    (result (P := P)).motions where
  profile := (compiled type first last).externalProfile
  input := (compiled type first last).input
  parameter := (compiled type first last).parameter
  face := (compiled type first last).face
  result := (compiled type first last).index
  boundary := (compiled type first last).boundary.thenMap (result (P := P)).pack
  describes := Morphism.ext (funext fun X =>
    (congrArg ((compiled type first last).boundary.map X).thenMap ((result (P := P)).backward_over X)).trans
      ((compiled type first last).over X))

variable (X : P.models.Obj)

private abbrev seed := rawSeed (entry := (result (P := P)).endpoint) X

variable (input : SiteChart location type.index (seed X))

/-- The two independently checked earlier endpoints have natural raw
expressions over the actual supplied argument chart. -/
structure EndpointReads where
  value : Bool → Comparison input.arity (variableArity ((indices P.paths).space X))
  reads : ∀ side, input.comparison.cells.forward.thenMap ((value side).value (seed X)).val =
    ((SignatureNativePrefixSourceIdentity.ends type first last side).map X).thenMap
      ((result (P := P)).read X).backward

variable (sides : EndpointReads type first last X input)

theorem checked : RawType.elaborate host scope (.decode (.memberIdentity domain lower upper)) =
    some (.decoded (sourceType type first last)) :=
  source_checks type first last

private def splitInput :
    Iso ((compiled type first last).input.space X) ((rawArity input.arity).obj (seed X)).total where
  forward := ⟨fun point => (input.comparison.cells.forward.apply (point .argument), point .clock),
    fun point sub => Prod.ext (input.comparison.cells.forward.natural (point .argument) sub) rfl⟩
  backward := ⟨fun point => fun
      | .argument => input.comparison.cells.backward.apply point.1
      | .clock => point.2,
    fun point sub => funext fun pos => by
      cases pos
      · exact input.comparison.cells.backward.natural point.1 sub
      · rfl⟩
  backward_forward point := funext fun pos => by
    cases pos
    · exact input.comparison.cells.backward_forward (point .argument)
    · rfl
  forward_backward point := Prod.ext (input.comparison.cells.forward_backward point.1) rfl

def arityChart : ArityChart (activeRule type first last) X (rawClock input.arity) where
  cells := splitInput type first last X input
  result := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply (point .argument)) input.comparison.result
  profile := rfl

/-- The written result is an actual generated guarded cell on the
same recursive carrier, with no identity proof among its arguments. -/
def raisedRule : SignatureNativeRaisedStructuralRule.Rule ((indices P.paths).space X) :=
  guardedRule (.parameter input.generated Clock) (rawClock input.arity) clockGuard (boundary sides.value)

theorem reads_boundary :
    (rawBoundary (activeRule type first last) X).val =
      (guardIso (activeRule type first last) X (rawClock input.arity) (arityChart type first last X input)).forward.thenMap
        (((boundary sides.value).value (seed X)).val) :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply (point.val .argument)) (sides.reads (readSign (point.val .clock).down))).symm

/-- The exact original compiler's attachment enters the generated
recursive rule over its own clock and actual selected result. -/
def compiledChart : FirstStageChart (activeRule type first last) X (raisedRule type first last X input sides).original :=
  firstChart (activeRule type first last) X (rawClock input.arity) (arityChart type first last X input)
    (.parameter input.generated Clock) (boundary sides.value).value
    (fun f => (congrArg Subtype.val ((boundary sides.value).natural f)).symm)
    (reads_boundary type first last X input sides)

end Native

end
end NatCubical.Glue.Sections.SignatureNativeRaisedWrittenIdentityCell
