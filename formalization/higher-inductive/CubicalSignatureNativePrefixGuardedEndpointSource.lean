import CubicalSignatureNativePrefixGuardedEndpointExpressions
import CubicalSignatureNativePrefixDecodedMemberSites
import CubicalSignatureNativePrefixCodeMeaningSubstitution
import CubicalSignatureKaposiKovacsLargeGuardedFields

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedEndpointSource

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm TypeAt Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixGuardedEndpoints
  (Rule TerminalFibres adjoin weaken weakenMap weakenGenerated weakenEndpoint weakenMotions weakenEndpointSupport
    constructorValue constructor_boundary)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixBoundarySystems (empty)
open SignatureNativePrefixDecodedMemberSites (lexicalDisplay lexicalDisplay_name)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixCodeMeaningSubstitution (earlierEndpoint shiftVariable shiftVariable_endpoint)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureDeclaredVariableReplay (hereMap)
open SignatureLexicalChartReindex (observeMember observe_lift)
open SignatureNativePointedRoofs (unitFamily)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site old.paths scope} {written : RawTerm} (code : Meaning host site written)
  (motion : Motions code.endpoint)

/-- A boundary for a decoded declaration is at its original typed arity.
    Each source argument determines the decoded output family. -/
structure Boundary where
  profile : Context.{u}
  parameter : Morphism site.input (external old.paths profile)
  face : Guard profile
  value : Morphism (guardShape site.input parameter face) (total code.endpoint motion)
  over : value.thenMap (projection code.endpoint motion) = guardInclusion site.input parameter face

namespace Boundary

variable {code motion} (boundary : Boundary code motion)

def rule : Rule code.endpoint motion where
  profile := boundary.profile
  input := site.input
  parameter := boundary.parameter
  face := boundary.face
  result := Morphism.id site.input
  boundary := boundary.value
  describes := boundary.over.trans (Morphism.ext (funext fun _ => rfl))

end Boundary

/-- The remaining conditions are attached to this checked declaration's
    decoded family and boundary. No modelwise term in its new slot is assumed. -/
structure Declaration (boundary : Boundary code motion) where
  naming : Naming code.endpoint motion
  fibres : TerminalFibres boundary.rule old.terminal.obj
  support : EndpointSupport old code.endpoint

variable {K : Context.{u}} in
/-- A point has the original empty face in its chosen external clock. -/
def Boundary.emptyAt (parameter : Morphism site.input (external old.paths K)) : Boundary code motion where
  profile := K
  parameter := parameter
  face := empty K
  value := {
    map _ := ⟨fun point => (Extent.empty_elim point.property).elim, fun point _ => (Extent.empty_elim point.property).elim⟩
    natural _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim
    preserves _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim }
  over := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim)

abbrev Boundary.unconstrained := Boundary.emptyAt code motion site.parameter

private def unitChoose {A : Context.{u}} {F : Fibrant.{u+1,u} A} (isUnit : F = unitFamily A) :
    Map A F.family.total :=
  (⟨fun point => ⟨point, PUnit.unit⟩, fun _ _ => rfl⟩ : Map A (unitFamily A).family.total).thenMap
    (SignatureNativePrefixCodeLineEndpointPaths.readSame isUnit)

private theorem unitChoose_over {A : Context.{u}} {F : Fibrant.{u+1,u} A} (isUnit : F = unitFamily A) :
    (unitChoose isUnit).thenMap F.family.projection = Map.identityMap A := by
  cases isUnit
  rfl

private theorem unitChoose_reads {A : Context.{u}} {F : Fibrant.{u+1,u} A} (isUnit : F = unitFamily A) :
    F.family.projection.thenMap (unitChoose isUnit) = Map.identityMap F.family.total := by
  cases isUnit
  apply Map.equal_of_apply_eq
  rintro _ ⟨point, ⟨⟩⟩
  rfl

variable {code motion} in
def unitTerminal (boundary : Boundary code motion)
    (isUnit : code.endpoint.family old.terminal.obj = unitFamily (site.input.space old.terminal.obj)) :
    TerminalFibres boundary.rule old.terminal.obj :=
  TerminalFibres.ofInverse boundary.rule old.terminal.obj (unitChoose isUnit)
    (unitChoose_over isUnit) (unitChoose_reads isUnit)

variable {code motion} {boundary : Boundary code motion} (decl : Declaration code motion boundary)

abbrev next : Prefix B := adjoin boundary.rule decl.naming decl.fibres (old.generated_supported site.generated) decl.support

variable (code) in
abbrev formed : TypeForm scope.total := .decoded code.code

variable (code) in
abbrev finish := scope.bind (formed code)

variable (code) in
theorem checks : RawType.elaborate host scope (.decode written) = some (formed code) := by
  change (RawTerm.code host scope written).map TypeForm.decoded = _
  rw [code.checked]
  rfl

private def selectedGraph (X : (next decl).models.Obj) : Graph (formed code) (site.chart X.old) where
  value := X.value.thenMap (lexicalDisplay code X.old).value
  over := Map.equal_of_apply_eq fun point =>
    ((lexicalDisplay code X.old).over (X.value.apply point)).trans
      (congrArg (site.chart X.old).apply (congrArg (fun map => map.apply point) X.over))

/-- Install the actual newly chosen field in the scope produced by
    the original raw type checker, using its literal declaration lift. -/
def bind : Site (next decl).paths (finish code) where
  input := weaken boundary.rule decl.naming site.input
  generated := weakenGenerated boundary.rule decl.naming site.generated
  parameter := weakenMap boundary.rule decl.naming site.parameter
  chart X := (selectedGraph decl X).lift
  over X := (congrArg (fun map => map.thenMap scope.parameters) (selectedGraph decl X).lift_over).trans (site.over X.old)

theorem bind_old (X : (next decl).models.Obj) :
    ((bind decl).chart X).thenMap (baseProjection (scope := scope) (formed code)) = site.chart X.old :=
  (selectedGraph decl X).lift_over

variable (code) in
abbrev freshCode : Map (finish code).total russellUniverse.{u} :=
  (baseProjection (scope := scope) (formed code)).thenMap code.code.name

variable (code) in
def fresh : MemberAt (freshCode code) :=
  SignatureLexical.member (baseProjection (scope := scope) (formed code)) code.code.name
    (hereMap (formed code)).value (hereMap (formed code)).over

variable (code) in
abbrev freshBound : Value (finish code).total := Value.boundVariable (TypeAt.here (formed code))

variable (code) in
theorem fresh_bound : RawTerm.elaborate host (finish code) (.variable 0) = some (freshBound code) :=
  rfl

variable (code) in
theorem fresh_erase : (freshBound code).eraseCore = some (.member (freshCode code) (fresh code)) :=
  rfl

variable (code) in
/-- The raw fresh lookup returns the original bound value and its
    exact decoded member, including the whole Russell payload. -/
theorem fresh_checks :
    (RawTerm.elaborate host (finish code) (.variable 0)).bind Value.eraseCore =
      some (.member (freshCode code) (fresh code)) :=
  rfl

theorem fresh_reads (X : (next decl).models.Obj) :
    ((bind decl).chart X).thenMap (observeMember (fresh code)) =
      X.value.thenMap (Russell.classifyTotal (code.endpoint.family X.old)).value := by
  have observed : observeMember (fresh code) =
      (hereMap (formed code)).value.thenMap (Russell.decoded.reindexFamilyMap code.code.name).value :=
    observe_lift _ _ _ (hereMap (formed code)).over
  exact (congrArg ((bind decl).chart X).thenMap observed).trans
    ((congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap code.code.name).value)
      (selectedGraph decl X).lift_value).trans (congrArg X.value.thenMap (lexicalDisplay_name code X.old)))

/-- The raw field interpretation is an evaluated map with its whole path
    and exact boundary. This is the value observed by the extended site. -/
abbrev freshValue := constructorValue boundary.rule decl.naming

theorem fresh_boundary :
    (weakenMap boundary.rule decl.naming boundary.rule.includeGuard).thenMap (freshValue decl) =
      weakenMap boundary.rule decl.naming boundary.value :=
  constructor_boundary boundary.rule decl.naming

/-- Retain any earlier lexical site over the same prefix, with its original
    generated arity and parameter chart. -/
def weakenSite {prior : Scope.{u}} (location : Site old.paths prior) : Site (next decl).paths prior where
  input := weaken boundary.rule decl.naming location.input
  generated := weakenGenerated boundary.rule decl.naming location.generated
  parameter := weakenMap boundary.rule decl.naming location.parameter
  chart X := location.chart X.old
  over X := location.over X.old

/-- Forgetting the fresh slot is a simultaneous evaluated and lexical substitution. -/
def forgetSlot : Substitution (bind decl) (weakenSite decl site) :=
  ⟨Morphism.id (bind decl).input, baseProjection (scope := scope) (formed code), bind_old decl⟩

variable {prior : Scope.{u}} {location : Site old.paths prior} {expression : RawTerm}
  (earlier : Meaning host location expression)

/-- Previously interpreted codes remain available after a guarded field.
    Their family maps are read along the actual forgetful prefix map. -/
def weakenMeaning : Meaning host (weakenSite decl location) expression :=
  ⟨earlier.code, earlier.checked, Action.ofEndpoint (weakenSite decl location)
    (weakenEndpoint boundary.rule decl.naming earlier.endpoint)
    (fun _ => Russell.classify_decodeFibrant _)⟩

theorem weakenMeaning_endpoint :
    (weakenMeaning decl earlier).endpoint = weakenEndpoint boundary.rule decl.naming earlier.endpoint :=
  Action.ofEndpoint_exact (weakenSite decl location) (weakenEndpoint boundary.rule decl.naming earlier.endpoint)
    (fun _ => Russell.classify_decodeFibrant _)

def weakenMeaning_motions (moves : Motions earlier.endpoint) :
    Motions (weakenMeaning decl earlier).endpoint :=
  (weakenMeaning_endpoint decl earlier).symm ▸ weakenMotions boundary.rule decl.naming moves

def weakenMeaning_support (support : EndpointSupport old earlier.endpoint) :
    EndpointSupport (next decl) (weakenMeaning decl earlier).endpoint :=
  (weakenMeaning_endpoint decl earlier).symm ▸
    weakenEndpointSupport boundary.rule decl.naming decl.fibres (old.generated_supported site.generated)
      decl.support support

/-- The previous variable is now read at its actual shifted raw
    index, via the substitution forgetting the fresh constructor slot. -/
def retainVariable {slot : Nat} (earlier : Meaning host site (.variable slot)) :
    Meaning host (bind decl) (.variable (slot+1)) :=
  shiftVariable (forgetSlot decl) slot (weakenMeaning decl earlier)
    (ScopeWeakening.bind scope (formed code)) rfl

theorem retainVariable_endpoint {slot : Nat} (earlier : Meaning host site (.variable slot)) :
    (retainVariable decl earlier).endpoint = earlierEndpoint (weakenMeaning decl earlier) (forgetSlot decl) :=
  shiftVariable_endpoint (forgetSlot decl) _ (weakenMeaning decl earlier) (ScopeWeakening.bind scope (formed code)) rfl

def retainVariable_motions {slot : Nat} (earlier : Meaning host site (.variable slot))
    (moves : Motions earlier.endpoint) : Motions (retainVariable decl earlier).endpoint :=
  (retainVariable_endpoint decl earlier).symm ▸
    reindexMotions (weakenMeaning decl earlier).endpoint (forgetSlot decl).arity (weakenMeaning_motions decl earlier moves)

end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedEndpointSource
