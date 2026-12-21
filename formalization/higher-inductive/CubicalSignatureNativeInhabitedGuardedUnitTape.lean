import CubicalSignatureNativeGuardedResultSynthesis
import CubicalSignatureNativeGuardedRealizedAdmission
import CubicalSignatureNativePrefixExternalPiTerminal

namespace NatCubical.Glue.Sections.SignatureNativeInhabitedGuardedUnitTape

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixExternalEndpointArguments (fixed)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixExternalPiTerminal (unit)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeRawTapeCompiler (Head Represented Resolver Tape Result compile)
open SignatureNativeRoofResolutionGeometry (Geometry)
open SignatureNativeGuardedResultSynthesis (Result Thin ofThin checked)
open SignatureNativeGuardedRealizedAdmission (represented)
open SignatureNativeRealizedInitiality (Admitted universeHead)
open SignatureSimplicialRealization (Realization)
open SignatureCubicalElementRealization (canonical)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (constant constant_endpoint)
open BrownDenominators (UniformFillers)

universe u v w

noncomputable section

variable {B : Context.{u}} (P : Prefix B)

abbrev point : Context.{u} := onePoint.{u+1}
private abbrev unitDisplay := unitFamily point.{u}
private abbrev code : Term point russellUniverse.{u} := Term.named unitDisplay.classify

/-- A typed external context with one fixed universe code in the
    lexical table. The written variable is the original code read. -/
def scope : Scope.{u} := ⟨point, point, Map.identityMap _, [.core (.code code)]⟩

def opening : Site P.paths scope where
  input := external P.paths point
  generated := .fixed _
  parameter := Morphism.id _
  chart _ := Map.identityMap _
  over _ := rfl

private abbrev unitEndpoint := fixed (P := P.paths) unitDisplay

variable (host : Host.{u})

private def meaning : Meaning host (opening P) (.variable 0) :=
  ⟨code, rfl, Action.ofEndpoint (opening P) (unitEndpoint P) (fun _ => rfl)⟩

private theorem exactEndpoint : (meaning P host).endpoint = unitEndpoint P :=
  Action.ofEndpoint_exact (opening P) (unitEndpoint P) (fun _ => rfl)

private theorem unitCube {d : Nat} (first next : unitDisplay.family.total.At d) : first = next := by
  obtain ⟨⟨⟩, ⟨⟩⟩ := first
  obtain ⟨⟨⟩, ⟨⟩⟩ := next
  rfl

def rawMotions : Motions (unitEndpoint P) where
  value _ := constant unitDisplay.family.total
  projects _ := Map.equal_of_apply_eq fun point => (unitDisplay.family.projection.natural point CubeSub.weaken).symm
  lower _ := constant_endpoint _ false
  upper _ := constant_endpoint _ true
  graph _ := rfl

private abbrev centre := (unit unitDisplay rfl).sectionMap

def rawNames : Naming (unitEndpoint P) (rawMotions P) where
  value {_ _} _ {_} request := request.base.thenMap centre
  atBase {_ _} _ {_} _ := rfl
  atCap {_ _} _ {_} _ := Map.equal_of_apply_eq fun _ => unitCube _ _
  atFull {_ _} _ {_} _ := Map.equal_of_apply_eq fun _ => unitCube _ _
  ext {_ _} _ {_ _ _} _ _ _ := unitCube _ _

def rawCertificate :
    Certificate (P := P) (unitEndpoint P) (rawMotions P) where
  naming := rawNames P
  support _ _ _ := {
    square := rfl
    unpack := (Map.identityMap _).pullbackProjection (Map.identityMap _)
    unpack_left := rfl
    unpack_right := Map.equal_of_apply_eq fun point => point.property.symm
    unpack_pair _ := rfl }
  terminal := rfl

private abbrev motion : Motions (meaning P host).endpoint :=
  (exactEndpoint P host).symm ▸ rawMotions P

private def certified : Certificate (P := P) (meaning P host).endpoint (motion P host) :=
  (rawCertificate P).changeEndpoint (exactEndpoint P host).symm

private theorem unitAt (X : P.models.Obj) : (meaning P host).endpoint.family X = unitDisplay :=
  congrArg (fun entry => entry.family X) (exactEndpoint P host)

private abbrev atIndex (X : P.models.Obj) := unit ((meaning P host).endpoint.family X) (unitAt P host X)

private def full : CofibrantParameterFace Cofibrations.original point where
  extent _ := Extent.formula .top
  pull _ sub := Extent.formula_pull .top sub
  allows _ := ⟨.top, rfl⟩
  test _ _ := isTrue (by rfl)

private theorem absoluteThin : Thin (P := P) (meaning P host).endpoint := by
  intro X d first next named
  exact (atIndex P host X).thin _ rfl named.symm

private theorem unitEverywhere : SignatureNativeCodeProjectionUniform.Modelwise (P := P) (meaning P host).endpoint := by
  intro X
  let singleton := atIndex P host X
  let F := (meaning P host).endpoint.family X
  refine ⟨UniformFillers.retract (larger := Map.identityMap point) ?_ (UniformFillers.identity _ _)⟩
  exact
    { intoDomain := F.family.projection
      backDomain := singleton.sectionMap
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare point := (singleton.chosen point).property
      domainCancel point := singleton.thin point.1 (singleton.chosen point.1).property rfl
      baseCancel _ := rfl }

private theorem actualResult : SignatureNativeGuardedResultSynthesis.Result (P := P) (meaning P host).endpoint :=
  ofThin (unitEverywhere P host) (absoluteThin P host)

private theorem equalUnit {F : Fibrant.{u+1,u} point} (known : F = unitDisplay)
    {d : Nat} (first next : F.family.total.At d) : first = next := by
  cases known
  exact unitCube first next

private def boundary : Boundary (meaning P host) (motion P host) where
  profile := point
  parameter := (opening P).parameter
  face := full
  value :=
    { map X := ((guardInclusion (opening P).input (opening P).parameter full).map X).thenMap (atIndex P host X).sectionMap
      natural {_ Y} _ := Map.equal_of_apply_eq fun _ => equalUnit (unitAt P host Y) _ _
      preserves {_ Y} _ := Map.equal_of_apply_eq fun _ => equalUnit (unitAt P host Y) _ _ }
  over := Morphism.ext (funext fun X => Map.equal_of_apply_eq fun value => ((atIndex P host X).chosen value.val).property)

/-- The exact chosen contextual unit code, with an inhabited and
    completely covered actual original parameter. -/
def representedHead : Represented host (opening P) (.variable 0) :=
  ⟨.known (meaning P host), motion P host, boundary P host, (certified P host).declaration (boundary P host)⟩

def activeParameter (X : P.models.Obj) : ((representedHead P host).boundary.rule.guard.space X).At 0 :=
  ⟨PUnit.unit, by rfl⟩

private abbrev first := Head.represented (representedHead P host)
private abbrev next : Head host (first P host).bound .typeUniverse := .universe

/-- The contextual seed stores the one checked lexical code; compiler
    advancement and all installation use the ordinary raw tape. -/
inductive State (P : Prefix B) (host : Host.{u}) :
    ∀ {Q : Prefix B} {here : Scope.{u}}, Site Q.paths here → Type (u+3) where
  | ready : State P host (opening P)
  | advance (Q : Prefix B) {here : Scope.{u}} (site : Site Q.paths here) : State P host site

def resolver : Resolver B host where
  State := State P host
  queries _ := {
    positive := fun {_} _ {_ _} _ => none
    decoded := fun {_} _ {_ _} _ => none
    identity := fun {_} _ {_ _} _ => none }
  represented state code :=
    match state, code with
    | .ready, .variable 0 => some (representedHead P host)
    | _, _ => none
  codeLine _ _ _ := none
  advance _ head := .advance head.next head.bound

def written : RawSignature := [.decode (.variable 0), .typeUniverse]

private abbrev tape := Tape.cons (first P host) (Tape.cons (next P host) (Tape.nil (next P host).bound))

variable (geometry : Geometry P) (start : P.models.Obj)
  {T : SortCategory.{v,w}} (eval : Realization.{u+1,v,w} T)

def synthesized :=
  checked (representedHead P host) (actualResult P host) (absoluteThin P host) geometry start

include geometry in
/-- The raw contextual tape compiles and checks at its actual terminal
    scope. Its represented head's realized admission is synthesized,
    and a subsequent universe retains the installed guarded field. -/
theorem compile_from_unit (prior : SignatureNativeRealizedInitiality.Model eval P) :
    ∃ result : Result (resolver P host) (opening P) written,
      compile (resolver P host) (opening P) .ready written = some result ∧
      checkSignature host scope written = some result.finalScope ∧
      ∃ final : SignatureNativeRealizedInitiality.Model eval result.finalPrefix,
        result.tape.replay.restriction.functor.obj final.object = prior.object := by
  let a := represented (canonical eval) (representedHead P host) (synthesized P host geometry prior.object)
  let b := universeHead (host := host) eval (first P host).bound a.field
  let admitted : Admitted eval host (tape P host) prior.object := .cons a (.cons b (.nil (next P host).bound b.field))
  obtain ⟨result, compiled, _, checks, final⟩ := admitted.compile_admitted eval prior.outgoing
    (resolver P host) .ready ⟨rfl, rfl, True.intro⟩
  exact ⟨result, compiled, checks, final⟩

end
end NatCubical.Glue.Sections.SignatureNativeInhabitedGuardedUnitTape
