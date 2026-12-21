import CubicalSignatureNativePrefixUniverseSource
import CubicalSignatureNativeCodeLineGeometry

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeIdentitySource

open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureSurface (Term)
open ConstructorIdentityIntegration (NamedLine)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType checkSignature)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixUniverseModels (Model)
open SignatureNativePrefixUniverseSource (bind universeEntry)
open SignatureNativeCodeLineGeometry (Realized changeIdentity)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureKaposiKovacsLargeGuardedFields (Graph MatchingLine codeIdentityLine codeIdentityLine_graph)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} {host : Host.{u}} {first last : RawTerm}

/-- A large identity is checked by reading the actual two source code terms. -/
structure Header (host : Host.{u}) (scope : Scope.{u}) (first last : RawTerm) where
  lower : Term scope.total russellUniverse.{u}
  upper : Term scope.total russellUniverse.{u}
  lowerRead : RawTerm.code host scope first = some lower
  upperRead : RawTerm.code host scope last = some upper

namespace Header

variable (head : Header host scope first last)

def type : TypeForm scope.total := .codeIdentity head.lower head.upper

def identity : CodeIdentity scope.total := ⟨head.lower.name, head.upper.name⟩

theorem checked :
    RawType.elaborate host scope (.codeIdentity first last) = some head.type := by
  rw [RawType.elaborate, head.lowerRead, head.upperRead]
  rfl

end Header

section Field

variable (site : Site P scope) (head : Header host scope first last)

/-- At each model the large field is a small family over the actual arity cylinder,
    with the exact two decoded endpoint families fixed by the checked source. -/
def Fields :=
  ∀ X, Realized (changeIdentity head.identity (site.chart X))

variable (sectionValue : Fields site head)

def matching (X : C.Obj) : MatchingLine head.lower head.upper (site.chart X) :=
  ⟨(sectionValue X).line, (sectionValue X).line_signed false, (sectionValue X).line_signed true⟩

/-- Install the selected family in the original lexical code-identity binder.
    The binder reads the whole code line in its declared chart. -/
def bindLine : Site P (scope.bind head.type) where
  input := site.input
  generated := site.generated
  parameter := site.parameter
  chart X := ((matching site head sectionValue X).graph).lift
  over X := (congrArg (fun map => map.thenMap scope.parameters) ((matching site head sectionValue X).graph).lift_over).trans
    (site.over X)

theorem reads_old (X : C.Obj) :
    ((bindLine site head sectionValue).chart X).thenMap (baseProjection (scope := scope) head.type) = site.chart X :=
  ((matching site head sectionValue X).graph).lift_over

private def readGraph (X : C.Obj) : Graph head.type (site.chart X) where
  value := ((bindLine site head sectionValue).chart X).thenMap (Graph.generic head.type).value
  over := (congrArg ((bindLine site head sectionValue).chart X).thenMap (Graph.generic head.type).over).trans
    (reads_old site head sectionValue X)

/-- Reading the actual fresh declaration reproduces the chosen family as a
    full code line with both original signed reads. -/
theorem binding_reads (X : C.Obj) :
    codeIdentityLine head.lower head.upper (readGraph site head sectionValue X) = matching site head sectionValue X := by
  have compares : readGraph site head sectionValue X = (matching site head sectionValue X).graph :=
    Graph.ext ((matching site head sectionValue X).graph.lift_value)
  exact (congrArg (codeIdentityLine head.lower head.upper) compares).trans
    (codeIdentityLine_graph head.lower head.upper (matching site head sectionValue X))

end Field

section TwoUniverses

variable (site : Site P scope) (host : Host.{u})

abbrev two := bind (bind site)

abbrev doubleScope := (scope.bind .universeType).bind .universeType

def pairHeader : Header host (doubleScope (scope := scope)) (.variable 1) (.variable 0) where
  lower := ((universeEntry (scope := scope)).weaken .universeType).code
  upper := (universeEntry (scope := scope.bind .universeType)).code
  lowerRead := ((universeEntry (scope := scope)).weaken .universeType).read host
  upperRead := (universeEntry (scope := scope.bind .universeType)).read host

theorem pair_lower (X : Model (bind site).input) :
    ((two site).chart X).thenMap (pairHeader (scope := scope) host).lower.name = X.old.family.classify :=
  (SignatureNativePrefixUniverseSource.reads_older_code (bind site) (universeEntry (scope := scope)) X).trans
    (SignatureNativePrefixUniverseSource.reads_universe site X.old)

theorem pair_upper (X : Model (bind site).input) :
    ((two site).chart X).thenMap (pairHeader (scope := scope) host).upper.name = X.family.classify :=
  SignatureNativePrefixUniverseSource.reads_universe (bind site) X

def written : List RawType :=
  [.typeUniverse, .typeUniverse, .codeIdentity (.variable 1) (.variable 0)]

theorem written_checks :
    checkSignature host scope written =
      some ((doubleScope (scope := scope)).bind (pairHeader (scope := scope) host).type) := by
  change (RawType.elaborate host (doubleScope (scope := scope)) (.codeIdentity (.variable 1) (.variable 0))).bind
    (fun type => some ((doubleScope (scope := scope)).bind type)) = _
  rw [(pairHeader (scope := scope) host).checked]
  rfl

/-- The cylinder belongs to the actual twice-extended arity; its two
    prescribed families are exactly the preceding chosen universes. -/
structure PairLine (X : Model (bind site).input) where
  family : Fibrant.{u+1,u} (Cylinder ((two site).input.space X))
  lower : family.reindex (endpointMap ((two site).input.space X) false) = X.old.family
  upper : family.reindex (endpointMap ((two site).input.space X) true) = X.family

def pairField (selected : ∀ X, PairLine site X) : Fields (two site) (pairHeader (scope := scope) host) :=
  fun X => {
    family := (selected X).family
    atEnd side := by
      cases side with
      | false =>
        exact ((selected X).lower.trans (Russell.decodeFibrant_classify X.old.family).symm).trans
          (congrArg Russell.decodeFibrant (pair_lower site host X).symm)
      | true =>
        exact ((selected X).upper.trans (Russell.decodeFibrant_classify X.family).symm).trans
          (congrArg Russell.decodeFibrant (pair_upper site host X).symm)
  }

def interpretedTelescope (selected : ∀ X, PairLine site X) :
    Site (SignatureNativePrefixUniverseShapes.paths (bind site).input)
      ((doubleScope (scope := scope)).bind (pairHeader (scope := scope) host).type) :=
  bindLine (two site) (pairHeader host) (pairField site host selected)

theorem telescope_reads (selected : ∀ X, PairLine site X) (X : Model (bind site).input) :
    (codeIdentityLine
      (pairHeader (scope := scope) host).lower (pairHeader (scope := scope) host).upper
      (readGraph (two site) (pairHeader host) (pairField site host selected) X)).line =
      (pairField site host selected X).line :=
  congrArg MatchingLine.line (binding_reads (two site) (pairHeader host) (pairField site host selected) X)

end TwoUniverses

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeIdentitySource
