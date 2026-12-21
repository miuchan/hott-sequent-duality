import CubicalSignatureNativeGlobalCrossReplay

namespace NatCubical.Glue.Sections.SignatureNativeGeneratedBoundaryPresentation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause)
open SignatureNativeLexicalCechDescent (Checked CornerCover)
open SignatureNativePrefixResolutionDescent (Guard Cover enter)
open SignatureNativePrefixSignedCornerCharts (restrictScope lexicalMap restrictSite meet)
open SignatureNativePrefixCheckedBoundaryCech (FaceCheck patches cornerFace RefinedRead refinedCornerCover)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativeGlobalCrossReplay (Rechecks FaceAgreement same_source)
open SignatureLexicalChartReindex (observeMember member_name_of_observe)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {declared written : RawTerm} {target : Target entry host site declared}
  (original : Checked host scope written target.code.name) (rechecker : Rechecks original)

private theorem observesOn (face : Guard scope.base) {d : Nat} (point : (restrictScope scope face).total.At d) :
    (observeMember (rechecker.read face).member).apply point = (observeMember original.member).apply point.val :=
  congrArg (fun map => map.apply point) (rechecker.chart face).observed

/-- Generate the face check from the one rechecked common source and
    its agreement with the actual selected clause only on this face. -/
def faceCheck (clause : Clause target motion) (agrees : FaceAgreement original clause) : FaceCheck clause where
  written := written
  read := rechecker.read clause.face
  original := ⟨rfl, Map.equal_of_apply_eq fun point =>
    (observesOn original rechecker clause.face point).trans (agrees point.val point.property)⟩

variable {I : Type v} (clauses : I → Clause target motion) (full : Guard scope.base)
  (cover : Cover full (fun i => (clauses i).face))
  (agrees : ∀ i, FaceAgreement original (clauses i))

abbrev faceChecks := fun i => faceCheck original rechecker (clauses i) (agrees i)

private abbrev single (i j : I) (_ : PUnit.{u+1}) := cornerFace clauses i j

private theorem literalCover (i j : I) : Cover (cornerFace clauses i j) (single clauses i j) :=
  ⟨fun _ => ⟨fun active => ⟨PUnit.unit, active⟩, fun ⟨_, active⟩ => active⟩⟩

private def cornerRead (i j : I) (k : PUnit.{u+1}) :
    RefinedRead clauses (faceChecks original rechecker clauses agrees) i j (single clauses i j)
      (literalCover clauses i j) k where
  written := written
  code := (lexicalMap scope (cornerFace clauses i j)).thenMap target.code.name
  read := rechecker.read (cornerFace clauses i j)
  left := ⟨rfl, Map.equal_of_apply_eq fun point =>
    (observesOn original rechecker (cornerFace clauses i j) point).trans
      (observesOn original rechecker (clauses i).face
        ((SignatureNativePrefixCheckedBoundaryCech.refinementLeft clauses i j (single clauses i j)
          (literalCover clauses i j) k).apply point)).symm⟩
  right := ⟨rfl, Map.equal_of_apply_eq fun point =>
    (observesOn original rechecker (cornerFace clauses i j) point).trans
      (observesOn original rechecker (clauses j).face
        ((SignatureNativePrefixCheckedBoundaryCech.refinementRight clauses i j (single clauses i j)
          (literalCover clauses i j) k).apply point)).symm⟩

def corners (i j : I) :
    CornerCover (patches clauses full cover (faceChecks original rechecker clauses agrees) i)
      (patches clauses full cover (faceChecks original rechecker clauses agrees) j) :=
  refinedCornerCover clauses full cover (faceChecks original rechecker clauses agrees) i j
    (single clauses i j) (literalCover clauses i j) (cornerRead original rechecker clauses agrees i j)

/-- Compile the actual original cover from the checked global term,
    its canonical face rechecks and the observed clause agreements.
    Internal corners are generated at the literal intersections. -/
def generate : Presentation (motion := motion) target full I where
  clauses := clauses
  cover := cover
  recheck := faceChecks original rechecker clauses agrees
  corners := corners original rechecker clauses full cover agrees

theorem lexical_observation :
    observeMember (generate original rechecker clauses full cover agrees).lexical =
      (lexicalMap scope full).thenMap (observeMember original.member) := by
  apply Map.equal_of_apply_eq
  intro d point
  obtain ⟨i, active⟩ := (cover.visible (scope.parameters.apply point.val)).mp point.property
  exact (SignatureNativePrefixCheckedBoundaryCech.lexical_reads clauses full cover
    (faceChecks original rechecker clauses agrees) (corners original rechecker clauses full cover agrees) i
      point.val active).trans (agrees i point.val active).symm

theorem lexical_name :
    (generate original rechecker clauses full cover agrees).lexical.term.name =
      (rechecker.read full).member.term.name :=
  member_name_of_observe _ _
    ((lexical_observation original rechecker clauses full cover agrees).trans (rechecker.chart full).observed.symm)

theorem native_observation (X : P.models.Obj) :
    (((generate original rechecker clauses full cover agrees).rule.boundary.map X).thenMap
      (Russell.classifyTotal (entry.family X)).value) =
      ((restrictSite site full).chart X).thenMap ((lexicalMap scope full).thenMap (observeMember original.member)) :=
  (SignatureNativePrefixCheckedBoundaryCech.native_observation clauses full cover (faceChecks original rechecker clauses agrees)
    (corners original rechecker clauses full cover agrees) X).trans
      (congrArg ((restrictSite site full).chart X).thenMap
        (lexical_observation original rechecker clauses full cover agrees))

theorem reads (i : I) :
    (enter site.parameter cover i).thenMap (generate original rechecker clauses full cover agrees).rule.boundary =
      (clauses i).read.native :=
  SignatureNativePrefixCheckedBoundaryCech.reads clauses full cover (faceChecks original rechecker clauses agrees)
    (corners original rechecker clauses full cover agrees) i

/-- For the one written spelling the original checker also supplies
    the face agreements, without any separately assembled charts. -/
def generateSameSource (spelling : ∀ i, (clauses i).written = written) :
    Presentation (motion := motion) target full I :=
  generate original rechecker clauses full cover (fun i => same_source original (clauses i) (spelling i))

end
end NatCubical.Glue.Sections.SignatureNativeGeneratedBoundaryPresentation
