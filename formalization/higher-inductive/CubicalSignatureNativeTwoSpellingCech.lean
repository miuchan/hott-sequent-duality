import CubicalSignatureNativePrefixCheckedBoundaryCech
import CubicalSignatureNativeIdentityTranslation

namespace NatCubical.Glue.Sections.SignatureNativeTwoSpellingCech

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause)
open SignatureNativePrefixCheckedBoundaryCech (FaceCheck cornerFace RefinedRead refinementLeft refinementRight patches refinedCornerCover)
open SignatureNativePrefixResolutionDescent (Guard Cover)
open SignatureNativePrefixSignedCornerCharts (restrictScope lexicalMap)
open SignatureNativeLexicalCechDescent (Checked CornerCover)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureNativeIdentityTranslation (erase_member)

universe u v

noncomputable section

/-- A computed common spelling has an original checked reading for each
    input spelling and one actual common checked term on the written face. -/
structure Witness (host : Host.{u}) (scope : Scope.{u}) (code : Map scope.total russellUniverse.{u})
    (first next : RawTerm) (face : Guard scope.base) where
  left : Checked host scope first code
  right : Checked host scope next code
  common : Checked host (restrictScope scope face) first ((lexicalMap scope face).thenMap code)
  leftChart : MemberChart (lexicalMap scope face) left.member common.member
  rightChart : MemberChart (lexicalMap scope face) right.member common.member

variable {host : Host.{u}} {scope : Scope.{u}} {code : Map scope.total russellUniverse.{u}} {first next : RawTerm}
  (normalize : ∀ face : Guard scope.base, Witness host scope code first next face)

abbrev Spelling (written : RawTerm) : Prop := written = first ∨ written = next

private def retag {base faceScope : Scope.{u}} {source : RawTerm}
    {fromType intoType : Map base.total russellUniverse.{u}}
    (change : Map faceScope.total base.total) (prior : MemberAt fromType) (into : MemberAt intoType)
    (same : Synthesized.member fromType prior = .member intoType into)
    (read : Checked host faceScope source (change.thenMap fromType)) (chart : MemberChart change prior read.member) :
    {nextRead : Checked host faceScope source (change.thenMap intoType) //
      MemberChart change into nextRead.member ∧ observeMember nextRead.member = observeMember read.member} := by
  cases same
  exact ⟨read, chart, rfl⟩

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {site : Site P.paths scope} {declared : RawTerm} {target : Target entry host site declared}

private def readClause (clause : Clause target motion) (face : Guard scope.base)
    {written : RawTerm} (chosen : Checked host scope written code) (spelling : clause.written = written)
    (common : Checked host (restrictScope scope face) first ((lexicalMap scope face).thenMap code))
    (chart : MemberChart (lexicalMap scope face) chosen.member common.member) :
    {read : Checked host (restrictScope scope face) first ((lexicalMap scope face).thenMap target.code.name) //
      MemberChart (lexicalMap scope face) clause.selected read.member ∧ observeMember read.member = observeMember common.member} :=
  let exactValue := Option.some.inj (chosen.checked.symm.trans
    ((congrArg (RawTerm.elaborate host scope) spelling).symm.trans clause.read.checked))
  let exactMember := Option.some.inj (chosen.erased.symm.trans
    ((congrArg Value.eraseCore exactValue).trans (erase_member host clause.checked)))
  retag (faceScope := restrictScope scope face) (lexicalMap scope face) chosen.member clause.selected exactMember common chart

/-- Reuse the checked common term at the actual code selected by a
    clause. Both cases retain the original lexical observation. -/
def onClause (clause : Clause target motion) (spelling : Spelling (first := first) (next := next) clause.written)
    (face : Guard scope.base) :
    {read : Checked host (restrictScope scope face) first ((lexicalMap scope face).thenMap target.code.name) //
      MemberChart (lexicalMap scope face) clause.selected read.member ∧
        observeMember read.member = observeMember (normalize face).common.member} := by
  let chosen := normalize face
  have existsRead : Nonempty {read : Checked host (restrictScope scope face) first
      ((lexicalMap scope face).thenMap target.code.name) //
      MemberChart (lexicalMap scope face) clause.selected read.member ∧ observeMember read.member = observeMember chosen.common.member} := by
    rcases spelling with left | right
    · exact ⟨readClause clause face chosen.left left chosen.common chosen.leftChart⟩
    · exact ⟨readClause clause face chosen.right right chosen.common chosen.rightChart⟩
  exact Classical.choice existsRead

def faceCheck (clause : Clause target motion) (spelling : Spelling (first := first) (next := next) clause.written) :
    FaceCheck clause :=
  let found := onClause normalize clause spelling clause.face
  ⟨first, found.val, found.property.1⟩

variable {I : Type v} (clauses : I → Clause target motion)
  (spelling : ∀ i, Spelling (first := first) (next := next) (clauses i).written)
  (i j : I) {J : Type u} (refinements : J → Guard scope.base) (cover : Cover (cornerFace clauses i j) refinements)

/-- Both readings of a mixed corner are recovered by the one computed
    common term on that corner. Earlier face replays may choose separately. -/
def refinedRead (k : J) : RefinedRead clauses (fun i => faceCheck normalize (clauses i) (spelling i))
    i j refinements cover k := by
  let leftCorner := onClause normalize (clauses i) (spelling i) (refinements k)
  let rightCorner := onClause normalize (clauses j) (spelling j) (refinements k)
  let left := faceCheck normalize (clauses i) (spelling i)
  let right := faceCheck normalize (clauses j) (spelling j)
  refine ⟨first, _, leftCorner.val, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · exact leftCorner.property.1.observed.trans
      (congrArg (refinementLeft clauses i j refinements cover k).thenMap left.original.observed.symm)
  · exact (leftCorner.property.2.trans rightCorner.property.2.symm).trans
      (rightCorner.property.1.observed.trans
        (congrArg (refinementRight clauses i j refinements cover k).thenMap right.original.observed.symm))

variable (full : Guard scope.base) (wholeCover : Cover full (fun i => (clauses i).face))

def literalCorner : CornerCover
    (patches clauses full wholeCover (fun i => faceCheck normalize (clauses i) (spelling i)) i)
    (patches clauses full wholeCover (fun i => faceCheck normalize (clauses i) (spelling i)) j) :=
  let refinements : PUnit.{u+1} → Guard scope.base := fun _ => cornerFace clauses i j
  let cover : Cover (cornerFace clauses i j) refinements := ⟨fun _ =>
    ⟨fun active => ⟨PUnit.unit, active⟩, fun ⟨_, active⟩ => active⟩⟩
  refinedCornerCover clauses full wholeCover (fun i => faceCheck normalize (clauses i) (spelling i))
    i j refinements cover (refinedRead normalize clauses spelling i j refinements cover)

/-- The original typed guard union compiles by common lexical
    computation at each original literal intersection. -/
def compile := SignatureNativePrefixCheckedBoundaryCech.rule clauses full wholeCover
  (fun i => faceCheck normalize (clauses i) (spelling i))
  (fun i j => literalCorner normalize clauses spelling i j full wholeCover)

end
end NatCubical.Glue.Sections.SignatureNativeTwoSpellingCech
