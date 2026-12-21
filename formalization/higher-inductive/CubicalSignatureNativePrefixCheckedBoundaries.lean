import CubicalSignatureNativePrefixBoundarySystems
import CubicalSignatureNativePrefixTermExpressions

namespace NatCubical.Glue.Sections.SignatureNativePrefixCheckedBoundaries

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism projection)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixBoundarySystems (Piece Patch Agree Compatible active union covered assemble)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member Expression nativeObservation)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeDependentSortDisplays (fibrant pack unpack unpack_pack pack_projection)
open SignatureNativeMixedRecipeCompiler (Decoded)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}

/-- Restrict evaluation to an actual external face. Both lexical zones
    remain the original ones and the chart reads the original argument. -/
def onFace (site : Site P.paths scope) (face : CofibrantParameterFace Cofibrations.original scope.base) : Site P.paths scope where
  input := guardShape site.input site.parameter face
  generated := .guard site.parameter face site.generated
  parameter := (guardInclusion site.input site.parameter face).thenMap site.parameter
  chart X := ((guardInclusion site.input site.parameter face).map X).thenMap (site.chart X)
  over X := congrArg ((guardInclusion site.input site.parameter face).map X).thenMap (site.over X)

variable {site : Site P.paths scope} {declared : RawTerm} (read : CodeRead host site declared)

/-- A boundary clause retains its written member, recursively evaluated
    morphism and type check against the declared fibre on the original face. -/
structure Clause where
  face : CofibrantParameterFace Cofibrations.original scope.base
  written : RawTerm
  term : Member host (onFace site face) written
  expression : Expression host P term
  atIndex : ∀ X, term.index.map X = ((guardInclusion site.input site.parameter face).map X).thenMap (read.index.map X)

namespace Clause

variable {read} (entry : Clause read)

def piece : Piece site.parameter read.index entry.face where
  value := entry.expression.morphism
  over X := (congrArg (fun morphism => (morphism.map X).thenMap (P.carrier.obj X).projection.value)
    entry.expression.evaluate.same).trans (entry.atIndex X)

def patch : Patch site.parameter read.index := ⟨entry.face, entry.piece⟩

/-- The checked member's universal decoded observation is the observation
    of the actual compiled face value at the original lexical argument. -/
theorem observes (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d)
    (visible : active site.parameter entry.face X point) :
    (nativeObservation X).apply (entry.piece.read X point visible) =
      (observeMember entry.term.member).apply ((site.chart X).apply point) :=
  (congrArg (fun map => map.apply ⟨point, visible⟩) (entry.expression.whole_read X)).symm

end Clause

private theorem native_ext (X : P.models.Obj) {d : Nat}
    {first next : (P.carrier.obj X).total.family.total.At d}
    (index : (P.carrier.obj X).projection.value.apply first = (P.carrier.obj X).projection.value.apply next)
    (observed : (nativeObservation X).apply first = (nativeObservation X).apply next) : first = next := by
  let model := P.carrier.obj X
  have packed : (pack model).apply first = (pack model).apply next :=
    (Russell.classifyLift (fibrant model)).ext
      ((congrArg (fun map => map.apply first) (pack_projection model)).trans
        (index.trans (congrArg (fun map => map.apply next) (pack_projection model)).symm)) observed
  exact (unpack_pack model first).symm.trans
    ((congrArg (unpack model).apply packed).trans (unpack_pack model next))

variable {read} (first next : Clause read)

/-- The corner law can be checked in the original lexical profile,
    at the common typed argument and after both guards are active. -/
def LexicalAgree : Prop :=
  ∀ {d : Nat} (name : scope.total.At d)
    (_left : first.face.Holds (scope.parameters.apply name))
    (_right : next.face.Holds (scope.parameters.apply name)),
    (observeMember first.term.member).apply name = (observeMember next.term.member).apply name

/-- The common result fibre and the lexical corner equation determine
    literal native equality, so the face system needs no second native corner law. -/
theorem agree (checked : LexicalAgree first next) : Agree first.piece next.piece := by
  intro X d point left right
  apply native_ext X
  · exact (first.piece.atResult X point left).trans (next.piece.atResult X point right).symm
  · let name := (site.chart X).apply point
    have original : scope.parameters.apply name = (site.parameter.map X).apply point :=
      congrArg (fun map => map.apply point) (site.over X)
    exact (first.observes X point left).trans
      ((checked name ((congrArg first.face.Holds original).mpr left)
        ((congrArg next.face.Holds original).mpr right)).trans (next.observes X point right).symm)

variable (read) (clauses : List (Clause read))

abbrev patches := clauses.map Clause.patch

theorem compatible (checked : clauses.Pairwise LexicalAgree) : Compatible (patches read clauses) :=
  List.Pairwise.map Clause.patch (fun first next corner => agree first next corner) checked

/-- The mixed compiler receives a decoded terminal whose boundary is the
    assembly of the checked source clauses on their original guards. -/
def decoded (checked : clauses.Pairwise LexicalAgree) : Decoded read :=
  SignatureNativePrefixBoundarySystems.decoded read (patches read clauses) (compatible read clauses checked)

/-- The terminal's actual compiled boundary reproduces the whole decoded
    observation of every original written clause. -/
theorem decoded_observes (checked : clauses.Pairwise LexicalAgree) (entry : Clause read) (found : entry ∈ clauses)
    (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d)
    (visible : active site.parameter entry.face X point) :
    (nativeObservation X).apply (((decoded read clauses checked).boundary.map X).apply
      ⟨point, covered (List.mem_map_of_mem (f := Clause.patch) found) X point visible⟩) =
        (observeMember entry.term.member).apply ((site.chart X).apply point) :=
  (congrArg (nativeObservation X).apply ((assemble (patches read clauses) (compatible read clauses checked)).reads
    entry.patch (List.mem_map_of_mem found) X point visible)).trans (entry.observes X point visible)

end
end NatCubical.Glue.Sections.SignatureNativePrefixCheckedBoundaries
