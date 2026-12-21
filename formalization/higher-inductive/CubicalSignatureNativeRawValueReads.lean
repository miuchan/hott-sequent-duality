import CubicalSignatureNativeRawSubstitutionExpressions
import CubicalSignatureNativeWrittenRawBoundaryCompiler

namespace NatCubical.Glue.Sections.SignatureNativeRawValueReads

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target ValueRead CutChart)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixRawArityMonos (Comparison variableArity)
open SignatureNativePrefixRecursiveCellTower (Endofunctor)
open SignatureNativeRawBoundaryExpressions (identity thenMap)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureLexicalChartReindex (observeMember)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
  (X : P.models.Obj) {F G : Endofunctor (D.space X)}

abbrev seed := rawSeed (entry := entry) X

/-- Interpret the full checked value by a natural raw expression. Its
    evaluation uses the original input chart of the lexical site. -/
structure Realization (read : ValueRead motion host site source)
    (chart : Map (site.input.space X) (F.obj (seed (entry := entry) X)).total) where
  expression : Comparison F (variableArity (D.space X))
  agrees : chart.thenMap (expression.value (seed (entry := entry) X)).val = read.native.map X

namespace Realization

variable {read : ValueRead motion host site source} {chart : Map (site.input.space X) (F.obj (seed (entry := entry) X)).total}
  (value : Realization X read chart)

theorem observed : (chart.thenMap (value.expression.value (seed (entry := entry) X)).val).thenMap
    (Russell.classifyTotal (entry.family X)).value = (site.chart X).thenMap (observeMember read.member) :=
  (congrArg (fun raw => raw.thenMap (Russell.classifyTotal (entry.family X)).value) value.agrees).trans
    (read.observes X).symm

/-- A primitive expression can be certified in the common decoded
    universe. The native result index is part of the same cut chart. -/
def ofObservation (expression : Comparison F (variableArity (D.space X)))
    (atIndex : chart.thenMap (F.obj (seed (entry := entry) X)).project = read.index.map X)
    (observed : (chart.thenMap (expression.value (seed (entry := entry) X)).val).thenMap
      (Russell.classifyTotal (entry.family X)).value = (site.chart X).thenMap (observeMember read.member)) :
    Realization X read chart where
  expression := expression
  agrees := Map.equal_of_apply_eq fun point => by
    apply (Russell.classifyLift (entry.family X)).ext
    · exact (congrArg (fun map => map.apply (chart.apply point)) (expression.value (seed (entry := entry) X)).property).trans
        (congrArg (fun map => map.apply point) atIndex)
    · exact congrArg (fun map => map.apply point) (observed.trans (read.observes X))

end Realization

/-- A comparison of an actual lexical substitution and its raw cut.
    The result is a square on whole presheaves at the original seed. -/
structure SubstitutionRead {openedScope : Scope.{u}} {opened : Site P.paths openedScope}
    (sub : Substitution site opened) (start : Map (site.input.space X) (F.obj (seed (entry := entry) X)).total)
    (finish : Map (opened.input.space X) (G.obj (seed (entry := entry) X)).total) where
  expression : Comparison F G
  square : start.thenMap (expression.value (seed (entry := entry) X)).val = (sub.arity.map X).thenMap finish

namespace SubstitutionRead

def id (chart : Map (site.input.space X) (F.obj (seed (entry := entry) X)).total) : SubstitutionRead (entry := entry) X (Substitution.id site) chart chart :=
  ⟨identity F, rfl⟩

variable {openedScope nextScope : Scope.{u}} {opened : Site P.paths openedScope} {atNext : Site P.paths nextScope}
  {sub : Substitution site opened} {next : Substitution opened atNext}
  {start : Map (site.input.space X) (F.obj (seed (entry := entry) X)).total} {finish : Map (opened.input.space X) (G.obj (seed (entry := entry) X)).total}
  {H : Endofunctor (D.space X)} {last : Map (atNext.input.space X) (H.obj (seed (entry := entry) X)).total}

/-- Retain the whole argument of each cut in a written substitution
    spine. The same square is then available to the next cut. -/
def thenDo (first : SubstitutionRead (entry := entry) X sub start finish) (later : SubstitutionRead (entry := entry) X next finish last) :
    SubstitutionRead (entry := entry) X (sub.thenMap next) start last where
  expression := thenMap first.expression later.expression
  square := (congrArg (fun map => map.thenMap (later.expression.value (seed (entry := entry) X)).val) first.square).trans
    (congrArg (sub.arity.map X).thenMap later.square)

variable {bodySource : RawTerm} {body : ValueRead motion host opened bodySource}
  (cut : SubstitutionRead (entry := entry) X sub start finish) (bodyRaw : Realization X body finish)

/-- The raw realization of a positive or external cut is computed by
    composing with the already compiled body. The checked outcome and its
    whole native observation come from the original lexical cut chart. -/
def read {outcome : Value scope.total} (result : CutChart sub body outcome)
    (checked : RawTerm.elaborate host scope source = some outcome) :
    Realization X (result.read sub body checked) start where
  expression := thenMap cut.expression bodyRaw.expression
  agrees := (congrArg (fun map => map.thenMap (bodyRaw.expression.value (seed (entry := entry) X)).val) cut.square).trans
    (congrArg (sub.arity.map X).thenMap bodyRaw.agrees)

end SubstitutionRead

section Boundary

open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativeGeneratedCompiledTower (ArityChart)
open SignatureNativeWrittenRawBoundaryCompiler (faceRead rawValue)

variable {target : Target entry host site source} {full : Guard scope.base} {I : Type v}
  (presentation : Presentation (motion := motion) target full I)
  (parameter : Parameter F scope.base) (chart : ArityChart presentation.rule X parameter)

abbrev Face (i : I) := Realization X (presentation.clauses i).read (faceRead presentation X parameter chart i)

variable (faces : ∀ i, Face X presentation parameter chart i)

/-- The recursive reads supply exactly the two original maps used by
    the boundary compiler, with no extra observation equation per face. -/
theorem face_agrees (i : I) : (presentation.clauses i).read.native.map X =
    rawValue presentation X parameter chart (fun i => (faces i).expression) i :=
  (faces i).agrees.symm

end Boundary

end
end NatCubical.Glue.Sections.SignatureNativeRawValueReads
