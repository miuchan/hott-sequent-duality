import CubicalLexicalDirectSourceCutObstruction
import CubicalParameterDecoratedQuote

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open ScheduledRussellProducts (Small)

/-- Finite source presentations offered in each actual telescope.
Only primitive values, type and code expressions, and scoped
interval positions require a choice of written representation. -/
structure SourceCatalogue where
  names : ∀ {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count),
    VariableDeclarations scope → InferredMember context → List Nat
  types : ∀ {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count),
    VariableDeclarations scope → ExpectedType context → List (Expr .formation count scope.dimensionCount)
  codes : ∀ {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count),
    VariableDeclarations scope → Map context russellUniverse.{0} → List (Expr .code count scope.dimensionCount)
  positions : ∀ {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count),
    VariableDeclarations scope → WrittenPosition scope → List (Dimension scope.dimensionCount)

abbrev SourceCandidate {context : Presheaf.{0}} (scope : Telescope context count) (decls : VariableDeclarations scope) :=
  {written : CutSource scope decls // written.SourceCutFree}

private def rowCombinations : {arity : Nat} → {Row : Fin arity → Type u} →
    ((i : Fin arity) → List (Row i)) → List ((i : Fin arity) → Row i)
  | 0, _, _ => [fun i => i.elim0]
  | n + 1, _, options =>
    (options 0).flatMap fun first => (rowCombinations (fun i : Fin n => options i.succ)).map (Fin.cases first)

theorem rowCombinations_mem_iff {arity : Nat} {Row : Fin arity → Type u}
    (options : (i : Fin arity) → List (Row i)) (table : (i : Fin arity) → Row i) :
    table ∈ rowCombinations options ↔ ∀ i, table i ∈ options i := by
  induction arity with
  | zero =>
    constructor
    · intro _ i
      exact i.elim0
    · intro _
      change table ∈ [fun i => i.elim0]
      apply List.mem_singleton.mpr
      funext i
      exact i.elim0
  | succ arity ih =>
    constructor
    · intro found i
      obtain ⟨first, firstAt, tailFound⟩ := List.mem_flatMap.mp found
      obtain ⟨rest, restAt, rfl⟩ := List.mem_map.mp tailFound
      exact Fin.cases firstAt (fun j => (ih (fun i => options i.succ) rest).mp restAt j) i
    · intro every
      apply List.mem_flatMap.mpr
      refine ⟨table 0, every 0, ?_⟩
      apply List.mem_map.mpr
      refine ⟨fun i => table i.succ, (ih _ _).mpr (fun i => every i.succ), ?_⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

private def relabelWall {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {old new : DependentKan.Exterior context}
    (same : old = new)
    (wall : SourceCandidate (.dimension (.face scope old.face)) ((decls.faceExtension old.face).dimensionExtension)) :
    SourceCandidate (.dimension (.face scope new.face)) ((decls.faceExtension new.face).dimensionExtension) := by
  subst new
  exact wall

/-- Traverse the actual cut-free native certificate and generate the
legacy source constructor at each node. A Russell node offers code
expressions for its actual observed code. A Kan node uses all of its
ordered dependent walls with their original written face codes. -/
def sourceCandidates (catalogue : SourceCatalogue) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → (decls : VariableDeclarations scope) →
    ParameterDecorated scope member → List (SourceCandidate scope decls)
  | _, _, scope, _, member, decls, .given form _ =>
    (catalogue.names scope decls ⟨_, member, form⟩).map fun label => ⟨.name label, True.intro⟩
  | _, _, _, _, _, _, .variable _ index => [⟨.variable index, True.intro⟩]
  | _, _, _, _, _, decls, .lambda head body =>
    (sourceCandidates catalogue (decls.termExtension head) body).map fun written =>
      ⟨.lambda head written.val, written.property⟩
  | _, _, _, _, _, decls, ParameterDecorated.apply _ fn arg =>
    (sourceCandidates catalogue decls fn).flatMap fun writtenFn =>
      (sourceCandidates catalogue decls arg).map fun writtenArg =>
        ⟨.apply writtenFn.val writtenArg.val, by
          simpa only [SourceCutFree] using And.intro writtenFn.property writtenArg.property⟩
  | _, _, _, _, _, decls, ParameterDecorated.pair tail left right =>
    (sourceCandidates catalogue decls left).flatMap fun writtenLeft =>
      (sourceCandidates catalogue decls right).map fun writtenRight =>
        ⟨.pair left.read.formation tail writtenLeft.val writtenRight.val, by
          simpa only [SourceCutFree] using And.intro writtenLeft.property writtenRight.property⟩
  | _, _, _, _, _, decls, ParameterDecorated.first _ operand =>
    (sourceCandidates catalogue decls operand).map fun written => ⟨.first written.val, written.property⟩
  | _, _, _, _, _, decls, ParameterDecorated.second _ operand =>
    (sourceCandidates catalogue decls operand).map fun written => ⟨.second written.val, written.property⟩
  | _, _, scope, _, _, decls, .convert form _ body =>
    (catalogue.types scope decls ⟨_, form⟩).flatMap fun expr =>
      (sourceCandidates catalogue decls body).map fun written => ⟨.ascribeBuilt expr written.val, written.property⟩
  | _, _, _, _, _, decls, .pathAbstract body =>
    (sourceCandidates catalogue decls.dimensionExtension body).map fun written => ⟨.pathAbstract written.val, written.property⟩
  | _, _, scope, _, _, decls, .pathAbstractAt endpoints body _ =>
    (catalogue.types scope.dimension decls.dimensionExtension ⟨_, body.read.formation⟩).flatMap fun expr =>
      (sourceCandidates catalogue decls (endpoints false)).flatMap fun low =>
        (sourceCandidates catalogue decls (endpoints true)).flatMap fun high =>
          (sourceCandidates catalogue decls.dimensionExtension body).map fun written =>
            ⟨.pathAt expr low.val high.val written.val, by
              simpa only [SourceCutFree] using And.intro low.property (And.intro high.property written.property)⟩
  | _, _, scope, _, _, decls, ParameterDecorated.pathApply _ _ path position _ _ =>
    (catalogue.positions scope decls position).flatMap fun coordinate =>
      (sourceCandidates catalogue decls path).map fun written => ⟨.pathApply written.val coordinate, written.property⟩
  | _, _, scope, _, _, decls, ParameterDecorated.compose faces guards denotes ambient lower walls _ =>
    let wallOptions := rowCombinations fun i =>
      (sourceCandidates catalogue (decls.faceExtension (faces i).face).dimensionExtension (walls i)).map
        (relabelWall (decls := decls) (congrFun denotes i).symm)
    (catalogue.types scope.dimension decls.dimensionExtension ⟨_, ambient⟩).flatMap fun expr =>
      (sourceCandidates catalogue decls lower).flatMap fun cap =>
        wallOptions.map fun writtenWalls =>
          ⟨.compose expr cap.val guards (fun i => (writtenWalls i).val), by
            simpa only [SourceCutFree] using And.intro cap.property (fun i => (writtenWalls i).property)⟩
  | _, _, _, _, _, decls, ParameterDecorated.glue formed base part _ =>
    (sourceCandidates catalogue decls base).flatMap fun writtenBase =>
      (sourceCandidates catalogue (decls.faceExtension formed.input.face) part).map fun writtenPart =>
        ⟨.glue formed writtenBase.val writtenPart.val, by
          simpa only [SourceCutFree] using And.intro writtenBase.property writtenPart.property⟩
  | _, _, _, _, _, decls, ParameterDecorated.unglue _ body =>
    (sourceCandidates catalogue decls body).map fun written => ⟨.unglue written.val, written.property⟩
  | _, _, scope, _, _, decls, .ascribeRussell (code := code) meaning _ body =>
    (catalogue.codes scope decls (DependentRussell.observe code meaning)).flatMap fun expr =>
      (sourceCandidates catalogue decls body).map fun written => ⟨.ascribeBuiltCode expr written.val, written.property⟩

section ExactSearch

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope}

/-- A test policy is needed only for the actual successful readings
of the finite candidates. Failed compiler queries are tested by the
compiler itself, and arbitrary semantic sections need no equality
decision. -/
def ExactReadTests (host : Host) (expected : InferredMember context) (candidates : List (SourceCandidate scope decls)) : Type 1 :=
  ∀ candidate, candidate ∈ candidates → ∀ actual, observe host candidate.val = some actual → Decidable (actual = expected)

structure ExactSourceResult (host : Host) (expected : InferredMember context)
    (candidates : List (SourceCandidate scope decls)) where
  candidate : SourceCandidate scope decls
  listed : candidate ∈ candidates
  reads : observe host candidate.val = some expected

private def testCandidate (host : Host) (expected : InferredMember context) (candidates : List (SourceCandidate scope decls))
    (tests : ExactReadTests host expected candidates) (chosen : {candidate // candidate ∈ candidates}) :
    Option (ExactSourceResult host expected candidates) :=
  match read : observe host chosen.val.val with
  | none => none
  | some actual =>
    letI := tests chosen.val chosen.property actual read
    if correct : actual = expected then
      some ⟨chosen.val, chosen.property, read.trans (congrArg some correct)⟩
    else none

private theorem testCandidate_none_iff (host : Host) (expected : InferredMember context)
    (candidates : List (SourceCandidate scope decls)) (tests : ExactReadTests host expected candidates)
    (chosen : {candidate // candidate ∈ candidates}) :
    testCandidate host expected candidates tests chosen = none ↔ observe host chosen.val.val ≠ some expected := by
  unfold testCandidate
  split
  · rename_i read
    simp [read]
  · rename_i actual read
    conv => rhs; rw [read]
    by_cases equal : actual = expected
    · simp [equal]
    · simp [equal]

def findSource (host : Host) (expected : InferredMember context) (candidates : List (SourceCandidate scope decls))
    (tests : ExactReadTests host expected candidates) : Option (ExactSourceResult host expected candidates) :=
  candidates.attach.findSome? (testCandidate host expected candidates tests)

theorem findSource_none_iff (host : Host) (expected : InferredMember context)
    (candidates : List (SourceCandidate scope decls)) (tests : ExactReadTests host expected candidates) :
    findSource host expected candidates tests = none ↔
      ∀ candidate, candidate ∈ candidates → observe host candidate.val ≠ some expected := by
  unfold findSource
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro missing candidate listed
    exact (testCandidate_none_iff host expected candidates tests ⟨candidate, listed⟩).mp
      (missing ⟨candidate, listed⟩ (List.mem_attach candidates _))
  · intro unavailable chosen _
    exact (testCandidate_none_iff host expected candidates tests chosen).mpr (unavailable chosen.val chosen.property)

theorem ExactSourceResult.compiles {host : Host} {expected : InferredMember context}
    {candidates : List (SourceCandidate scope decls)} (result : ExactSourceResult host expected candidates) :
    ∃ output, compile host result.candidate.val = some output ∧ output.CutFreeSyntax ∧
      ∀ receiver, output.infer receiver = some expected := by
  have observe := result.reads
  rw [← observe_exact] at observe
  obtain ⟨reading, derived, agrees⟩ := Option.map_eq_some_iff.mp observe
  obtain ⟨output, compiled, cutFree, reads, _⟩ := compile_exact (eliminate_reflects host _ reading derived)
  exact ⟨output, compiled, cutFree, fun receiver => (reads receiver).trans (congrArg some agrees)⟩

variable {type : Small context} {member : Section type}

/-- Check structurally generated legacy presentations against the
actual compiled reading of the native certificate. -/
def reifySource (catalogue : SourceCatalogue) (host : Host) (decls : VariableDeclarations scope)
    (native : ParameterDecorated scope member)
    (tests : ExactReadTests host native.inferredMember (sourceCandidates catalogue decls native)) :
    Option (ExactSourceResult host native.inferredMember (sourceCandidates catalogue decls native)) :=
  findSource host native.inferredMember (sourceCandidates catalogue decls native) tests

theorem reifySource_none_iff (catalogue : SourceCatalogue) (host : Host) (decls : VariableDeclarations scope)
    (native : ParameterDecorated scope member)
    (tests : ExactReadTests host native.inferredMember (sourceCandidates catalogue decls native)) :
    reifySource catalogue host decls native tests = none ↔
      ∀ candidate, candidate ∈ sourceCandidates catalogue decls native →
        observe host candidate.val ≠ some native.inferredMember :=
  findSource_none_iff host native.inferredMember (sourceCandidates catalogue decls native) tests

end ExactSearch

section CompiledBridge

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope}

def CompiledReadTests (catalogue : SourceCatalogue) (host : Host) (source : CutSource scope decls) : Type 1 :=
  ∀ reading : SurfaceReading scope, eliminate host source = some reading →
    ExactReadTests host reading.inferredMember (sourceCandidates catalogue decls reading.term)

structure ReifiedCompilation (host : Host) (source : CutSource scope decls) where
  written : SourceCandidate scope decls
  reading : InferredMember context
  sourceAccepted : observe host source = some reading
  writtenAccepted : observe host written.val = some reading

/-- Compile the original source to its native certificate, then
search for an exact, cut-free source representation of that result. -/
def reifyCompilation (catalogue : SourceCatalogue) (host : Host) (source : CutSource scope decls)
    (tests : CompiledReadTests catalogue host source) : Option (ReifiedCompilation host source) :=
  match checked : eliminate host source with
  | none => none
  | some reading =>
    (reifySource catalogue host decls reading.term (tests reading checked)).map fun result =>
      ⟨result.candidate, reading.inferredMember, by rw [← observe_exact, checked]; rfl, result.reads⟩

/-- The absence of a result means none of the native certificate's
listed source presentations compiles to the required exact reading.
The condition is vacuous if the original source failed checking. -/
theorem reifyCompilation_none_iff (catalogue : SourceCatalogue) (host : Host) (source : CutSource scope decls)
    (tests : CompiledReadTests catalogue host source) :
    reifyCompilation catalogue host source tests = none ↔
      ∀ emitted : SurfaceReading scope, eliminate host source = some emitted →
        ∀ candidate, candidate ∈ sourceCandidates catalogue decls emitted.term →
          observe host candidate.val ≠ some emitted.inferredMember := by
  unfold reifyCompilation
  split
  · rename_i denied
    simp [denied]
  · rename_i actual accepted
    rw [Option.map_eq_none_iff]
    have exactFailure := reifySource_none_iff catalogue host decls actual.term (tests actual accepted)
    constructor
    · intro failed emitted checked
      have same := Option.some.inj (accepted.symm.trans checked)
      subst emitted
      exact exactFailure.mp failed
    · intro failed
      exact exactFailure.mpr (failed actual accepted)

theorem ReifiedCompilation.compiledRead_eq {host : Host} {source : CutSource scope decls}
    (result : ReifiedCompilation host source) (receiver : Conversions) :
    (compile host result.written.val).bind (ParameterSurface.infer receiver) =
      (compile host source).bind (ParameterSurface.infer receiver) := by
  rw [observe_compiled, observe_compiled, result.sourceAccepted, result.writtenAccepted]

theorem ReifiedCompilation.compiles {host : Host} {source : CutSource scope decls}
    (result : ReifiedCompilation host source) :
    ∃ (original output : ParameterSurface scope),
      compile host source = some original ∧ compile host result.written.val = some output ∧
      result.written.val.SourceCutFree ∧ output.CutFreeSyntax ∧
      ∀ receiver, original.infer receiver = output.infer receiver := by
  have first := result.sourceAccepted
  have next := result.writtenAccepted
  rw [← observe_exact] at first next
  obtain ⟨original, originalAt, _⟩ := Option.map_eq_some_iff.mp first
  obtain ⟨candidate, candidateAt, _⟩ := Option.map_eq_some_iff.mp next
  obtain ⟨firstOutput, firstCompiled, _, _, _⟩ := compile_exact (eliminate_reflects host _ original originalAt)
  obtain ⟨nextOutput, nextCompiled, nextFree, _, _⟩ := compile_exact (eliminate_reflects host _ candidate candidateAt)
  refine ⟨firstOutput, nextOutput, firstCompiled, nextCompiled, result.written.property, nextFree, ?_⟩
  intro receiver
  have same := result.compiledRead_eq receiver
  rw [firstCompiled, nextCompiled] at same
  exact same.symm

end CompiledBridge

namespace ReificationExample

open Lexical (SubstitutionContext)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)

private abbrev base := Telescope.empty terminal
private abbrev line := Telescope.dimension base
private abbrev decls := VariableDeclarations.default base
private abbrev lineDecls := decls.dimensionExtension

private def digit {context : Presheaf.{0}} (scope : Telescope context count) : SurfaceReading scope :=
  let type := fibrantNat.reindex (⟨fun _ => (), fun _ _ => rfl⟩ : Map context terminal)
  let member : Section type := ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.given type) member)

private def namedPull : {context : Presheaf.{0}} → {count : Nat} → (scope : Telescope context count) →
    Option (SurfaceReading scope)
  | _, _, .dimension prior => some ((digit prior).pull (.dimension prior) (forgetDimension _))
  | _, _, _ => none

private def host : Host where
  lexical :=
    { conversions := ⟨fun _ _ => none⟩
      typeName _ _ := none
      termName scope label := if label = 7 then some (digit scope) else if label = 8 then namedPull scope else none
      pathHead _ := none
      pathBoundary _ := none
      glueBoundary _ := none
      kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension := fun {_context} {_count} _ {_part} {_base} _ _ => none

private def forgetWritten : LexicalSubstitution 0 base.dimensionCount 0 line.dimensionCount :=
  ⟨Fin.elim0, Fin.elim0⟩

private def forget : SubstitutionContext :=
  ⟨base, line, forgetWritten, .ofMap (forgetDimension terminal) fun index => index.elim0, decls, lineDecls⟩

private def original : CutSource line lineDecls := .cut forget (.name 7)

private def pulled := (digit base).pull line (forgetDimension terminal)

private def catalogue : SourceCatalogue where
  names _ _ _ := [0, 8]
  types _ _ _ := []
  codes _ _ _ := []
  positions _ _ _ := []

private def tests : CompiledReadTests catalogue host original := by
  intro reading accepted
  change some pulled = some reading at accepted
  have equal := Option.some.inj accepted
  subst reading
  intro candidate listed actual successful
  change candidate ∈ ([⟨.name 0, True.intro⟩, ⟨.name 8, True.intro⟩] : List (SourceCandidate line lineDecls)) at listed
  have exactRead : actual = pulled.inferredMember := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · cases successful
    · exact (Option.some.inj successful).symm
  exact .isTrue exactRead

private def selectedLabel (result : ReifiedCompilation host original) : Option Nat :=
  match result.written.val with
  | .name label => some label
  | _ => none

/-- The first proposed numeral name fails actual checking. The next
name stands for the actual literal pull, and compiling readback
returns that cut-free name. The finite decisions here use only the
two offered compiler results. -/
theorem pulledName_readback :
    (reifyCompilation catalogue host original tests).bind selectedLabel = some 8 := by
  rfl

private def noUsableCatalogue : SourceCatalogue := { catalogue with names := fun _ _ _ => [0] }

private def deniedTests : CompiledReadTests noUsableCatalogue host original := by
  intro reading accepted
  change some pulled = some reading at accepted
  have equal := Option.some.inj accepted
  subst reading
  intro candidate listed actual successful
  change candidate ∈ ([⟨.name 0, True.intro⟩] : List (SourceCandidate line lineDecls)) at listed
  have only := List.mem_singleton.mp listed
  subst candidate
  cases successful

/-- With only the rejected offer, the same accepted cut and native
certificate have no exact readback in this finite source search. -/
theorem missingPulledName_fails :
    reifyCompilation noUsableCatalogue host original deniedTests = none :=
  rfl

end ReificationExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
