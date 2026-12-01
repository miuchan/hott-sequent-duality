import CubicalSignatureNamedRawSource
import CubicalSignatureVaryingInfinitary

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw.NamedSourceExample

open Signature
open LedgerIteration ConstructorCharts
open BoundSides (CubeSub)

private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain
private abbrev FunctionIndex := Nat → Nat
private abbrev first : Arity sorts := (.empty : Arity sorts).small () 0
private abbrev many : Arity sorts := .extend first FunctionIndex (fun _ => ()) (fun _ => 0)
private abbrev entire : Arity sorts := many.small () 0

private def signature : Signature sorts where
  Constructor := PUnit
  declare _ := .external FunctionIndex (fun _ => .decoded ⟨entire, (), 1⟩)

private def operation (f : FunctionIndex) : signature.Operation := ⟨PUnit.unit, f, PUnit.unit⟩
private def chosen : FunctionIndex := fun n => n*n + 1

private def heads : Named.Names FunctionIndex signature.Operation where
  lookup f := some (operation f)
  denotes f op := operation f = op
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

inductive Name
  | index | future

private def onlyFirst : first.scope.Variable := .inr PUnit.unit
private def earlierFamily : many.scope.Variable := .inr chosen
private def onlyLast : entire.scope.Variable := .inr PUnit.unit
private def familyInEntire : entire.scope.Variable := .inl earlierFamily

private def emptyNames {A : Type} : Named.Names Name A where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private def firstNames : Named.Names Name first.scope.Variable where
  lookup | .index => some onlyFirst | .future => none
  denotes token slot := match token with | .index => onlyFirst = slot | .future => False
  exact token _ := by cases token <;> simp

private def manyNames : Named.Names Name many.scope.Variable where
  lookup _ := some earlierFamily
  denotes _ slot := earlierFamily = slot
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def finalNames : Named.Names Name entire.scope.Variable where
  lookup | .index => some onlyLast | .future => some familyInEntire
  denotes token slot := match token with | .index => onlyLast = slot | .future => familyInEntire = slot
  exact token _ := by cases token <;> simp

private def rawView (token : Name) : Named.Raw Name heads :=
  .project () () () (.restrict 0 0 CubeSub.identity (.var token))

private def view {scope : DemandScope.{0,0,0} sorts} (code : Code signature scope () 0) :
    Code signature scope () 0 :=
  .project () (.restrict CubeSub.identity code)

private def earlyRaw : Named.Telescope Name heads first :=
  .extend .empty emptyNames (fun _ => none)

private def field (token : Name) : Named.IndexDecl Name heads first () 0 :=
  ⟨(), 0, (), CubeSub.identity, rawView token⟩

private def middleRaw (bad : Bool) : Named.Telescope Name heads many :=
  .extend earlyRaw firstNames (fun _ => some (field (if bad then .future else .index)))

private def finalRawIndex : Named.IndexDecl Name heads many () 0 :=
  ⟨(), 0, (), CubeSub.identity, rawView .index⟩

private def rawArguments (bad : Bool) : Named.Telescope Name heads entire :=
  .extend (middleRaw bad) manyNames (fun _ => some finalRawIndex)

inductive IndexLaw : sorts.Obj → Nat → Type
  | atFunction (f : FunctionIndex) : IndexLaw () 0

private def source (bad : Bool) : Named.Source Name heads where
  arguments _ := rawArguments bad
  IndexLaw := IndexLaw
  index {_ _} name := by
    cases name with
    | atFunction f => exact ⟨f, fun _ => CubeSub.close false, fun _ => (), fun _ => finalNames, fun _ => .var .index⟩
  Identity := PUnit
  dimension _ := 0
  identity _ := ⟨chosen, fun _ => finalNames, fun _ side => .var (if side then .future else .index)⟩

private def earlyContext : Context signature first :=
  .extend .empty (fun _ => none)

private def middleIndex : IndexAt signature first.scope () 0 :=
  ⟨(), 0, (), CubeSub.identity, view (Code.var onlyFirst)⟩

private def middleContext : Context signature many :=
  .extend earlyContext (fun _ => some middleIndex)

private def finalIndex : IndexAt signature many.scope () 0 :=
  ⟨(), 0, (), CubeSub.identity, view (Code.var earlierFamily)⟩

private def entireContext : Context signature entire :=
  .extend middleContext (fun _ => some finalIndex)

private theorem early_read : Named.Telescope.Reads earlyRaw earlyContext :=
  .extend .empty (fun _ => .absent)

private theorem middle_read : Named.Telescope.Reads (middleRaw false) middleContext :=
  .extend early_read (fun _ => .present _ (.project () (.restrict CubeSub.identity (.var Name.index onlyFirst rfl))))

private theorem entire_read : Named.Telescope.Reads (rawArguments false) entireContext :=
  .extend middle_read (fun _ => .present _ (.project () (.restrict CubeSub.identity (.var Name.index earlierFamily rfl))))

private def shadowedScope : (source false).Scoped where
  arguments _ := ⟨entireContext, entire_read⟩
  indices a := by
    rcases a with ⟨i, d, law⟩
    cases law with
    | atFunction f => exact ⟨⟨operation f, rfl⟩, .mk (.var onlyLast) (.var Name.index onlyLast rfl)⟩
  cells _ := ⟨⟨operation chosen, rfl⟩, fun
    | false => ⟨.var onlyLast, .var Name.index onlyLast rfl⟩
    | true => ⟨.var familyInEntire, .var Name.future familyInEntire rfl⟩⟩

private noncomputable def solver : Assembly := Assembly.classical
private def sortEq : DecidableEq sorts.Obj := inferInstanceAs (DecidableEq Unit)

/-- This reads an independent written telescope of actual function
    indices and both kinds of named laws. -/
theorem whole_named_scopes : (source false).scope sortEq solver = some shadowedScope :=
  (source false).scope_replay sortEq solver Assembly.classical_complete shadowedScope

/-- The reused token names the first field in the infinitary extension
    and the chosen member of that extension at the next binder. -/
theorem shadowed_readings :
    Named.Reads firstNames (rawView Name.index) middleIndex.expected ∧
      Named.Reads manyNames (rawView Name.index) finalIndex.expected :=
  ⟨.project () (.restrict CubeSub.identity (.var Name.index onlyFirst rfl)),
    .project () (.restrict CubeSub.identity (.var Name.index earlierFamily rfl))⟩

private theorem middle_bad :
    Named.Telescope.check sortEq solver (middleRaw true) = none :=
  Named.Telescope.check_rejects_field sortEq solver earlyRaw firstNames
    (fun _ : FunctionIndex => some (field Name.future)) chosen rfl

/-- Using the later name too early is rejected already by scoping,
    although the identical spelling occurs in the later lookup. -/
theorem future_name_rejected : ((source true).scope sortEq solver).isSome = false := by
  cases result : (source true).scope sortEq solver with
  | none => rfl
  | some found =>
    have read := Named.Telescope.check_replay sortEq solver Assembly.classical_complete
      (found.arguments (operation chosen))
    change Named.Telescope.check sortEq solver (rawArguments true) = _ at read
    have rejected := Named.Telescope.check_rejects_previous sortEq solver (middleRaw true) manyNames
      (fun _ : PUnit => some finalRawIndex) middle_bad
    have impossible : (none : Option (Named.Telescope.Checked (rawArguments true))) =
        some (found.arguments (operation chosen)) := rejected.symm.trans read
    cases impossible

private def noDemands {arity : Arity sorts} (context : Context signature arity) :
    GuardTransitivity.Local.PrefixSupport chain context where
  basis := []
  written _ impossible := by cases impossible
  comparison _ := none

private def policy : Named.Source.GuardPolicy (sig := signature) chain where
  earlier := noDemands
  law _ := noDemands

private theorem good_guards : (shadowedScope.plan policy).Conditions := by
  refine ⟨?_, ?_, fun _ => rfl, fun a => ?_⟩
  · intro _
    exact ⟨⟨⟨True.intro, fun absent => by cases absent.property⟩, fun _ => True.intro⟩, fun _ => True.intro⟩
  · rintro ⟨i, d, law⟩
    cases law
    exact True.intro
  · cases a.2 <;> exact True.intro

private def accepted : (source false).Accepted policy :=
  ⟨shadowedScope, good_guards⟩

theorem whole_named_accepted : (source false).check sortEq solver policy = some accepted :=
  (source false).check_replay sortEq solver policy Assembly.classical_complete accepted

theorem whole_named_round_trip : Source.erase accepted.certificate.lower = shadowedScope.direct :=
  accepted.direct_round_trip

private abbrev seedDiagram := SignatureVaryingInfinitary.naturalDiagram sorts
private abbrev seed := shadowedScope.domains.seed chain seedDiagram
private abbrev presentation := accepted.certificate.lower
private noncomputable abbrev theory := (presentation.lower chain).canonicalTheory seed
private noncomputable abbrev canonical := ConsequentLaws.canonicalAt presentation chain seedDiagram
private noncomputable abbrev inclusion := ConsequentLaws.seedInclusion presentation chain seedDiagram
private noncomputable abbrev rows := presentation.model chain seedDiagram

private noncomputable def inputs : entire.scope.Env canonical := fun slot =>
  (inclusion.component (entire.scope.sort slot)).apply (d := entire.scope.cube slot) (2 : Nat)

private theorem valid : entireContext.Valid rows inputs := by
  refine ⟨⟨⟨True.intro, fun absent => by cases absent.property⟩, ?_⟩, ?_⟩
  · rintro ⟨function, _⟩
    exact .project () (.restrict CubeSub.identity (.var onlyFirst))
  · rintro ⟨slot, _⟩
    cases slot
    exact .project () (.restrict CubeSub.identity (.var earlierFamily))

private theorem actual (function : FunctionIndex) :
    ∃ row : rows.Row (operation function), ∀ slot, rows.input row slot = inputs slot := by
  have full := theory.canonical_full seed
  exact full.eligible (op := operation function) inputs
    ((entireContext.valid_iff_checks rows full.functional inputs).mp valid)

private noncomputable def row (function : FunctionIndex) := Classical.choose (actual function)

/-- Both original *named* endpoints compute on the actual coherent
    argument table built from the accepted named telescope. -/
theorem named_endpoint_on_actual_row (side : Bool) :
    let cell := accepted.named.cells PUnit.unit
    let law := Presentation.Law.endpoint (written := presentation) PUnit.unit side
    let eq := presentation.equation law
    Named.Reads (((source false).identity PUnit.unit).names cell.op)
      (((source false).identity PUnit.unit).endpoint cell.op side) eq.result ∧
      DemandTerm.Eval rows (fun slot => rows.input (row chosen) slot)
        (eq.result.lower chain) ((eq.lower chain).observe (rows.output (row chosen))) :=
  accepted.canonical_named_endpoint seedDiagram PUnit.unit side (row chosen)

/-- Each function-indexed named index law computes on its own actual
    row with exactly the resolved name and the written observation. -/
theorem named_index_on_actual_row (function : FunctionIndex) :
    let index := (source false).index (IndexLaw.atFunction function)
    let read := accepted.named.indices ⟨(), 0, IndexLaw.atFunction function⟩
    let law := Presentation.Law.index (written := presentation) (IndexLaw.atFunction function)
    let eq := presentation.equation law
    Named.Reads (index.names read.op) (index.rhs read.op) eq.result ∧
      DemandTerm.Eval rows (fun slot => rows.input (row function) slot)
        (eq.result.lower chain) ((eq.lower chain).observe (rows.output (row function))) :=
  accepted.canonical_named_index seedDiagram ⟨(), 0, IndexLaw.atFunction function⟩ (row function)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw.NamedSourceExample
