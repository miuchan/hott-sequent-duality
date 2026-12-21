import CubicalSignatureNamedRawTerms
import CubicalSignatureVaryingInfinitary

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw.NamedLocalExample

open Signature
open LedgerIteration ConstructorCharts
open DemandComparison (Packed pack)
open BoundSides (CubeSub)

private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain
private abbrev one : Arity sorts := (.empty : Arity sorts).small () 0
private abbrev two : Arity sorts := one.small () 0
private abbrev three : Arity sorts := two.small () 0
private abbrev four : Arity sorts := three.small () 0
private abbrev FunctionIndex := Nat → Nat

private def signature : Signature sorts where
  Constructor := Bool
  declare
    | false => .external FunctionIndex (fun _ => .decoded ⟨two, (), 0⟩)
    | true => .decoded ⟨four, (), 1⟩

private def parameterized (f : FunctionIndex) : signature.Operation := ⟨false, ⟨f, PUnit.unit⟩⟩
private def caller : signature.Operation := ⟨true, PUnit.unit⟩

inductive Variable where
  | x | y | z | missing
  deriving DecidableEq

private def x : three.scope.Variable := .inl (.inl (.inr PUnit.unit))
private def y : three.scope.Variable := .inl (.inr PUnit.unit)
private def z : three.scope.Variable := .inr PUnit.unit

private def bindings : Named.Names Variable three.scope.Variable where
  lookup
    | .x => some x
    | .y => some y
    | .z => some z
    | .missing => none
  denotes token slot :=
    match token with
    | .x => x = slot
    | .y => y = slot
    | .z => z = slot
    | .missing => False
  exact token slot := by cases token <;> simp

/-- The external index is a function supplied in the written head
    name. Lookup uses it directly without deciding equality of functions. -/
inductive Head where
  | external (f : FunctionIndex)
  | missing

private def heads : Named.Names Head signature.Operation where
  lookup
    | .external f => some (parameterized f)
    | .missing => none
  denotes
    | .external f, op => parameterized f = op
    | .missing, _ => False
  exact label op := by cases label <;> simp

private def select : FunctionIndex := fun n => n*n + 1
private def chosen : Head := .external select

private def args (ref : heads.Reference chosen) :
    (signature.head ref.val).inputs.scope.Variable → Named.Raw Variable heads := by
  have resolved : parameterized select = ref.val := ref.property
  rw [← resolved]
  intro slot
  rcases slot with ((impossible | first) | next)
  · exact impossible.elim
  · exact .var .x
  · exact .var .z

private def writtenIndex : Named.Raw Variable heads := .call chosen args

private def operands : ∀ slot : (signature.head (parameterized select)).inputs.scope.Variable,
    Code signature three.scope ((signature.head (parameterized select)).inputs.scope.sort slot)
      ((signature.head (parameterized select)).inputs.scope.cube slot)
  | .inl (.inl impossible) => impossible.elim
  | .inl (.inr .unit) => .var x
  | .inr .unit => .var z

private def indexCode : Code signature three.scope () 0 := .apply (parameterized select) operands

private theorem read_index : Named.Reads bindings writtenIndex indexCode := by
  let ref : heads.Reference chosen := ⟨parameterized select, rfl⟩
  apply Named.Reads.call ref
  rintro ((impossible | first) | next)
  · exact impossible.elim
  · cases first
    exact .var Variable.x x rfl
  · cases next
    exact .var Variable.z z rfl

private def viewed {scope : DemandScope.{0,0,0} sorts} (code : Code signature scope () 0) :
    Code signature scope () 0 := .project () (.restrict CubeSub.identity code)

private def oneName : one.scope.Variable := .inr PUnit.unit
private def twoName : two.scope.Variable := .inr PUnit.unit

private def firstIndex : IndexAt signature one.scope () 0 :=
  ⟨(), 0, (), CubeSub.identity, viewed (Code.var oneName)⟩

private def secondIndex : IndexAt signature two.scope () 0 :=
  ⟨(), 0, (), CubeSub.identity, viewed (Code.var twoName)⟩

private def firstContext : Context signature one := .extend .empty (fun _ => none)
private def externalContext : Context signature two := .extend firstContext (fun _ => some firstIndex)
private def callerPrefix : Context signature three := .extend externalContext (fun _ => some secondIndex)

private def lastIndex : IndexAt signature three.scope () 0 :=
  ⟨(), 0, (), CubeSub.identity, indexCode⟩

private def callerContext : Context signature four := .extend callerPrefix (fun _ => some lastIndex)

private def domains : Domains signature where
  context
    | ⟨false, _⟩ => externalContext
    | ⟨true, _⟩ => callerContext

private abbrev Profile := signature.profile chain
private abbrev Test := DemandTest Profile three.scope
private abbrev Term := Packed Profile three.scope

private theorem cube_zero (name : three.scope.Variable) : three.scope.cube name = 0 := by
  rcases name with (((impossible | first) | second) | third)
  · exact impossible.elim
  · cases first; rfl
  · cases second; rfl
  · cases third; rfl

private def tagTerm (name : three.scope.Variable) : Term :=
  pack (.project (k := ()) () (.restrict ((cube_zero name).symm ▸ (CubeSub.identity : CubeSub 0 0)) (.var name)) :
    DemandTerm Profile three.scope () 0)

private def tag (name : three.scope.Variable) : Fin 3 :=
  match name with
  | .inl (.inl (.inl impossible)) => impossible.elim
  | .inl (.inl (.inr _)) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

private theorem tag_injective {first next : three.scope.Variable} (same : tag first = tag next) : first = next := by
  rcases first with (((impossible | first) | second) | third)
  · exact impossible.elim
  · cases first
    rcases next with (((impossible | first) | second) | third)
    · exact impossible.elim
    · cases first; rfl
    · nomatch same
    · nomatch same
  · cases second
    rcases next with (((impossible | first) | second) | third)
    · exact impossible.elim
    · nomatch same
    · cases second; rfl
    · nomatch same
  · cases third
    rcases next with (((impossible | first) | second) | third)
    · exact impossible.elim
    · nomatch same
    · nomatch same
    · cases third; rfl

/-- Read precisely the local guard shape, retaining a proof about the
    entire typed term. Calls and unrelated structural terms are refused. -/
private def readView (term : Term) : Option {name // term = tagTerm name} := by
  rcases term with ⟨sort, cube, body⟩
  cases body with
  | project arrow restricted =>
    cases restricted with
    | restrict sub atom =>
      cases atom with
      | var name =>
        by_cases h : cube = 0
        · subst cube
          cases sort
          cases arrow
          exact some ⟨name, by
            have equal : sub = (cube_zero name).symm ▸ (CubeSub.identity : CubeSub 0 0) :=
              funext fun slot => Fin.elim0 (cast (congrArg Fin (cube_zero name)) slot)
            cases equal
            rfl⟩
        · exact none
      | _ => exact none
    | _ => exact none
  | _ => exact none

private def allReadable : (items : List Term) → Decidable (∀ item, item ∈ items → (readView item).isSome)
  | [] => .isTrue fun _ impossible => by cases impossible
  | first :: tail =>
    letI := allReadable tail
    decidable_of_iff ((readView first).isSome ∧ ∀ item, item ∈ tail → (readView item).isSome) (by
      constructor
      · rintro ⟨here, prev⟩ item location
        rcases List.mem_cons.mp location with rfl | old
        · exact here
        · exact prev _ old
      · intro yes
        exact ⟨yes _ (List.mem_cons_self), fun item old => yes item (List.mem_cons_of_mem _ old)⟩)

private def comparison (basis : List Test) (query : Test) :
    Option (DecidableEq (GuardTransitivity.Local.Vertex basis query)) :=
  match allReadable (GuardTransitivity.Local.vocabulary basis query) with
  | .isFalse _ => none
  | .isTrue supported =>
    some fun first next =>
      let p := (readView first.val).get (supported first.val first.property)
      let q := (readView next.val).get (supported next.val next.property)
      if eq : tag p.val = tag q.val then
        .isTrue (Subtype.ext (p.property.trans ((congrArg tagTerm (tag_injective eq)).trans q.property.symm)))
      else .isFalse (fun same => by cases same; exact eq rfl)

private def firstGuard : callerPrefix.Guard := .inl (.inr ⟨PUnit.unit, rfl⟩)
private def secondGuard : callerPrefix.Guard := .inr ⟨PUnit.unit, rfl⟩

private def basis : List Test := [callerPrefix.test chain firstGuard, callerPrefix.test chain secondGuard]

private def known : GuardTransitivity.Local.PrefixSupport chain callerPrefix where
  basis := basis
  written test member := by
    simp only [basis, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨firstGuard, rfl⟩
    · exact ⟨secondGuard, rfl⟩
  comparison := comparison basis

private def need : Test := .equal ((viewed (.var z)).lower chain) ((viewed (.var x)).lower chain)

private theorem demanded (guard : (domains.context (parameterized select)).Guard) :
    ((domains.context (parameterized select)).test chain guard).substitutePositive
      (fun slot => (operands slot).lower chain) = need := by
  rcases guard with ((impossible | absent) | ⟨tag, _⟩)
  · exact impossible.elim
  · cases absent.property
  · cases tag
    rfl

/-- An executable decision on the local vocabulary finds the two-edge
    path from the final earlier input back to the first one. -/
theorem transitive_guard_resolves : (PrefixSupport.checkTest known need).isSome := by decide

private def missingEdge : GuardTransitivity.Local.PrefixSupport chain callerPrefix where
  basis := [callerPrefix.test chain firstGuard]
  written test member := by
    have equal := List.mem_singleton.mp member
    exact ⟨firstGuard, equal.symm⟩
  comparison := comparison [callerPrefix.test chain firstGuard]

theorem missing_guard_fails : PrefixSupport.checkTest missingEdge need = none := by decide

private theorem index_conditions : LocalCode.Conditions domains known indexCode := by
  constructor
  · rintro ((impossible | first) | next)
    · exact impossible.elim
    · cases first; trivial
    · cases next; trivial
  · intro guard
    rw [demanded]
    exact (PrefixSupport.checkTest_iff known need).mp transitive_guard_resolves

/-- The entire named expression is accepted by the same guard pass,
    retaining the actual function-valued name and scoped operands. -/
theorem named_index_accepted :
    (Named.checkLicensed (inferInstanceAs (DecidableEq Unit))
      Assembly.classical bindings domains known writtenIndex () 0).isSome :=
  (Named.checkLicensed_iff _ _ _ _ _ Assembly.classical_complete _ _ _).mpr
    ⟨indexCode, read_index, index_conditions⟩


private def emptySupport {arity} (ctx : Context signature arity) :
    GuardTransitivity.Local.PrefixSupport chain ctx where
  basis := []
  written _ impossible := by cases impossible
  comparison _ := none

private def firstPlan : PrefixPlan chain firstContext := .extend .empty (emptySupport .empty)
private def externalPlan : PrefixPlan chain externalContext := .extend firstPlan (emptySupport firstContext)
private def callerEarlierPlan : PrefixPlan chain callerPrefix := .extend externalPlan (emptySupport externalContext)

private def finalName : four.scope.Variable := .inr PUnit.unit
private def endpointCode : Code signature four.scope () 0 := .var finalName

private def source : Source signature where
  arguments op := Telescope.erase (domains.context op)
  IndexLaw _ _ := PEmpty
  index bad := bad.elim
  Cell := PUnit
  cell _ := caller
  dimension _ := 0
  endpoint _ _ := .var finalName

private def shape : source.Scoped where
  domains := domains
  arguments op := Telescope.reads_erasure (domains.context op)
  index a := a.2.2.elim
  indexRead a := a.2.2.elim
  endpoint _ _ := endpointCode
  endpointRead _ _ := .var finalName

private def plan (support : GuardTransitivity.Local.PrefixSupport chain callerPrefix) : source.Plan chain where
  shape := shape
  earlier
    | ⟨false, _⟩ => externalPlan
    | ⟨true, _⟩ => .extend callerEarlierPlan support
  completeScope op := emptySupport (domains.context op)

private theorem first_conditions : PrefixPlan.Conditions domains firstPlan :=
  ⟨True.intro, fun absent => by cases absent.property⟩

private theorem external_conditions : PrefixPlan.Conditions domains externalPlan :=
  ⟨first_conditions, fun _ => True.intro⟩

private theorem earlier_conditions : PrefixPlan.Conditions domains callerEarlierPlan :=
  ⟨external_conditions, fun _ => True.intro⟩

private theorem all_conditions : (plan known).Conditions := by
  refine ⟨?_, fun a => a.2.2.elim, fun _ => rfl, fun _ => True.intro⟩
  rintro ⟨label, _⟩
  cases label
  · exact external_conditions
  · exact ⟨earlier_conditions, fun _ => index_conditions⟩

/-- The uniform guard pass supplies an actual certificate for the whole
    source over a signature with function-valued external indices. -/
theorem whole_source_accepted : ((plan known).check Assembly.classical).isSome :=
  ((plan known).check_iff _ Assembly.classical_complete).mpr all_conditions

theorem whole_source_missing_guard : ((plan missingEdge).check Assembly.classical).isSome = false := by
  cases eq : ((plan missingEdge).check Assembly.classical).isSome with
  | false => rfl
  | true =>
    have all := ((plan missingEdge).check_iff _ Assembly.classical_complete).mp eq
    have field := (all.1 caller).2 ⟨PUnit.unit, rfl⟩
    have missing := field.2 (Sum.inr ⟨PUnit.unit, rfl⟩)
    change missingEdge.CertifiedQuery
      (((domains.context (parameterized select)).test chain (Sum.inr ⟨PUnit.unit, rfl⟩)).substitutePositive
        (fun slot => (operands slot).lower chain)) at missing
    have required := (demanded (Sum.inr ⟨PUnit.unit, rfl⟩)) ▸ missing
    have checked := (PrefixSupport.checkTest_iff missingEdge need).mpr required
    rw [missing_guard_fails] at checked
    cases checked

private noncomputable def accepted : source.Certificate chain :=
  (plan known).certify
    (((plan known).run Assembly.classical).get (((plan known).run_iff _ Assembly.classical_complete).mpr all_conditions)).down

theorem accepted_preserves_source : Source.erase accepted.lower = source :=
  accepted.erase_lower


theorem named_index_kept :
    ∃ checked,
      Named.checkLicensed (inferInstanceAs (DecidableEq Unit)) Assembly.classical bindings domains known writtenIndex () 0 =
        some checked ∧ checked.shape.code = lastIndex.expected :=
  Named.checkLicensed_of_reads _ _ _ _ _ Assembly.classical_complete read_index index_conditions

private abbrev labels := SignatureVaryingInfinitary.naturalDiagram sorts
private abbrev seed := domains.seed chain labels
private noncomputable abbrev theory := (accepted.lower.lower chain).canonicalTheory seed
private noncomputable abbrev canonical := ConsequentLaws.canonicalAt accepted.lower chain labels
private noncomputable abbrev inclusion := ConsequentLaws.seedInclusion accepted.lower chain labels
private noncomputable abbrev rows := accepted.lower.model chain labels

private theorem full : FullTarget rows (domains.templates chain) := theory.canonical_full seed

private noncomputable def earlierEnv : three.scope.Env canonical := fun slot =>
  (inclusion.component (three.scope.sort slot)).apply (d := three.scope.cube slot) (2 : Nat)

private theorem earlier_valid : callerPrefix.Valid rows earlierEnv := by
  refine ⟨⟨⟨True.intro, fun absent => by cases absent.property⟩, ?_⟩, ?_⟩
  · rintro ⟨slot, _⟩
    cases slot
    exact .project () (.restrict CubeSub.identity (.var oneName))
  · rintro ⟨slot, _⟩
    cases slot
    exact .project () (.restrict CubeSub.identity (.var twoName))

private theorem computational_index :
    ∃ result, DemandTerm.Eval rows earlierEnv (lastIndex.expected.lower chain) result :=
  index_total callerPrefix ((accepted.prefixes caller).2 ⟨PUnit.unit, rfl⟩) full earlierEnv earlier_valid

private noncomputable def completeEnv : four.scope.Env canonical
  | .inl slot => earlierEnv slot
  | .inr _ => Classical.choose computational_index

private theorem complete_valid : callerContext.Valid rows completeEnv := by
  refine ⟨earlier_valid, ?_⟩
  rintro ⟨slot, _⟩
  cases slot
  let observed := Classical.choose computational_index
  have identity : (canonical.arrow ()).apply
      ((canonical.carrier ()).restrict observed (CubeSub.identity : CubeSub 0 0)) = observed :=
    (canonical.identity _).trans ((canonical.carrier ()).identity _)
  change DemandTerm.Eval rows earlierEnv (lastIndex.expected.lower chain)
    ((canonical.arrow ()).apply ((canonical.carrier ()).restrict observed CubeSub.identity))
  exact identity.symm ▸ Classical.choose_spec computational_index

private theorem actual_row :
    ∃ row : rows.Row caller, ∀ slot, rows.input row slot = completeEnv slot :=
  full.eligible (op := caller) completeEnv
    ((callerContext.valid_iff_checks rows full.functional completeEnv).mp complete_valid)

private noncomputable def selectedRow := Classical.choose actual_row

/-- Both original raw endpoints compute on a real canonical row whose
    final dependent field used the automatically licensed named index. -/
theorem accepted_row_endpoints (side : Bool) :
    let law := Presentation.Law.endpoint (written := accepted.lower) PUnit.unit side
    let equation := accepted.lower.equation law
    Expr.Reads (source.endpoint PUnit.unit side) equation.result ∧
      DemandTerm.Eval rows (fun slot => rows.input selectedRow slot) (equation.result.lower chain)
        ((equation.lower chain).observe (rows.output selectedRow)) :=
  accepted.canonical_source_computes labels (Presentation.Law.endpoint (written := accepted.lower) PUnit.unit side) selectedRow


end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw.NamedLocalExample
