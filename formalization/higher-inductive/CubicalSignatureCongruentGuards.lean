import CubicalSignatureGuardCongruence
import CubicalSignatureTransitiveGuards

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.CongruentGuards

open ConstructorOperands HeadResolution
open ComputedGuards (SignatureDomains Symbols Support)
open FiniteDeclarations (Module)
open BoundSides (CubeSub)

universe m

section Compiler

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sortNames : Names J.Obj} {declarations : DeclarationCompiler.Table.{m}}
  {heads : Module sortNames declarations} (declared : SignatureDomains heads) (symbols : Symbols heads.signature)

private def testEq (scope : heads.signature.lower.Operation) :
    DecidableEq (DemandTest (heads.signature.lower.profile C) (heads.signature.lower.head scope).inputs.scope) :=
  DemandComparison.decideTest heads.positions (heads.positions scope) symbols.operations symbols.sorts symbols.arrows

abbrev Known (scope : heads.signature.lower.Operation)
    (query : DemandTest (heads.signature.lower.profile C) (heads.signature.lower.head scope).inputs.scope) :=
  FiniteHornSaturation.Derives (GuardCongruence.closure (testEq symbols scope))
    (declared.finite scope).tests
    (GuardCongruence.Rules (declared.domains.templates C) heads.positions symbols.sorts symbols.arrows symbols.operations
      (fun op => (declared.finite op).guards) (fun op => (declared.finite op).all_listed)
      (declared.finite scope).tests query) query

def decide (scope : heads.signature.lower.Operation)
    (query : DemandTest (heads.signature.lower.profile C) (heads.signature.lower.head scope).inputs.scope) :
    Decidable (Known declared symbols scope query) :=
  GuardCongruence.decide (declared.domains.templates C) heads.positions symbols.sorts symbols.arrows symbols.operations
    (fun op => (declared.finite op).guards) (fun op => (declared.finite op).all_listed)
    (testEq symbols scope) (declared.finite scope).tests query

theorem entails {scope : heads.signature.lower.Operation} {test}
    (checked : Known (C := C) declared symbols scope test) :
    DemandTest.Entails (declared.domains.templates C) (RawBoundary.Available (C := C) declared.domains scope) test :=
  GuardCongruence.entails (declared.domains.templates C) heads.positions symbols.sorts symbols.arrows symbols.operations
    (fun op => (declared.finite op).guards) (fun op => (declared.finite op).all_listed)
    (testEq symbols scope) (declared.finite scope).tests test
    (fun test located => ((declared.finite scope).mem_tests test).mp located) checked

/-- Every actual instantiated guard is decided by finite generated
    congruence saturation in the caller's original context. -/
def supplier (scope : heads.signature.lower.Operation) :
    RawBoundary.Supplier (registry := heads.registry) (heads.positions scope).names declared.domains
      (Known (C := C) declared symbols scope) where
  decideSort := symbols.sorts
  call op _ attempts :=
    match (heads.positions op).all (fun slot => (attempts slot).isSome) (fun _ => inferInstance) with
    | .isFalse _ => none
    | .isTrue operands =>
      let submitted := fun guard => ((declared.domains.context op).test C guard).substitutePositive
        (fun slot => ((attempts slot).get (operands slot)).code.lower C)
      match (declared.finite op).all (fun guard => Known (C := C) declared symbols scope (submitted guard))
          (fun guard => decide (C := C) declared symbols scope (submitted guard)) with
      | .isFalse _ => none
      | .isTrue allowed => some ⟨operands, allowed⟩

theorem supplier_complete (scope : heads.signature.lower.Operation) :
    RawBoundary.Supplier.Complete (heads.positions scope).names declared.domains (Known (C := C) declared symbols scope)
      (supplier (C := C) declared symbols scope) := by
  intro op raw attempts evidence
  obtain ⟨admitted⟩ := evidence
  dsimp only [supplier, RawBoundary.Supplier.call]
  cases (heads.positions op).all (fun slot => (attempts slot).isSome) (fun _ => inferInstance) with
  | isFalse missing => exact (missing admitted.operands).elim
  | isTrue operands =>
    let submitted := fun guard => ((declared.domains.context op).test C guard).substitutePositive
      (fun slot => ((attempts slot).get (operands slot)).code.lower C)
    change ∃ found, (match (declared.finite op).all (fun guard => Known (C := C) declared symbols scope (submitted guard))
        (fun guard => decide (C := C) declared symbols scope (submitted guard)) with
      | .isFalse _ => none
      | .isTrue verified => some (⟨operands, verified⟩ : RawBoundary.CallEvidence _ _ _ raw attempts)) = some found
    cases (declared.finite op).all (fun guard => Known (C := C) declared symbols scope (submitted guard))
        (fun guard => decide (C := C) declared symbols scope (submitted guard)) with
    | isFalse missing => exact (missing admitted.admitted).elim
    | isTrue good => exact ⟨_, rfl⟩

theorem raw_check_iff (scope : heads.signature.lower.Operation) (i : J.Obj) (d : Nat)
    (written : RawBoundary.Raw heads.registry (heads.signature.lower.head scope).inputs.scope) :
    (∃ read, RawBoundary.check (heads.positions scope).names declared.domains (Known (C := C) declared symbols scope)
        (supplier (C := C) declared symbols scope) written i d = some read) ↔
      ∃ code : Signature.Code heads.signature.lower (heads.signature.lower.head scope).inputs.scope i d,
        RawBoundary.Reads (heads.positions scope).names written code ∧
          code.Licensed declared.domains C (Known (C := C) declared symbols scope) :=
  RawBoundary.check_iff _ _ _ _ (supplier_complete (C := C) declared symbols scope) _ _ _

theorem licensed {op : heads.signature.lower.Operation} {i d}
    {code : Signature.Code heads.signature.lower (heads.signature.lower.head op).inputs.scope i d}
    (fitted : code.Licensed declared.domains C (Known (C := C) declared symbols op)) :
    code.Licensed declared.domains C (DemandTest.Entails (declared.domains.templates C)
      (RawBoundary.Available (C := C) declared.domains op)) := by
  induction fitted with
  | var name => exact .var name
  | restrict sub _ child => exact .restrict sub child
  | project arrow _ child => exact .project arrow child
  | apply invoked branches _ evidence children =>
    exact .apply invoked branches children (fun guard => entails declared symbols (evidence guard))

section Cell

variable {d : Nat} (written : RawBoundary.Identity heads.registry d)

structure Cell where
  operation : RawBoundary.Resolved heads.registry written.head written.tape
  dimension : (heads.signature.lower.head operation.val).cube = d + 1
  ends : ∀ side, RawBoundary.Checked (heads.positions operation.val).names declared.domains
    (Known (C := C) declared symbols operation.val) (written.endpoint side operation)
    (heads.signature.lower.head operation.val).sort d

def checkCell : Option (Cell (C := C) declared symbols written) :=
  match heads.registry.check written.head written.tape with
  | none => none
  | some op =>
    if rightDimension : (heads.signature.lower.head op.val).cube = d + 1 then do
      let verify := fun side => RawBoundary.check (heads.positions op.val).names declared.domains
        (Known (C := C) declared symbols op.val) (supplier (C := C) declared symbols op.val)
        (written.endpoint side op) (heads.signature.lower.head op.val).sort d
      let first ← verify false
      let next ← verify true
      return ⟨op, rightDimension, fun | false => first | true => next⟩
    else none

def Cell.lower {declared symbols} {written : RawBoundary.Identity heads.registry d} (read : Cell (C := C) declared symbols written) :
    Signature.IdentityConstructor heads.signature.lower read.operation.val d :=
  ⟨read.dimension, fun side => (read.ends side).code⟩

theorem checked_at (op : RawBoundary.Resolved heads.registry written.head written.tape)
    (selected : heads.registry.check written.head written.tape = some op)
    (dimension : (heads.signature.lower.head op.val).cube = d+1)
    (read : ∀ side, ∃ result, RawBoundary.check (heads.positions op.val).names declared.domains
      (Known (C := C) declared symbols op.val) (supplier (C := C) declared symbols op.val)
      (written.endpoint side op) (heads.signature.lower.head op.val).sort d = some result) :
    ∃ accepted, checkCell (C := C) declared symbols written = some accepted := by
  obtain ⟨first, firstRead⟩ := read false
  obtain ⟨next, nextRead⟩ := read true
  unfold checkCell
  rw [selected]
  dsimp only
  rw [dite_eq_left dimension, firstRead, nextRead]
  exact ⟨_, rfl⟩

end Cell
end Compiler

namespace Examples

open RawComputedDomains (Support Source)

private def nameSort : Names UnboundedProfile.sorts.Obj where
  read token := if token = 42 then some () else none
  denotes token _ := token = 42
  exact_read token sort := by cases sort; by_cases chosen : token = 42 <;> simp [chosen]

private def binders (cube : Nat) : Nat → DeclarationCompiler.Written.{0}
  | 0 => .result 42 cube
  | n+1 => .small 42 0 (binders cube n)

private def finite (cube : Nat) : (n : Nat) → FiniteDeclarations.FiniteBinders (binders cube n)
  | 0 => .result
  | n+1 => .small (finite cube n)

private def source : DeclarationCompiler.Table.{0} where
  count := 3
  name root := 7 + root.val
  declare root := binders (if root.val = 2 then 1 else 0) (root.val+1)

private def support (root : Fin source.count) : FiniteDeclarations.FiniteBinders (source.declare root) := finite _ _

private abbrev heads := (FiniteDeclarations.checkModule nameSort source support).get (by decide)
private abbrev Operation := heads.signature.lower.Operation

private def rootZero : Fin source.count := ⟨0, by decide⟩
private def rootOne : Fin source.count := ⟨1, by decide⟩
private def rootTwo : Fin source.count := ⟨2, by decide⟩

private theorem rootInstance (root : Fin source.count) : (heads.signature.lower.declare (ULift.up root)).Instance = PUnit := by
  have size : root.val < 3 := root.isLt
  have choices : root.val = 0 ∨ root.val = 1 ∨ root.val = 2 := by omega
  rcases choices with first | second | third
  · have same : root = rootZero := Fin.ext first
    subst root
    rfl
  · have same : root = rootOne := Fin.ext second
    subst root
    rfl
  · have same : root = rootTwo := Fin.ext third
    subst root
    rfl

private def order : Layout Operation where
  size := 3
  slot root := ⟨ULift.up root, cast (rootInstance root).symm PUnit.unit⟩
  number operation := operation.1.down
  slot_number operation := by
    rcases operation with ⟨⟨root⟩, tag⟩
    have equal : Subsingleton ((heads.signature.lower.declare (ULift.up root)).Instance) :=
      (rootInstance root).symm ▸ inferInstanceAs (Subsingleton PUnit)
    exact Sigma.ext rfl (heq_of_eq (equal.elim _ _))
  number_slot _ := rfl

private def symbols : Symbols heads.signature where
  sorts := show DecidableEq Unit from inferInstance
  arrows _ _ := show DecidableEq Unit from inferInstance
  operations := order.eq

private abbrev single : Arity UnboundedProfile.sorts := (.empty : Arity UnboundedProfile.sorts).small () 0
private abbrev pair : Arity UnboundedProfile.sorts := single.small () 0

private def firstContext : RawBoundary.RawContext heads.registry single := .extend .empty (fun _ => none)

private def guard {previous : Arity UnboundedProfile.sorts} (index : RawBoundary.Raw heads.registry previous.scope) :
    RawBoundary.RawIndex heads.registry previous () 0 :=
  ⟨(), 0, (), CubeSub.identity, index⟩

private def view {scope : DemandScope UnboundedProfile.sorts} (token : Nat) : RawBoundary.Raw heads.registry scope :=
  .project () () () (.restrict 0 0 CubeSub.identity (.var token))

private def f {scope : DemandScope UnboundedProfile.sorts} (operand : RawBoundary.Raw heads.registry scope) :
    RawBoundary.Raw heads.registry scope := .call 7 [] fun _ _ => operand

/-- The second constructor needs the second argument's view to equal
    f of its first argument. -/
private def pointContext : RawBoundary.RawContext heads.registry pair :=
  .extend firstContext (fun _ => some (guard (f (.var 0))))

private def identityContext : RawBoundary.RawContext heads.registry (pair.small () 0) :=
  .extend (.extend firstContext (fun _ => some (guard (.var 0)))) (fun _ => some (guard (f (.var 0))))

private def entries (operation : Operation) :
    (ctx : RawBoundary.RawContext heads.registry (heads.signature.lower.head operation).inputs) × Support ctx := by
  rcases operation with ⟨⟨root⟩, tag⟩
  have size : root.val < 3 := root.isLt
  by_cases first : root.val = 0
  · have same : root = rootZero := Fin.ext first
    subst root
    exact ⟨firstContext, .extend .empty Layout.unit⟩
  · by_cases second : root.val = 1
    · have same : root = rootOne := Fin.ext second
      subst root
      exact ⟨pointContext, .extend (.extend .empty Layout.unit) Layout.unit⟩
    · have same : root = rootTwo := Fin.ext (show root.val = 2 by omega)
      subst root
      exact ⟨identityContext, .extend (.extend (.extend .empty Layout.unit) Layout.unit) Layout.unit⟩

private def cell : RawBoundary.Identity heads.registry 0 where
  head := 9
  tape := []
  endpoint _ _ := .call 8 [] fun chosen slot =>
    if ((heads.positions chosen.val).number slot).val = 0 then view 1 else .var 2

private def program : Source (heads := heads) where
  contexts := ⟨fun operation => (entries operation).1⟩
  support operation := (entries operation).2
  laws := ⟨0, Fin.elim0, 1, fun _ => ⟨0, cell⟩⟩

private def scopedResult := RawComputedDomains.scopeSource (C := UnboundedProfile.chain) symbols program order
private abbrev declared := (scopedResult.get (by decide)).domains

theorem transitivity_rejects_the_original_endpoint :
    TransitiveGuards.checkCell (C := UnboundedProfile.chain) declared symbols cell = none := rfl

private def acceptedByCongruence := checkCell (C := UnboundedProfile.chain) declared symbols cell

private def caller : RawBoundary.Resolved heads.registry cell.head cell.tape :=
  (heads.registry.check cell.head cell.tape).get (by decide)
private def unary : RawBoundary.Resolved heads.registry 7 [] := (heads.registry.check 7 []).get (by decide)
private def callee : RawBoundary.Resolved heads.registry 8 [] := (heads.registry.check 8 []).get (by decide)

private abbrev Scope := (heads.signature.lower.head caller.val).inputs.scope
private abbrev Rows := heads.signature.lower.profile UnboundedProfile.chain
private abbrev Term := DemandTerm Rows Scope () 0
private abbrev Test := DemandTest Rows Scope
private abbrev Code := Signature.Code heads.signature.lower Scope () 0

private def xName : Scope.Variable := Sum.inl (Sum.inl (Sum.inr PUnit.unit))
private def yName : Scope.Variable := Sum.inl (Sum.inr PUnit.unit)
private def zName : Scope.Variable := Sum.inr PUnit.unit

private def codeX : Code := .var xName
private def codeY : Code := .var yName
private def codeZ : Code := .var zName

private def viewed (code : Code) : Code := .project () (.restrict CubeSub.identity code)

private def callArguments (code : Code) :
    ∀ slot : (heads.signature.lower.head unary.val).inputs.scope.Variable,
      Signature.Code heads.signature.lower Scope ((heads.signature.lower.head unary.val).inputs.scope.sort slot)
        ((heads.signature.lower.head unary.val).inputs.scope.cube slot) := by
  intro slot
  change Sum PEmpty PUnit at slot
  rcases slot with absent | point
  · exact PEmpty.elim absent
  · exact code

private def fCode (code : Code) : Code := .apply unary.val (callArguments code)

private def x : Term := codeX.lower UnboundedProfile.chain
private def viewY : Term := (viewed codeY).lower UnboundedProfile.chain
private def viewZ : Term := (viewed codeZ).lower UnboundedProfile.chain
private def fX : Term := (fCode codeX).lower UnboundedProfile.chain
private def fY : Term := (fCode (viewed codeY)).lower UnboundedProfile.chain

private def needed : Test := .equal viewZ fY
private def firstPremise : Test := .equal viewY x
private def secondPremise : Test := .equal viewZ fX
private def congruent : Test := .equal fX fY

private abbrev basis : List Test := (declared.finite caller.val).tests
private abbrev background := GuardCongruence.closure (testEq (C := UnboundedProfile.chain) symbols caller.val)
private abbrev terms := GuardCongruence.vocabulary heads.positions basis needed
private abbrev rules := GuardCongruence.Rules (declared.domains.templates UnboundedProfile.chain)
  heads.positions symbols.sorts symbols.arrows symbols.operations (fun op => (declared.finite op).guards)
  (fun op => (declared.finite op).all_listed) basis needed
private abbrev Derived := FiniteHornSaturation.Derives background basis rules

private theorem first_mem : firstPremise ∈ basis := by
  apply ((declared.finite caller.val).mem_tests firstPremise).mpr
  exact ⟨Sum.inl (Sum.inr ⟨PUnit.unit, rfl⟩), rfl⟩

private theorem second_mem : secondPremise ∈ basis := by
  apply ((declared.finite caller.val).mem_tests secondPremise).mpr
  refine ⟨Sum.inr ⟨PUnit.unit, rfl⟩, ?_⟩
  apply congrArg (DemandTest.equal viewZ)
  change DemandTerm.call (R := Rows) (scope := Scope) unary.val _ =
    DemandTerm.call (R := Rows) (scope := Scope) unary.val _
  apply congrArg (DemandTerm.call (R := Rows) (scope := Scope) unary.val)
  funext slot
  change Sum PEmpty PUnit at slot
  rcases slot with absent | named
  · exact absent.elim
  · cases named; rfl

private theorem listed_z : (DemandComparison.pack viewZ) ∈ terms := by
  unfold terms GuardCongruence.vocabulary
  exact List.mem_flatMap.mpr ⟨needed, List.mem_cons_self .., List.mem_append.mpr (Or.inl (List.mem_cons_self ..))⟩

private theorem listed_fy : (DemandComparison.pack fY) ∈ terms := by
  unfold terms GuardCongruence.vocabulary
  exact List.mem_flatMap.mpr ⟨needed, List.mem_cons_self .., List.mem_append.mpr (Or.inr (List.mem_cons_self ..))⟩

private theorem listed_fx : (DemandComparison.pack fX) ∈ terms := by
  unfold terms GuardCongruence.vocabulary
  exact List.mem_flatMap.mpr ⟨secondPremise, List.mem_cons_of_mem _ second_mem, List.mem_append.mpr (Or.inr (List.mem_cons_self ..))⟩

private theorem defined_fx : Derived (.defined fX) := by
  let rule : FiniteHornSaturation.Rule Test := ⟨[secondPremise], .defined fX⟩
  have listed : rule ∈ rules := GuardCongruence.right_rule_listed (declared.domains.templates UnboundedProfile.chain)
    heads.positions symbols.sorts symbols.arrows symbols.operations (fun op => (declared.finite op).guards)
    (fun op => (declared.finite op).all_listed) viewZ fX terms listed_z listed_fx
  apply FiniteHornSaturation.Derives.forward rule listed
  intro test fromRule
  have same : test = secondPremise := List.mem_singleton.mp fromRule
  subst test
  exact .original second_mem

private theorem reversed_first : Derived (.equal x viewY) := by
  apply FiniteHornSaturation.Derives.background [firstPremise]
  · intro premise found
    have same : premise = firstPremise := List.mem_singleton.mp found
    subst premise
    exact .original first_mem
  · exact .edge (Or.inr (List.mem_cons_self ..))

private def firstArgs := fun slot => (callArguments codeX slot).lower UnboundedProfile.chain
private def nextArgs := fun slot => (callArguments (viewed codeY) slot).lower UnboundedProfile.chain

private theorem lifted_equality : Derived congruent := by
  let rule : FiniteHornSaturation.Rule Test :=
    ⟨.defined fX :: List.ofFn (fun i =>
      .equal (firstArgs ((heads.positions unary.val).slot i)) (nextArgs ((heads.positions unary.val).slot i))), congruent⟩
  have listed : rule ∈ rules := GuardCongruence.call_rule_listed (declared.domains.templates UnboundedProfile.chain)
    heads.positions symbols.sorts symbols.arrows symbols.operations (fun op => (declared.finite op).guards)
    (fun op => (declared.finite op).all_listed) unary.val firstArgs nextArgs terms listed_fx listed_fy
  apply FiniteHornSaturation.Derives.forward rule listed
  intro premise fromRule
  change premise ∈ [.defined fX, .equal x viewY] at fromRule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at fromRule
  rcases fromRule with rfl | rfl
  · exact defined_fx
  · exact reversed_first

private theorem requires_congruence : Known (C := UnboundedProfile.chain) declared symbols caller.val needed := by
  apply FiniteHornSaturation.Derives.background [secondPremise, congruent]
  · intro test listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact .original second_mem
    · exact lifted_equality
  · exact FiniteGuardPaths.Path.trans (.edge (Or.inl (List.mem_cons_self ..)))
      (.edge (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

private def pairArguments : ∀ slot : (heads.signature.lower.head callee.val).inputs.scope.Variable,
    Signature.Code heads.signature.lower Scope ((heads.signature.lower.head callee.val).inputs.scope.sort slot)
      ((heads.signature.lower.head callee.val).inputs.scope.cube slot) := by
  intro slot
  change Sum (Sum PEmpty PUnit) PUnit at slot
  rcases slot with (bad | name) | name
  · exact PEmpty.elim bad
  · exact viewed codeY
  · exact codeZ

private def resultCode : Code := .apply callee.val pairArguments

private theorem result_reads (side : Bool) :
    RawBoundary.Reads (heads.positions caller.val).names (cell.endpoint side caller) resultCode := by
  apply RawBoundary.Reads.call callee pairArguments
  intro slot
  change Sum (Sum PEmpty PUnit) PUnit at slot
  rcases slot with (bad | name) | name
  · exact PEmpty.elim bad
  · cases name
    have subject : RawBoundary.Reads (registry := heads.registry) (heads.positions caller.val).names (.var 1) codeY :=
      .var 1 yName rfl
    exact .project () (.restrict CubeSub.identity subject)
  · cases name
    exact RawBoundary.Reads.var (names := (heads.positions caller.val).names) 2 zName rfl

private theorem computed_guard (tag : (declared.domains.context callee.val).Guard) :
    (((declared.domains.context callee.val).test UnboundedProfile.chain tag).substitutePositive
      (fun slot => (pairArguments slot).lower UnboundedProfile.chain)) = needed := by
  cases tag with
  | inl old =>
    cases old with
    | inl impossible => exact PEmpty.elim impossible
    | inr impossible => cases impossible.property
  | inr present =>
    rcases present with ⟨name, _⟩
    cases name
    apply congrArg (DemandTest.equal viewZ)
    change DemandTerm.call (R := Rows) (scope := Scope) unary.val _ =
      DemandTerm.call (R := Rows) (scope := Scope) unary.val _
    apply congrArg (DemandTerm.call (R := Rows) (scope := Scope) unary.val)
    funext slot
    change Sum PEmpty PUnit at slot
    rcases slot with impossible | name
    · exact impossible.elim
    · cases name; rfl

private theorem result_licensed : resultCode.Licensed declared.domains UnboundedProfile.chain
    (Known (C := UnboundedProfile.chain) declared symbols caller.val) := by
  apply Signature.Code.Licensed.apply
  · intro slot
    change Sum (Sum PEmpty PUnit) PUnit at slot
    rcases slot with (bad | name) | name
    · exact bad.elim
    · exact .project () (.restrict CubeSub.identity (.var yName))
    · exact .var zName
  · intro guard
    rw [computed_guard guard]
    exact requires_congruence

private theorem actualAcceptance : ∃ accepted, acceptedByCongruence = some accepted := by
  have given (side : Bool) : ∃ result,
      RawBoundary.check (heads.positions caller.val).names declared.domains (Known (C := UnboundedProfile.chain) declared symbols caller.val)
        (supplier (C := UnboundedProfile.chain) declared symbols caller.val) (cell.endpoint side caller) () 0 = some result :=
    (raw_check_iff (C := UnboundedProfile.chain) declared symbols caller.val () 0 (cell.endpoint side caller)).mpr
      ⟨resultCode, result_reads side, result_licensed⟩
  exact checked_at (C := UnboundedProfile.chain) declared symbols cell caller rfl rfl given

theorem congruence_accepts_the_original_endpoint : acceptedByCongruence.isSome := by
  obtain ⟨accepted, checked⟩ := actualAcceptance
  exact Option.isSome_of_eq_some checked

private noncomputable def accepted := Classical.choose actualAcceptance

private noncomputable def presentation : heads.signature.lower.Presentation where
  domains := declared.domains
  IndexLaw _ _ := PEmpty
  indexEquation := PEmpty.elim
  Identity := PUnit
  cell _ := accepted.operation.val
  dimension _ := 0
  identity _ := accepted.lower

private theorem consequent_typed : ConsequentLaws.Typed (C := UnboundedProfile.chain) presentation := by
  intro i d law
  cases law with
  | index impossible => exact PEmpty.elim impossible
  | endpoint _ side => exact licensed declared symbols (accepted.ends side).typed

theorem canonical_congruent_endpoint (base : Diagram UnboundedProfile.sorts) (side : Bool)
    (row : (presentation.model UnboundedProfile.chain base).Row accepted.operation.val) :
    let code := (accepted.ends side).code
    RawBoundary.Reads (heads.positions accepted.operation.val).names (cell.endpoint side accepted.operation) code ∧
      DemandTerm.Eval (presentation.model UnboundedProfile.chain base)
        (fun slot => (presentation.model UnboundedProfile.chain base).input row slot) (code.lower UnboundedProfile.chain)
        (Presheaf.restrict _ ((presentation.model UnboundedProfile.chain base).output row) (accepted.lower.face side)) := by
  refine ⟨(accepted.ends side).source, ?_⟩
  let law := Signature.Presentation.Law.endpoint (written := presentation) PUnit.unit side
  have evaluated := ConsequentLaws.canonical_computes presentation base consequent_typed law row
  exact (accepted.lower.observe_endpoint UnboundedProfile.chain side ((presentation.model UnboundedProfile.chain base).output row)) ▸ evaluated

end Examples

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.CongruentGuards
