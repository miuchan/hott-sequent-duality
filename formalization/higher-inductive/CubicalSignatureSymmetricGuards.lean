import CubicalSignatureConsequentLaws

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.SymmetricGuards

open ConstructorOperands HeadResolution
open ComputedGuards (SignatureDomains Symbols)
open FiniteDeclarations (Module)
open BoundSides (CubeSub)

universe m

section Compiler

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sortNames : Names J.Obj} {sourceTable : DeclarationCompiler.Table.{m}}
  {heads : Module sortNames sourceTable} (declared : SignatureDomains heads)
  (symbols : Symbols heads.signature)

abbrev Known (op : heads.signature.lower.Operation) :=
  DemandTest.FromSymmetric (RawBoundary.Available (C := C) declared.domains op)

private def decideKnown (scope : heads.signature.lower.Operation) :
    ∀ test, Decidable (Known (C := C) declared scope test) :=
  DemandTest.decideSymmetric _ (ComputedGuards.available symbols (declared.finite scope))

/-- Finite source assumptions can be used in either orientation. Every
    constructor still checks all its actual instantiated guard tests. -/
def supplier (scope : heads.signature.lower.Operation) :
    RawBoundary.Supplier (registry := heads.registry) (heads.positions scope).names declared.domains (Known (C := C) declared scope) where
  decideSort := symbols.sorts
  call op _ attempts :=
    match (heads.positions op).all (fun slot => (attempts slot).isSome) (fun _ => inferInstance) with
    | .isFalse _ => none
    | .isTrue operands =>
      let required := fun guard => ((declared.domains.context op).test C guard).substitutePositive
        (fun slot => ((attempts slot).get (operands slot)).code.lower C)
      match (declared.finite op).all (fun guard => Known (C := C) declared scope (required guard))
          (fun guard => decideKnown declared symbols scope (required guard)) with
      | .isFalse _ => none
      | .isTrue checked => some ⟨operands, checked⟩

theorem supplier_complete (scope : heads.signature.lower.Operation) :
    RawBoundary.Supplier.Complete (heads.positions scope).names declared.domains (Known (C := C) declared scope)
      (supplier (C := C) declared symbols scope) := by
  intro op raw attempts evidence
  obtain ⟨admitted⟩ := evidence
  dsimp only [supplier, RawBoundary.Supplier.call]
  cases (heads.positions op).all (fun slot => (attempts slot).isSome) (fun _ => inferInstance) with
  | isFalse missing => exact (missing admitted.operands).elim
  | isTrue defined =>
    let required := fun guard => ((declared.domains.context op).test C guard).substitutePositive
      (fun slot => ((attempts slot).get (defined slot)).code.lower C)
    change ∃ found, (match (declared.finite op).all (fun guard => Known (C := C) declared scope (required guard))
        (fun guard => decideKnown declared symbols scope (required guard)) with
      | .isFalse _ => none
      | .isTrue checks => some (⟨defined, checks⟩ : RawBoundary.CallEvidence _ _ _ raw attempts)) = some found
    cases (declared.finite op).all (fun guard => Known (C := C) declared scope (required guard))
        (fun guard => decideKnown declared symbols scope (required guard)) with
    | isFalse failed => exact (failed admitted.admitted).elim
    | isTrue good => exact ⟨_, rfl⟩

theorem raw_check_iff (scope : heads.signature.lower.Operation) (i : J.Obj) (d : Nat)
    (written : RawBoundary.Raw heads.registry (heads.signature.lower.head scope).inputs.scope) :
    (∃ read, RawBoundary.check (heads.positions scope).names declared.domains (Known (C := C) declared scope)
        (supplier (C := C) declared symbols scope) written i d = some read) ↔
      ∃ code : Signature.Code heads.signature.lower (heads.signature.lower.head scope).inputs.scope i d,
        RawBoundary.Reads (heads.positions scope).names written code ∧
          code.Licensed declared.domains C (Known (C := C) declared scope) :=
  RawBoundary.check_iff _ _ _ _ (supplier_complete (C := C) declared symbols scope) _ _ _

private theorem widen {scope : DemandScope.{m,m,m} J} {i d}
    {code : Signature.Code heads.signature.lower scope i d}
    {first next : DemandTest (heads.signature.lower.profile C) scope → Prop}
    (licensed : code.Licensed declared.domains C first) (includes : ∀ test, first test → next test) :
    code.Licensed declared.domains C next := by
  induction licensed with
  | var name => exact .var name
  | restrict sub _ child => exact .restrict sub child
  | project arrow _ child => exact .project arrow child
  | apply op branches _ guarded children => exact .apply op branches children (fun guard => includes _ (guarded guard))

/-- Every accepted symmetric-premise source judgement can be used in
    the full semantic entailment system for original written laws. -/
theorem licensed {op : heads.signature.lower.Operation} {i d}
    {code : Signature.Code heads.signature.lower (heads.signature.lower.head op).inputs.scope i d}
    (fitted : code.Licensed declared.domains C (Known (C := C) declared op)) :
    code.Licensed declared.domains C (DemandTest.Entails (declared.domains.templates C)
      (RawBoundary.Available (C := C) declared.domains op)) :=
  widen declared fitted (fun _ proof => proof.entails)

section Cell

variable {d : Nat} (written : RawBoundary.Identity heads.registry d)

structure Cell where
  operation : RawBoundary.Resolved heads.registry written.head written.tape
  dimension : (heads.signature.lower.head operation.val).cube = d + 1
  ends : ∀ side, RawBoundary.Checked (heads.positions operation.val).names declared.domains (Known (C := C) declared operation.val)
    (written.endpoint side operation) (heads.signature.lower.head operation.val).sort d

def checkCell : Option (Cell (C := C) declared written) :=
  match heads.registry.check written.head written.tape with
  | none => none
  | some picked =>
    if sized : (heads.signature.lower.head picked.val).cube = d + 1 then do
      let lower ← RawBoundary.check (heads.positions picked.val).names declared.domains (Known (C := C) declared picked.val)
        (supplier (C := C) declared symbols picked.val) (written.endpoint false picked) (heads.signature.lower.head picked.val).sort d
      let upper ← RawBoundary.check (heads.positions picked.val).names declared.domains (Known (C := C) declared picked.val)
        (supplier (C := C) declared symbols picked.val) (written.endpoint true picked) (heads.signature.lower.head picked.val).sort d
      return ⟨picked, sized, fun | false => lower | true => upper⟩
    else none

namespace Cell

variable {declared written} (cell : Cell (C := C) declared written)

def lower : Signature.IdentityConstructor heads.signature.lower cell.operation.val d :=
  ⟨cell.dimension, fun side => (cell.ends side).code⟩

end Cell
end Cell
end Compiler

namespace Examples

private def names : Names UnboundedProfile.sorts.Obj where
  read token := if token = 42 then some () else none
  denotes token _ := token = 42
  exact_read token sort := by cases sort; by_cases chosen : token = 42 <;> simp [chosen]

private def source : DeclarationCompiler.Table.{0} where
  count := 2
  name root := 7 + root.val
  declare root := .small 42 0 (.small 42 0 (.result 42 root.val))

private def finite (root : Fin source.count) : FiniteDeclarations.FiniteBinders (source.declare root) :=
  .small (.small .result)

private abbrev compiled := (FiniteDeclarations.checkModule names source finite).get (by decide)
private abbrev Operation := compiled.signature.lower.Operation

private def zeroRoot : Fin source.count := ⟨0, by decide⟩
private def oneRoot : Fin source.count := ⟨1, by decide⟩

private theorem instance_eq (root : Fin source.count) :
    (compiled.signature.lower.declare (ULift.up root)).Instance = PUnit := by
  have bound : root.val < 2 := root.isLt
  by_cases first : root.val = 0
  · have same : root = zeroRoot := Fin.ext first
    subst root
    rfl
  · have same : root = oneRoot := Fin.ext (show root.val = 1 by omega)
    subst root
    rfl

private def operations : Layout Operation where
  size := 2
  slot root := ⟨ULift.up root, cast (instance_eq root).symm PUnit.unit⟩
  number op := op.1.down
  slot_number op := by
    rcases op with ⟨⟨root⟩, tag⟩
    have single : Subsingleton ((compiled.signature.lower.declare (ULift.up root)).Instance) :=
      (instance_eq root).symm ▸ inferInstanceAs (Subsingleton PUnit)
    exact Sigma.ext rfl (heq_of_eq (single.elim _ _))
  number_slot _ := rfl

private def decisions : Symbols compiled.signature where
  sorts := show DecidableEq Unit from inferInstance
  arrows _ _ := show DecidableEq Unit from inferInstance
  operations := operations.eq

private abbrev earlier : Arity UnboundedProfile.sorts := (.empty : Arity UnboundedProfile.sorts).small () 0
private def firstContext : Signature.Context compiled.signature.lower earlier := .extend .empty (fun _ => none)

private def index : Signature.IndexAt compiled.signature.lower earlier.scope () 0 where
  parent := ()
  indexCube := 0
  restrict := CubeSub.identity
  project := ()
  expected := by
    let reference : Signature.Code compiled.signature.lower earlier.scope () 0 :=
      Signature.Code.var (scope := earlier.scope) (Sum.inr PUnit.unit)
    exact .project () (.restrict CubeSub.identity reference)

private def twoArguments : Signature.Context compiled.signature.lower (earlier.small () 0) :=
  .extend firstContext (fun _ => some index)

private def context (op : Operation) :
    (ctx : Signature.Context compiled.signature.lower (compiled.signature.lower.head op).inputs) × ComputedGuards.Support ctx := by
  rcases op with ⟨⟨root⟩, tag⟩
  have bound : root.val < 2 := root.isLt
  by_cases first : root.val = 0
  · have same : root = zeroRoot := Fin.ext first
    subst root
    exact ⟨twoArguments, .extend (.extend .empty Layout.unit) Layout.unit⟩
  · have same : root = oneRoot := Fin.ext (show root.val = 1 by omega)
    subst root
    exact ⟨twoArguments, .extend (.extend .empty Layout.unit) Layout.unit⟩

private def declared : SignatureDomains compiled where
  domains := ⟨fun op => (context op).1⟩
  finite op := (context op).2

/-- Both constructor domains compare their projected second argument
    with their projected first argument. The endpoint swaps the inputs,
    so it requires exactly the reverse of the caller's written guard. -/
private def cell : RawBoundary.Identity compiled.registry 0 where
  head := 8
  tape := []
  endpoint _ _ := .call 7 [] fun selected slot =>
    .var (if ((compiled.positions selected.val).number slot).val = 0 then 1 else 0)

private def sym := checkCell (C := UnboundedProfile.chain) declared decisions cell

theorem symmetry_accepts : sym.isSome := by decide

theorem literal_premise_rejects :
    cell.check declared.domains (ComputedGuards.lawReader (C := UnboundedProfile.chain) declared decisions) = none :=
  rfl

private abbrev accepted := sym.get symmetry_accepts

private def presentation : compiled.signature.lower.Presentation where
  domains := declared.domains
  IndexLaw _ _ := PEmpty
  indexEquation := PEmpty.elim
  Identity := PUnit
  cell _ := accepted.operation.val
  dimension _ := 0
  identity _ := accepted.lower

theorem consequent_typed : ConsequentLaws.Typed (C := UnboundedProfile.chain) presentation := by
  intro i d law
  cases law with
  | index impossible => exact PEmpty.elim impossible
  | endpoint _ side => exact licensed declared (accepted.ends side).typed

theorem canonical_swapped_endpoint (base : Diagram UnboundedProfile.sorts) (side : Bool)
    (row : (presentation.model UnboundedProfile.chain base).Row accepted.operation.val) :
    let code := (accepted.ends side).code
    RawBoundary.Reads (compiled.positions accepted.operation.val).names (cell.endpoint side accepted.operation) code ∧
      DemandTerm.Eval (presentation.model UnboundedProfile.chain base)
        (fun slot => (presentation.model UnboundedProfile.chain base).input row slot) (code.lower UnboundedProfile.chain)
        (Presheaf.restrict _ ((presentation.model UnboundedProfile.chain base).output row) (accepted.lower.face side)) := by
  refine ⟨(accepted.ends side).source, ?_⟩
  let law := Signature.Presentation.Law.endpoint (written := presentation) PUnit.unit side
  have computed := ConsequentLaws.canonical_computes presentation base consequent_typed law row
  exact (accepted.lower.observe_endpoint UnboundedProfile.chain side ((presentation.model UnboundedProfile.chain base).output row)) ▸ computed

end Examples

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.SymmetricGuards
