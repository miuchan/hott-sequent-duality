import CubicalSignatureGuardReflection

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.VariableGuards

open BoundSides (CubeSub)
open ConstructorOperands HeadResolution
open FiniteDeclarations (Module LawTable)
open RawBoundary (LawReader)

universe m

section Compiler

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sortNames : Names J.Obj} {written : DeclarationCompiler.Table.{m}}
  (heads : Module sortNames written)

/-- The dependent argument declarations at the actual resolved
    constructors. Each guard names an earlier lexical slot. -/
structure GuardedDomains where
  telescope : ∀ op : heads.signature.lower.Operation, Telescope (heads.signature.lower.head op).inputs

namespace GuardedDomains

variable {heads} (declared : GuardedDomains heads)

def decode : Signature.Domains heads.signature.lower where
  context op := (declared.telescope op).decode

theorem typed : RawBoundary.DecodedTyping.DomainsTyped (C := C) declared.decode :=
  fun op => (declared.telescope op).typed (C := C) declared.decode

variable (sortEq : DecidableEq J.Obj) (arrowEq : ∀ a b, DecidableEq (J.Hom a b))

/-- A nested call uses the exact instantiated guards of its resolved
    operation. Each is reflected into the calling scope and searched
    among that scope's declared hypotheses. -/
def lawReader : LawReader (C := C) declared.decode heads.registry where
  variables op := (heads.positions op).names
  supplier scope :=
    { decideSort := sortEq
      call := fun op _ attempts =>
        match (heads.positions op).all (fun slot => (attempts slot).isSome) (fun _ => inferInstance) with
        | .isFalse _ => none
        | .isTrue operands =>
          let required := fun guard => ((declared.decode.context op).test C guard).substitutePositive
            (fun slot => ((attempts slot).get (operands slot)).code.lower C)
          match (declared.telescope op).all
              (fun guard => RawBoundary.Available (C := C) declared.decode scope (required guard))
              (fun guard => (declared.telescope scope).decidesAvailable arrowEq (required guard)) with
          | .isFalse _ => none
          | .isTrue checked => some ⟨operands, checked⟩ }

theorem lawReader_complete (scope : heads.signature.lower.Operation) :
    let reader := declared.lawReader (C := C) sortEq arrowEq
    RawBoundary.Supplier.Complete (reader.variables scope) declared.decode
      (RawBoundary.Available (C := C) declared.decode scope) (reader.supplier scope) := by
  dsimp only [lawReader]
  intro op raw attempts evidence
  obtain ⟨proof⟩ := evidence
  dsimp only [RawBoundary.Supplier.call]
  cases (heads.positions op).all (fun slot => (attempts slot).isSome) (fun _ => inferInstance) with
  | isFalse denied => exact (denied proof.operands).elim
  | isTrue operands =>
    let required := fun guard => ((declared.decode.context op).test C guard).substitutePositive
      (fun slot => ((attempts slot).get (operands slot)).code.lower C)
    change ∃ choice, (match (declared.telescope op).all
        (fun guard => RawBoundary.Available (C := C) declared.decode scope (required guard))
        (fun guard => (declared.telescope scope).decidesAvailable arrowEq (required guard)) with
      | .isFalse _ => none
      | .isTrue checks => some (⟨operands, checks⟩ : RawBoundary.CallEvidence _ _ _ raw attempts)) = some choice
    cases (declared.telescope op).all
        (fun guard => RawBoundary.Available (C := C) declared.decode scope (required guard))
        (fun guard => (declared.telescope scope).decidesAvailable arrowEq (required guard)) with
    | isFalse denied => exact (denied proof.admitted).elim
    | isTrue checks => exact ⟨_, rfl⟩

end GuardedDomains
end Compiler

namespace Examples

private def sortNames : Names UnboundedProfile.sorts.Obj where
  read token := if token = 42 then some () else none
  denotes token _ := token = 42
  exact_read token sort := by cases sort; by_cases chosen : token = 42 <;> simp [chosen]

private def source : DeclarationCompiler.Table.{0} where
  count := 2
  name root := 7 + root.val
  declare root := .small 42 0 (.small 42 0 (.result 42 root.val))

private def supported (root : Fin source.count) : FiniteDeclarations.FiniteBinders (source.declare root) :=
  .small (.small .result)

private def readHeads := FiniteDeclarations.checkModule sortNames source supported

private abbrev compiled := readHeads.get (by decide)

private abbrev prefixArity : Arity UnboundedProfile.sorts := (.empty : Arity UnboundedProfile.sorts).small () 0

private def earlier : Telescope prefixArity := .extend .empty Layout.unit (fun _ => none)

private def dependency : Dependency prefixArity.scope () 0 := ⟨.inr PUnit.unit, CubeSub.identity, ()⟩

/-- The point requires equality with the earlier argument. The cell
    can write the same premise, or omit it while leaving all heads and
    raw endpoint argument expressions the same. -/
private def declared (cellGuard : Bool) : GuardedDomains compiled where
  telescope op := by
    rcases op with ⟨⟨root⟩, instanceName⟩
    have bound : root.val < 2 := root.isLt
    let first : Fin source.count := ⟨0, by decide⟩
    let next : Fin source.count := ⟨1, by decide⟩
    by_cases zero : root.val = 0
    · have headEq : root = first := Fin.ext zero
      subst root
      exact .extend earlier Layout.unit (fun _ => some dependency)
    · have headEq : root = next := Fin.ext (show root.val = 1 by omega)
      subst root
      exact .extend earlier Layout.unit (fun _ => if cellGuard then some dependency else none)

private def sortsEq : DecidableEq UnboundedProfile.sorts.Obj := show DecidableEq Unit from inferInstance

private def arrowsEq : ∀ a b, DecidableEq (UnboundedProfile.sorts.Hom a b) :=
  fun _ _ => show DecidableEq Unit from inferInstance

private def identity : RawBoundary.Identity compiled.registry 0 where
  head := 8
  tape := []
  endpoint _ _ := .call 7 [] fun selected slot => .var ((compiled.positions selected.val).number slot).val

private def checked (cellGuard : Bool) :=
  identity.check (declared cellGuard).decode
    ((declared cellGuard).lawReader (C := UnboundedProfile.chain) sortsEq arrowsEq)

theorem matching_guard_accepts : (checked true).isSome := by decide

theorem missing_guard_rejects : checked false = none := rfl

private def written : RawBoundary.Presentation compiled.registry where
  IndexLaw _ _ := PEmpty
  index := PEmpty.elim
  Cell := PUnit
  dimension _ := 0
  boundary _ := identity

private def accepted : written.Certified (declared true).decode
    ((declared true).lawReader (C := UnboundedProfile.chain) sortsEq arrowsEq) :=
  ⟨fun law => PEmpty.elim law, fun _ => (checked true).get matching_guard_accepts⟩

theorem canonical_guarded_endpoint (seed : Diagram UnboundedProfile.sorts) (side : Bool)
    (row : (accepted.lower.model UnboundedProfile.chain seed).Row (accepted.lower.cell PUnit.unit)) :
    let cell := accepted.cells PUnit.unit
    let code := (cell.endpoints side).code
    RawBoundary.Reads (((declared true).lawReader (C := UnboundedProfile.chain) sortsEq arrowsEq).variables cell.operation.val)
      (identity.endpoint side cell.operation) code ∧
    DemandTerm.Eval (accepted.lower.model UnboundedProfile.chain seed)
      (fun slot => (accepted.lower.model UnboundedProfile.chain seed).input row slot)
      (code.lower UnboundedProfile.chain)
      (Presheaf.restrict _ ((accepted.lower.model UnboundedProfile.chain seed).output row) (cell.lower.face side)) :=
  accepted.canonical_written_endpoint seed PUnit.unit side row

end Examples

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.VariableGuards
