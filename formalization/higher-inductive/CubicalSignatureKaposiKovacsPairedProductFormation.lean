import CubicalSignatureKaposiKovacsOrderedOperandReplay
import CubicalSignatureKaposiKovacsComputedProductLiteralReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsPairedProductFormation

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureExternalProducts (Product)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveSignatureReplay (CodeReplay)
open SignatureKaposiKovacsComputedProductReplay (ProductAlong)
open SignatureKaposiKovacsComputedProductLiteralReplay (formation_code literal_formation)
open SignatureKaposiKovacsPairedProductTails (TailChart Replays)
open SignatureKaposiKovacsOrderedOperandReplay (operandSources ShadowReplay selected_code)
open SignatureLexicalRecheckAssembly (ReadAgrees)

universe u

noncomputable section

variable {old next : Scope.{u}}

abbrev FormationReplay (source target : Host.{u}) (move : ScopeChange old next) (written shifted : RawTerm) : Prop :=
  ReadAgrees (fun first after : Host.ProductReading _ =>
    ∃ chart : ProductAlong move.rename.change first.product after.product, TailChart chart first.tail after.tail)
    (RawTerm.readProductFormation source old written) (RawTerm.readProductFormation target next shifted)

/-- Only actual computed bodies and their recorded positive operands
    require a compatibility law in addition to the ordinary code read. -/
def OperandReads (source target : Host.{u}) (Admits : ∀ {next old : Context.{u}}, Map next old → Prop) : Prop :=
  ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base →
    ∀ body : RawTerm, RawTerm.readProductFormation source old body = none →
    ∀ {code : Term old.total russellUniverse.{u}} {newCode : Term next.total russellUniverse.{u}},
      RawTerm.code source old body = some code →
      RawTerm.code target next (term move.rename.index body) = some newCode →
      (∀ candidate ∈ operandSources body, Replays source target move candidate (term move.rename.index candidate)) ∧
        ShadowReplay source target move body code.name newCode.name

theorem no_new_literal {source target : Host.{u}} (move : ScopeChange old next) {body : RawTerm}
    {code : Term old.total russellUniverse.{u}} (checked : RawTerm.code source old body = some code)
    (noneLiteral : RawTerm.readProductFormation source old body = none) :
    RawTerm.readProductFormation target next (term move.rename.index body) = none := by
  cases body with
  | infinitaryProduct token body =>
    obtain ⟨_, read, _⟩ := literal_formation checked
    rw [noneLiteral] at read
    cases read
  | _ => rfl

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (kernel : Kernel source target Admits) (codes : CodeReplay source target Admits) (operands : OperandReads source target Admits)

include kernel codes operands in
/-- Recheck the actual selected external product and its complete tail.
    A literal child follows the structural induction. A computed child
    uses its actual ordered native operand search. If the original body
    stopped, a newly discovered target tail imposes no source cut. -/
theorem formation_rechecks (written : RawTerm) :
    ∀ {old next : Scope.{u}} (move : ScopeChange old next), Admits move.base →
      FormationReplay source target move written (term move.rename.index written) := by
  induction written with
  | infinitaryProduct token body ih =>
    intro old next move admitted first read
    rw [RawTerm.readProductFormation] at read
    obtain ⟨domain, domainAt, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨code, codeAt, rfl⟩ := Option.map_eq_some_iff.mp read
    let opened := move.underExternal domain
    have openedAdmitted : Admits opened.base := kernel.underExternal admitted domainAt
    obtain ⟨newCode, newCodeAt, named⟩ := codes opened openedAdmitted body codeAt
    let original : Product old.total := ⟨domain.reindex old.parameters, code⟩
    let shifted : Product next.total := ⟨(move.nextExternal domain).reindex next.parameters, newCode⟩
    let chart : ProductAlong move.rename.change original shifted := ⟨move.domain_eq domain, named⟩
    let oldLiteral := RawTerm.readProductFormation source (old.underExternal domain) body
    let newLiteral := RawTerm.readProductFormation target (next.underExternal (move.nextExternal domain)) (term move.rename.index body)
    let oldOperand := fun _ : Unit => RawTerm.readCodeProductOperand source (old.underExternal domain) code.name body
    let newOperand := fun _ : Unit =>
      RawTerm.readCodeProductOperand target (next.underExternal (move.nextExternal domain)) newCode.name (term move.rename.index body)
    let oldTail := Host.ProductTail.ofCheckedBody original (bodyScope := old.underExternal domain) rfl oldLiteral oldOperand
    let newTail := Host.ProductTail.ofCheckedBody shifted (bodyScope := next.underExternal (move.nextExternal domain)) rfl newLiteral newOperand
    have accepted : RawTerm.readProductFormation target next (term move.rename.index (.infinitaryProduct token body)) =
        some ⟨shifted, newTail⟩ :=
      RawTerm.readProductFormation_replays target next (kernel.domains admitted domainAt) newCodeAt
    refine ⟨⟨shifted, newTail⟩, accepted, chart, ?_⟩
    change TailChart chart oldTail newTail
    cases literalAt : oldLiteral with
    | some child =>
      obtain ⟨newChild, childAt, bodyChart, follows⟩ := ih opened openedAdmitted child literalAt
      have oldName : child.product.form.name = original.body.name :=
        congrArg Term.name (Option.some.inj ((formation_code literalAt).symm.trans codeAt))
      have newName : newChild.product.form.name = shifted.body.name :=
        congrArg Term.name (Option.some.inj ((formation_code childAt).symm.trans newCodeAt))
      have oldTailAt : oldTail = .next child.product oldName child.tail := by
        unfold oldTail
        rw [literalAt]
        exact Host.ProductTail.ofBody_replays original child oldName
      have newTailAt : newTail = .next newChild.product newName newChild.tail := by
        unfold newTail
        rw [show newLiteral = some newChild from childAt]
        exact Host.ProductTail.ofBody_replays shifted newChild newName
      rw [oldTailAt, newTailAt]
      exact .next bodyChart follows
    | none =>
      have noNew : newLiteral = none := no_new_literal opened codeAt literalAt
      cases operandAt : oldOperand () with
      | none =>
        have stopped : oldTail = .last := by
          dsimp only [oldTail, Host.ProductTail.ofCheckedBody]
          rw [literalAt, operandAt]
        rw [stopped]
        exact .stopped chart newTail
      | some prior =>
        obtain ⟨candidates, overlaps⟩ := operands opened openedAdmitted body literalAt codeAt newCodeAt
        obtain ⟨selected, selectedAt, head, follows⟩ :=
          SignatureKaposiKovacsOrderedOperandReplay.rechecks source target opened body code.name newCode.name
            named candidates overlaps prior operandAt
        have originalName := selected_code operandAt
        have shiftedName := selected_code selectedAt
        have oldTailAt : oldTail = .transported prior.head.product prior.head.substitution originalName prior.tail := by
          unfold oldTail
          rw [literalAt]
          exact Host.ProductTail.ofCheckedBody_replays original (bodyScope := old.underExternal domain)
            rfl oldOperand prior operandAt originalName
        have newTailAt : newTail = .transported selected.head.product selected.head.substitution shiftedName selected.tail := by
          unfold newTail
          rw [noNew]
          exact Host.ProductTail.ofCheckedBody_replays shifted (bodyScope := next.underExternal (move.nextExternal domain))
            rfl newOperand selected selectedAt shiftedName
        rw [oldTailAt, newTailAt]
        exact .transported head.historical head.substitution head.product follows
  | _ =>
    intro old next move admitted first read
    cases read

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsPairedProductFormation
