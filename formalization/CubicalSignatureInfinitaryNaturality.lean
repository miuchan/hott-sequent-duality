import CubicalSignatureInfinitaryOperands

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

universe m v w x z

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {domains : Signature.Domains signature.lower}

namespace Signature.Code

variable {source middle final : DemandScope.{m,m,m} J}

/-- Simultaneous replacement through the entire possibly infinitary
    source expression is literal composition of its two operand tables. -/
theorem substitute_comp (first : Substitution signature.lower source middle)
    (next : Substitution signature.lower middle final) {i d} (code : Code signature.lower source i d) :
    (code.substitute first).substitute next = code.substitute (fun slot => (first slot).substitute next) := by
  induction code with
  | var slot => rfl
  | restrict sub child ih => exact congrArg (Code.restrict sub) ih
  | project arrow child ih => exact congrArg (Code.project arrow) ih
  | apply op children ih => exact congrArg (Code.apply op) (funext ih)

end Signature.Code

namespace InfinitaryOperands.Certificate

open ConstructorOperands

section ChangeModel

variable {Y Z : Diagram.{m,m,m} J}
  {firstRecords : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {nextRecords : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Z}
  {f : DiagramMap Y Z} (rows : DemandInterpretation.Map firstRecords nextRecords f)
  {FirstRaw : Type v} {FirstToken : Type w} {NextRaw : Type x} {NextToken : Type z}
  {firstHost : Host domains firstRecords FirstToken} {nextHost : Host domains nextRecords NextToken}
  {firstCompile : FirstRaw → Option FirstToken} {nextCompile : NextRaw → Option NextToken}
  {firstWritten : Call registry FirstRaw} {nextWritten : Call registry NextRaw}
  {firstHead : CheckedHead registry firstWritten} {nextHead : CheckedHead registry nextWritten}
  (cert : Certificate registry domains firstRecords firstHost firstCompile firstWritten firstHead)

/-- When source and target readings resolve the same operation, a
    constructor's entire checked input table moves along the model map. -/
def moveInputs (same : firstHead.val = nextHead.val) : Inputs Z nextHead.val :=
  same ▸ cert.inputs.map f

variable (same : firstHead.val = nextHead.val)
  (readsNext : ∀ slot, OperandJudgement registry domains nextRecords nextHost nextCompile nextWritten nextHead slot
    (cert.moveInputs (f := f) same slot))

include readsNext in
private theorem move_reads (slot : Slot nextHead.val) :
    reads registry domains nextRecords nextHost nextCompile nextWritten nextHead slot =
      some (cert.moveInputs (f := f) same slot) :=
  (reads_iff registry domains nextRecords nextHost nextCompile nextWritten nextHead slot _).mpr (readsNext slot)

include rows in
private theorem moved_guards :
    Kernel.GeneratedDomain domains nextRecords nextHead.val (cert.moveInputs (f := f) same) := by
  have moved {op} (eq : firstHead.val = op) :
      Kernel.GeneratedDomain domains nextRecords op (eq ▸ cert.inputs.map f) := by
    cases eq
    intro guard
    exact DemandTest.holds_map rows (cert.guards guard)
  exact moved same

/-- A moved certificate has every actual target operand checked. The
    generated guard proof is obtained from the row-preserving map,
    with no new assumption about deciding all guards. -/
def move : Certificate registry domains nextRecords nextHost nextCompile nextWritten nextHead := by
  let defined := fun slot => Option.isSome_of_eq_some (cert.move_reads same readsNext slot)
  have collects := (Pointwise.collect_iff _ defined (cert.moveInputs (f := f) same)).mpr
    (cert.move_reads same readsNext)
  exact ⟨defined, collects.symm ▸ cert.moved_guards rows same⟩

theorem move_inputs : (cert.move rows same readsNext).inputs = cert.moveInputs (f := f) same :=
  (Pointwise.collect_iff _ _ _).mpr (cert.move_reads same readsNext)

variable (firstFull : LedgerIteration.FullTarget firstRecords (domains.templates C))
  (nextFull : LedgerIteration.FullTarget nextRecords (domains.templates C))

include rows in
/-- The target checker may choose a different row from the image row.
    Functionality gives exact agreement of the two actual results. -/
theorem value_of_move_inputs
    (nextCert : Certificate registry domains nextRecords nextHost nextCompile nextWritten nextHead)
    (agrees : nextCert.inputs = cert.moveInputs (f := f) same) :
    nextCert.value nextFull =
      (same ▸ (f.component (signature.lower.head firstHead.val).sort).apply (cert.value firstFull) :
        (Z.carrier (signature.lower.head nextHead.val).sort).At (signature.lower.head nextHead.val).cube) := by
  let targetRow : nextRecords.Row nextHead.val := same ▸ rows.row (cert.row firstFull).val
  have input_eq {op} (eq : firstHead.val = op) : ∀ slot : Slot op,
      nextRecords.input (eq ▸ rows.row (cert.row firstFull).val) slot = (eq ▸ cert.inputs.map f) slot := by
    cases eq
    intro slot
    exact (rows.input (cert.row firstFull).val slot).trans
      (congrArg ((f.component _).apply) ((cert.row firstFull).property slot))
  have output_eq {op} (eq : firstHead.val = op) : nextRecords.output (eq ▸ rows.row (cert.row firstFull).val) =
      (eq ▸ (f.component (signature.lower.head firstHead.val).sort).apply (cert.value firstFull) :
        (Z.carrier (signature.lower.head op).sort).At (signature.lower.head op).cube) := by
    cases eq
    exact rows.output (cert.row firstFull).val
  exact (nextCert.value_of_row nextFull targetRow
    (fun slot => (input_eq same slot).trans (congrFun agrees.symm slot))).trans (output_eq same)

theorem move_value :
    (cert.move rows same readsNext).value nextFull =
      (same ▸ (f.component (signature.lower.head firstHead.val).sort).apply (cert.value firstFull) :
        (Z.carrier (signature.lower.head nextHead.val).sort).At (signature.lower.head nextHead.val).cube) :=
  cert.value_of_move_inputs rows same firstFull nextFull _ (cert.move_inputs rows same readsNext)

end ChangeModel

section ReplaceOperands

variable {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {Raw : Type v} {Token : Type w} {host : Host domains records Token}
  {compile : Raw → Option Token} {written : Call registry Raw} {head : CheckedHead registry written}
  (cert : Certificate registry domains records host compile written head)
  (full : LedgerIteration.FullTarget records (domains.templates C))
  {target : DemandScope.{m,m,m} J} {env : target.Env Y}
  (entries : Signature.Code.Substitution signature.lower (signature.lower.head head.val).inputs.scope target)
  (reads : ∀ slot, DemandTerm.Eval records env ((entries slot).lower C) (cert.inputs slot))

include full reads in
/-- The checked dependent guards survive simultaneous context replacement,
    allowing arbitrary restriction and projection in each written operand. -/
theorem replaced_guards :
    ∀ guard, (((domains.context head.val).test C guard).substitutePositive
      (fun slot => (entries slot).lower C)).Holds records env :=
  (Signature.Domains.argument_fibres_substitute_iff C domains records full.functional head.val entries reads).mp (cert.domain full)

include full reads in
/-- Every written expression in the checked constructor's scope retains
    exactly its evaluation under the checked simultaneous replacement. -/
theorem replaced_evaluation {i d} (code : Signature.Code signature.lower
    (signature.lower.head head.val).inputs.scope i d) (value : (Y.carrier i).At d) :
    DemandTerm.Eval records env ((code.substitute entries).lower C) value ↔
      DemandTerm.Eval records cert.inputs (code.lower C) value :=
  Signature.Code.substitution_evaluates_iff records full.functional entries code reads value

include reads in
/-- Evaluating the exact replacing expressions computes precisely the
    checked constructor value, including in an arbitrary target context. -/
theorem replaced_output (value : (Y.carrier (signature.lower.head head.val).sort).At (signature.lower.head head.val).cube) :
    DemandTerm.Eval records env ((Signature.Code.apply head.val entries).lower C) value ↔ value = cert.value full := by
  have evaluated := cert.evaluates full env entries reads
  exact ⟨fun evaluation => LedgerIteration.TargetEvaluation.unique records env full.functional _ evaluation evaluated,
    fun same => same.symm ▸ evaluated⟩

end ReplaceOperands

end InfinitaryOperands.Certificate
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
