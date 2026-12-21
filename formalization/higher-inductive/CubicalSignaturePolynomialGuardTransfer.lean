import CubicalSignatureNestedPolynomialCalls
import CubicalSignatureRawBoundary

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RawBoundary

open HeadResolution

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : Registry signature}
  {scope : DemandScope.{m,m,m} J} {names : Names scope.Variable}

/-- Printing uses an actual readable token for each used scope variable
    and a real registered head and external tape for each operation. -/
structure Writer (registry : Registry signature) (names : Names scope.Variable) where
  variableToken : scope.Variable → Nat
  variableRead : ∀ position, names.denotes (variableToken position) position
  head : ∀ (_ : signature.lower.Operation), Nat × List Nat
  headRead : ∀ op, registry.resolves (head op).1 (head op).2 (signature.decode op)

namespace Writer

variable (writer : Writer registry names)

private theorem same_resolved {head : Nat} {tape : List Nat}
    (first next : Resolved registry head tape) : first.val = next.val := by
  have firstRead := (registry.lookup_iff head tape _).mpr first.property
  have nextRead := (registry.lookup_iff head tape _).mpr next.property
  have aligned := congrArg signature.encode (Option.some.inj (firstRead.symm.trans nextRead))
  exact (signature.encode_decode first.val).symm.trans (aligned.trans (signature.encode_decode next.val))

def selected (op : signature.lower.Operation) :
    Resolved registry (writer.head op).1 (writer.head op).2 := ⟨op, writer.headRead op⟩

/-- Re-emit the entire intrinsic tree. The type of an emitted child is
    the original slot type, transported through deterministic lookup. -/
def write : ∀ {i d}, Signature.Code signature.lower scope i d → Raw registry scope
  | _, _, .var position => .var (writer.variableToken position)
  | _, _, .restrict sub earlier => .restrict _ _ sub (write earlier)
  | _, _, .project arrow earlier => .project _ _ arrow (write earlier)
  | _, _, .apply op children =>
    .call (writer.head op).1 (writer.head op).2 fun actual slot =>
      write (children (cast (congrArg (InfinitaryOperands.Slot (signature := signature)) (same_resolved actual (writer.selected op))) slot))

theorem reads : ∀ {i d} (code : Signature.Code signature.lower scope i d), Reads names (writer.write code) code
  | _, _, .var name => .var (writer.variableToken name) name (writer.variableRead name)
  | _, _, .restrict sub earlier => .restrict sub (reads earlier)
  | _, _, .project arrow earlier => .project arrow (reads earlier)
  | _, _, .apply op children =>
    .call (writer.selected op) children (fun slot => reads (children slot))

end Writer

variable {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (env : scope.Env Y) (full : LedgerIteration.FullTarget records (domains.templates C))

include full in
/-- Actual evaluation implies the original guard-compiler judgement.
    At a constructor row every declared guard is pulled into the
    surrounding scope along evaluation of the entire child table. -/
theorem licenses_evaluated : ∀ {i d} (code : Signature.Code signature.lower scope i d)
    {value : (Y.carrier i).At d}, DemandTerm.Eval records env (code.lower C) value →
      code.Licensed domains C (fun test => test.Holds records env)
  | _, _, .var name, _, _ => .var name
  | _, _, .restrict sub prior, _, evaluated => by
    obtain ⟨value, earlier, _⟩ := LedgerIteration.TargetEvaluation.inspect records env evaluated
    exact .restrict sub (licenses_evaluated prior earlier)
  | _, _, .project arrow prior, _, evaluated => by
    obtain ⟨value, earlier, _⟩ := LedgerIteration.TargetEvaluation.inspect records env evaluated
    exact .project arrow (licenses_evaluated prior earlier)
  | _, _, .apply op children, _, evaluated => by
    obtain ⟨row, each, _⟩ := LedgerIteration.TargetEvaluation.inspect records env evaluated
    refine .apply op children (fun slot => licenses_evaluated (children slot) (each slot)) ?_
    intro guard
    exact (DemandTest.holds_substitutePositive_iff (fun slot => (children slot).lower C)
      each full.functional ((domains.context op).test C guard)).mpr (full.reverse row guard)

namespace Writer

variable (writer : Writer registry names)

/-- Turn inferred evaluation into a certificate in the actual full
    boundary compiler. The result retains the exact input code. -/
def certify {i d} (code : Signature.Code signature.lower scope i d)
    {value : (Y.carrier i).At d} (evaluated : DemandTerm.Eval records env (code.lower C) value) :
    Checked names domains (fun test => test.Holds records env) (writer.write code) i d :=
  ⟨code, writer.reads code, licenses_evaluated env full code evaluated⟩

variable {outer : DemandScope.{m,m,m} J} {outerNames : Names outer.Variable}
  (targetWriter : Writer registry outerNames) (target : outer.Env Y)
  (replace : Signature.Code.Substitution signature.lower scope outer)
  (reads : ∀ slot, DemandTerm.Eval records target ((replace slot).lower C) (env slot))

/-- Certificates are also available after arbitrary typed simultaneous
    replacement of the surrounding lexical variables. -/
def certifySubstitute {i d} (code : Signature.Code signature.lower scope i d)
    {value : (Y.carrier i).At d} (evaluated : DemandTerm.Eval records env (code.lower C) value) :
    Checked outerNames domains (fun test => test.Holds records target)
      (targetWriter.write (code.substitute replace)) i d :=
  targetWriter.certify target full (code.substitute replace)
    ((Signature.Code.substitution_evaluates_iff records full.functional replace code reads value).mpr evaluated)

theorem checked_code {i d} (code : Signature.Code signature.lower scope i d)
    {value : (Y.carrier i).At d} (evaluated : DemandTerm.Eval records env (code.lower C) value) :
    (writer.certify env full code evaluated).code = code :=
  rfl

include full in
/-- A supplier covering the compiled premises rechecks the emitted raw
    tree with its exact original intrinsic code. -/
theorem rechecks {i d} (code : Signature.Code signature.lower scope i d)
    {value : (Y.carrier i).At d} (evaluated : DemandTerm.Eval records env (code.lower C) value)
    (supplier : Supplier (registry := registry) names domains (fun test => test.Holds records env))
    (complete : supplier.Complete) :
    ∃ checked, check names domains (fun test => test.Holds records env) supplier (writer.write code) i d =
      some checked ∧ checked.code = code :=
  check_of_reads names domains (fun test => test.Holds records env) supplier complete
    (writer.reads code) (licenses_evaluated env full code evaluated)

end Writer
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RawBoundary

namespace NatCubical.Glue.Sections.SignatureNestedPolynomialCalls

open PrincipalMatching PrincipalMatching.DecodedConstructors
open SignatureVaryingInfinitary (naturalDiagram)

universe m

variable {J : SortCategory.{0,0}} {S : DirectedStages.{0}} {C : DiagramChain.{0,0,0,0} S J}
  {signature : InterleavedSignature J} {domains : Signature.Domains signature.lower}
  {records : DemandInterpretation.{0,0,0,0,0,0,0,0,0} (signature.lower.profile C) (naturalDiagram J)}
  {registry : HeadResolution.Registry signature}
  (sort : J.Obj) (profiles : ∀ op, Profile sort (domains := domains) op)
  (model : Model sort profiles records)
  {scope : DemandScope J} {names : HeadResolution.Names scope.Variable}
  (writer : RawBoundary.Writer registry names) (env : scope.Env (naturalDiagram J))
  (full : LedgerIteration.FullTarget records (domains.templates C))

namespace Source.Checked

variable {depth : Nat} {source : Source sort profiles depth} (accepted : Checked sort profiles model env source)

def toBoundary (values : Fin depth → Nat) :
    RawBoundary.Checked names domains (fun test => test.Holds records env)
      (writer.write (source.lower sort profiles model values)) sort 0 :=
  writer.certify env full _ (accepted.evaluates values)

theorem boundary_evaluates (values : Fin depth → Nat) :
    DemandTerm.Eval records env ((accepted.toBoundary sort profiles model writer env full values).code.lower C)
      (accepted.symbol.evaluate values) :=
  accepted.evaluates values

theorem boundary_exact (values : Fin depth → Nat) (value : Nat) :
    DemandTerm.Eval records env ((accepted.toBoundary sort profiles model writer env full values).code.lower C) value ↔
      value = accepted.symbol.evaluate values :=
  Source.result_iff sort profiles model env full accepted values value

variable {target : DemandScope J} {targetNames : HeadResolution.Names target.Variable}
  (targetWriter : RawBoundary.Writer registry targetNames) (targetEnv : target.Env (naturalDiagram J))
  (replacement : Signature.Code.Substitution signature.lower scope target)
  (actual : ∀ slot, DemandTerm.Eval records targetEnv ((replacement slot).lower C) (env slot))

def toBoundaryAfter (values : Fin depth → Nat) :
    let changed := (source.lower sort profiles model values).substitute replacement
    RawBoundary.Checked targetNames domains (fun test => test.Holds records targetEnv) (targetWriter.write changed) sort 0 :=
  RawBoundary.Writer.certifySubstitute env full targetWriter targetEnv replacement actual _
    (accepted.evaluates values)

theorem boundaryAfter_exact (values : Fin depth → Nat) (value : Nat) :
    DemandTerm.Eval records targetEnv
      ((accepted.toBoundaryAfter sort profiles model env full targetWriter targetEnv replacement actual values).code.lower C) value ↔
      value = accepted.symbol.evaluate values :=
  (Signature.Code.substitution_evaluates_iff records full.functional replacement
    (source.lower sort profiles model values) actual value).trans
      (Source.result_iff sort profiles model env full accepted values value)

end Source.Checked
end NatCubical.Glue.Sections.SignatureNestedPolynomialCalls
