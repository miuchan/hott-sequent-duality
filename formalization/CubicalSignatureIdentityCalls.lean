import CubicalSignatureUnifiedSurface

namespace NatCubical.Glue.Sections.SignatureIdentityCalls

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ConstructorOperands
open SignatureIdentityCompiler SignatureSurface SignatureUnifiedSurface
open ConstructorIdentityIntegration
open BoundSides (CubeSub)

universe m u v w

section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  (written : signature.lower.Presentation) {Y : Diagram.{m,m,m} J}
  (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y)
  (name : written.Identity)

/-- The retained operands, dependent domain, and selected row are those of the
    source call. The identity declaration must name that exact operation instance. -/
structure Checked {Token : Type v} (kernel : Kernel written.domains records Token) (raw : Kernel.Call Token) where
  call : Kernel.Checked registry written.domains records kernel raw
  isCell : call.operation = written.cell name

namespace Checked

variable {Token : Type v} {kernel : Kernel written.domains records Token} {raw : Kernel.Call Token}

/-- Retag the actual row at the declared identity operation. -/
def row (accepted : Checked registry written records name kernel raw) : records.Row (written.cell name) :=
  accepted.isCell ▸ accepted.call.row

def inputs (accepted : Checked registry written records name kernel raw) :
    Kernel.Inputs (Y := Y) (signature := signature) (written.cell name) :=
  accepted.isCell ▸ accepted.call.inputs

theorem row_inputs (accepted : Checked registry written records name kernel raw)
    (slot : (signature.lower.head (written.cell name)).inputs.scope.Variable) :
    records.input (accepted.row registry written records name) slot =
      accepted.inputs registry written records name slot := by
  let transport {target : signature.lower.Operation} (same : accepted.call.operation = target) :
      ∀ slot : (signature.lower.head target).inputs.scope.Variable,
        records.input (same ▸ accepted.call.row) slot = (same ▸ accepted.call.inputs) slot := by
    cases same
    exact accepted.call.rowInputs
  exact transport accepted.isCell slot

def line (accepted : Checked registry written records name kernel raw)
    {Γ : Presheaf.{u}} (parameters : Map Γ (representable (written.dimension name))) :
    NamedLine Γ (Y.carrier (signature.lower.head (written.cell name)).sort) :=
  NamedLine.ofMap ((written.identity name).name (records.output (accepted.row registry written records name))) parameters

theorem line_substitute (accepted : Checked registry written records name kernel raw)
    {Γ : Presheaf.{u}} {Δ : Presheaf.{w}} (parameters : Map Γ (representable (written.dimension name))) (change : Map Δ Γ) :
    (accepted.line registry written records name parameters).substitute change =
      accepted.line registry written records name (change.thenMap parameters) := rfl

end Checked

variable {Token : Type v} (kernel : Kernel written.domains records Token)
  (full : LedgerIteration.FullTarget records (written.domains.templates C))
  (compare : ∀ op : signature.lower.Operation, Decidable (op = written.cell name))

def check (raw : Kernel.Call Token) : Option (Checked registry written records name kernel raw) := do
  let call ← Kernel.check registry written.domains records kernel full raw
  letI := compare call.operation
  if same : call.operation = written.cell name then
    return ⟨call, same⟩
  else
    none

/-- This is the source judgement for the specific identity constructor,
    without an existential over alternative operation instances. -/
def Admitted (raw : Kernel.Call Token) : Prop :=
  let op := written.cell name
  registry.resolves raw.head raw.external (signature.decode op) ∧
    ∃ sized : raw.count = (kernel.positions op).size,
      ∃ inputs : Kernel.Inputs (Y := Y) (signature := signature) op,
        Kernel.OperandJudgements written.domains records kernel op raw.count raw.operands sized inputs ∧
          (written.domains.context op).Valid records inputs

private theorem resolves_unique (raw : Kernel.Call Token) {first next : signature.lower.Operation}
    (h₁ : registry.resolves raw.head raw.external (signature.decode first))
    (h₂ : registry.resolves raw.head raw.external (signature.decode next)) : first = next := by
  have selected := (registry.lookup_iff raw.head raw.external _).mpr h₁
  rw [(registry.lookup_iff raw.head raw.external _).mpr h₂] at selected
  exact (signature.encode_decode first).symm.trans
    ((congrArg signature.encode (Option.some.inj selected).symm).trans (signature.encode_decode next))

theorem check_succeeds (raw : Kernel.Call Token) :
    (∃ accepted, check registry written records name kernel full compare raw = some accepted) ↔
      Admitted registry written records name kernel raw := by
  constructor
  · rintro ⟨accepted, _⟩
    unfold Admitted
    rw [← accepted.isCell]
    exact ⟨accepted.call.headReads, accepted.call.countMatches, accepted.call.inputs,
      accepted.call.operandsRead, accepted.call.domain⟩
  · rintro ⟨reads, sized, inputs, supplied, domain⟩
    obtain ⟨call, found⟩ := (Kernel.check_succeeds registry written.domains records kernel full raw).mpr
      ⟨written.cell name, reads, sized, inputs, supplied, domain⟩
    have same := resolves_unique registry raw call.headReads reads
    unfold check
    rw [found]
    exact ⟨⟨call, same⟩, by simp [same]⟩

/-- The chosen constructor is rejected if it resolves to a different
    operation, even when that operation's own operands are accepted. -/
theorem check_rejects (raw : Kernel.Call Token) :
    check registry written records name kernel full compare raw = none ↔
      ¬ Admitted registry written records name kernel raw := by
  rw [← check_succeeds registry written records name kernel full compare raw]
  cases check registry written records name kernel full compare raw <;> simp

/-- The interpretation of a declaration validates its two written faces
    at every row of this particular operation. -/
def EndpointLaw : Prop :=
  ∀ (row : records.Row (written.cell name)) (side : Bool),
    let id := written.identity name
    DemandTerm.Eval records (fun slot => records.input row slot) ((id.endpoint side).lower C)
      ((Y.carrier (signature.lower.head (written.cell name)).sort).restrict (records.output row) (id.face side))

theorem canonicalEndpointLaw (base : Diagram.{m,m,m} J) (typed : written.Typed C) :
    EndpointLaw written (written.model C base) name :=
  fun row side => written.canonical_endpoint C base typed name side row

namespace Checked

variable {kernel} {raw : Kernel.Call Token}
  (accepted : Checked registry written records name kernel raw)

include full in
theorem written_endpoint (law : EndpointLaw written records name) {Γ : Presheaf.{u}}
    (parameters : Map Γ (representable (written.dimension name))) (side : Bool)
    {value : (Y.carrier (signature.lower.head (written.cell name)).sort).At (written.dimension name)}
    (reads : DemandTerm.Eval records (fun slot => records.input (accepted.row registry written records name) slot)
      (((written.identity name).endpoint side).lower C) value) :
    (accepted.line registry written records name parameters).endpoint side = parameters.thenMap (nameMap value) := by
  let row := accepted.row registry written records name
  let id := written.identity name
  have same := LedgerIteration.TargetEvaluation.unique records (fun slot => records.input row slot)
    full.functional ((id.endpoint side).lower C) (law row side) reads
  exact NamedLine.endpoint_from_written _ parameters side value
    ((id.name_endpoint (records.output row) side).trans (congrArg nameMap same))

include full in
/-- Substituting actual source expressions for the retained operands gives
    the same endpoint in the substituted rule judgement. -/
theorem written_endpoint_substitute (law : EndpointLaw written records name) {Γ : Presheaf.{u}}
    (parameters : Map Γ (representable (written.dimension name))) (side : Bool)
    {scope : DemandScope.{m,m,m} J} {env : scope.Env Y}
    (entries : Signature.Code.Substitution signature.lower (signature.lower.head (written.cell name)).inputs.scope scope)
    (actual : ∀ slot, DemandTerm.Eval records env ((entries slot).lower C)
      (accepted.inputs registry written records name slot))
    {value : (Y.carrier (signature.lower.head (written.cell name)).sort).At (written.dimension name)}
    (reads : DemandTerm.Eval records env ((((written.identity name).endpoint side).substitute entries).lower C) value) :
    (accepted.line registry written records name parameters).endpoint side = parameters.thenMap (nameMap value) := by
  apply accepted.written_endpoint registry written records name full law parameters side
  refine (Signature.Code.substitution_evaluates_iff records full.functional entries
    ((written.identity name).endpoint side) (fun slot => ?_) value).mp reads
  exact (accepted.row_inputs registry written records name slot).symm ▸ actual slot

end Checked

/-- A whole interpreted constructor line. Its endpoints supply the two
    declared terms and its interior supplies their actual identity proof. -/
inductive Decoded (Γ : Context.{u}) : Type (u+2) where
  | code (line : NamedLine Γ russellUniverse.{u})
  | member (target : Fibrant.{0,u} Russell.terminalContext) (line : NamedLine Γ target.family.total)

namespace Decoded

variable {Γ Δ : Context.{u}}

def fromName {family : Presheaf.{m}} {cube : Nat} :
    ResultName Γ family cube → Map (representable (cube+1)) family → Decoded Γ
  | .code parameters interpret, cell => .code ((NamedLine.ofMap cell parameters).map interpret)
  | .member parameters target interpret, cell => .member target ((NamedLine.ofMap cell parameters).map interpret)

def substitute (change : Map Δ Γ) : Decoded Γ → Decoded Δ
  | .code line => .code (line.substitute change)
  | .member target line => .member target (line.substitute change)

def reindexName {family : Presheaf.{m}} {cube : Nat} (change : Map Δ Γ) :
    ResultName Γ family cube → ResultName Δ family cube
  | .code parameters interpret => .code (change.thenMap parameters) interpret
  | .member parameters target interpret => .member (change.thenMap parameters) target interpret

theorem fromName_substitute {family : Presheaf.{m}} {cube : Nat}
    (source : ResultName Γ family cube) (cell : Map (representable (cube+1)) family) (change : Map Δ Γ) :
    (fromName source cell).substitute change = fromName (reindexName change source) cell := by
  cases source <;> rfl

def endpoint : Decoded Γ → Bool → Synthesized Γ
  | .code line, side => .code (Term.named (line.endpoint side))
  | .member target line, side =>
    .member (MemberInput.typeCode target Γ) ⟨Term.named (MemberInput.memberTerm target (line.endpoint side)),
      MemberInput.memberTerm_at target (line.endpoint side)⟩

def proof : Decoded Γ → Synthesized Γ
  | .code line => .codePath line.codeIdentity ⟨Term.named line.codeProof, fun _ => rfl⟩
  | .member target line =>
    let identity := MemberInput.identity target line
    let evidence : SectionAt identity.family := ⟨Term.named (MemberInput.proofTerm target line), fun _ => rfl⟩
    .member identity.code (cast (congrArg SectionAt identity.code_decodes.symm) evidence)

def binder : Decoded Γ → Binder Γ
  | .code line => line.codeIdentity.binder
  | .member target line => (MemberInput.identity target line).binder

theorem binder_from_endpoint (decoded : Decoded Γ) : Binding.fromPoint (decoded.endpoint false) = some decoded.binder := by
  cases decoded <;> rfl

def arguments : (decoded : Decoded Γ) → Arguments decoded.binder
  | .code line => line.codeArguments
  | .member target line => (MemberInput.identity target line).arguments (MemberInput.proofTerm target line) (fun _ => rfl)

/-- The elimination uses the constructor's whole proof and actual
    endpoints. There is no independent premise choosing a proof or endpoint. -/
def eliminate : (decoded : Decoded Γ) → (motive : MotiveJudgement decoded.binder) →
    Expr motive.code → Expr motive.method → Expr (motive.elimination decoded.arguments)
  | .code line, motive, body, method => line.codeJ motive body method
  | .member target line, motive, body, method => MemberInput.compileJ target line motive body method

theorem eliminate_substitute (decoded : Decoded Γ) (motive : MotiveJudgement decoded.binder)
    (body : Expr motive.code) (method : Expr motive.method) {change : Map Δ Γ}
    (entries : Expr change) (parameter : Δ.At d) :
    let argument := decoded.arguments.identity.apply (change.apply parameter)
    let lifted := ConstructorIdentityIntegration.liftArgument change parameter argument
      (decoded.arguments.parameter_at (change.apply parameter))
    (motive.decoded.motive.reindexMap change).values.value.apply
        ((motive.decoded.motive.reindex change).eliminate lifted) =
      (Expr.substitute (decoded.eliminate motive body method) entries).compile.code.execute.apply parameter :=
  ConstructorIdentityIntegration.execute_eliminate_substituted motive decoded.arguments
    (decoded.eliminate motive body method) entries parameter

end Decoded

namespace Checked

variable {kernel} {raw : Kernel.Call Token} (accepted : Checked registry written records name kernel raw)

def decode {Γ : Context.{u}}
    (interpretation : ResultName Γ (Y.carrier (signature.lower.head (written.cell name)).sort) (written.dimension name)) : Decoded Γ :=
  Decoded.fromName interpretation ((written.identity name).name (records.output (accepted.row registry written records name)))

theorem decode_substitute {Γ Δ : Context.{u}}
    (interpretation : ResultName Γ (Y.carrier (signature.lower.head (written.cell name)).sort) (written.dimension name))
    (change : Map Δ Γ) :
    (accepted.decode registry written records name interpretation).substitute change =
      accepted.decode registry written records name (Decoded.reindexName change interpretation) :=
  Decoded.fromName_substitute interpretation _ change

include full in
/-- The endpoints exported to a `J` motive read the named, substituted
    endpoint expressions of this constructor, in either result sort. -/
theorem decode_written_endpoint {Γ : Context.{u}}
    (interpretation : ResultName Γ (Y.carrier (signature.lower.head (written.cell name)).sort) (written.dimension name))
    (law : EndpointLaw written records name) (side : Bool)
    {scope : DemandScope.{m,m,m} J} {env : scope.Env Y}
    (entries : Signature.Code.Substitution signature.lower (signature.lower.head (written.cell name)).inputs.scope scope)
    (actual : ∀ slot, DemandTerm.Eval records env ((entries slot).lower C)
      (accepted.inputs registry written records name slot))
    {value : (Y.carrier (signature.lower.head (written.cell name)).sort).At (written.dimension name)}
    (reads : DemandTerm.Eval records env ((((written.identity name).endpoint side).substitute entries).lower C) value) :
    (accepted.decode registry written records name interpretation).endpoint side = interpretation.read value := by
  have endpoint (parameters : Map Γ (representable (written.dimension name))) :=
    accepted.written_endpoint_substitute registry written records name full law parameters side entries actual reads
  cases interpretation with
  | code parameters interpret =>
    change Synthesized.code (Term.named (((accepted.line registry written records name parameters).endpoint side).thenMap interpret)) = _
    rw [endpoint parameters]
    rfl
  | member parameters target interpret =>
    let rawEndpoint := ((accepted.line registry written records name parameters).endpoint side).thenMap interpret
    change Synthesized.member (MemberInput.typeCode target Γ)
      ⟨Term.named (MemberInput.memberTerm target rawEndpoint), MemberInput.memberTerm_at target rawEndpoint⟩ = _
    dsimp only [rawEndpoint]
    rw [endpoint parameters]
    rfl

end Checked

section Elaboration

variable (full : LedgerIteration.FullTarget records (written.domains.templates C))
  (compare : ∀ op : signature.lower.Operation, Decidable (op = written.cell name))
  (environment : Environment.{u,m} written.domains records)
  (interpretation : ∀ Γ : Context.{u},
    ResultName Γ (Y.carrier (signature.lower.head (written.cell name)).sort) (written.dimension name))

/-- Elaborate the retained source expressions, select the actual
    identity constructor row and form its checked identity proof. -/
def elaborate (Γ : Context.{u}) (locals : List (Synthesized Γ)) (raw : Kernel.Call SignatureUnifiedSurface.Raw) :
    Option (Decoded Γ) := do
  let operands ← Finite.tables raw.count fun i =>
    SignatureUnifiedSurface.Raw.elaborate registry written.domains records full environment Γ locals (raw.operands i)
  (check registry written records name (environment.operands Γ) full compare
    ⟨raw.head, raw.external, raw.count, operands⟩).map
      fun accepted => accepted.decode registry written records name (interpretation Γ)

theorem elaborate_succeeds (Γ : Context.{u}) (locals : List (Synthesized Γ)) (raw : Kernel.Call SignatureUnifiedSurface.Raw) :
    (∃ decoded, elaborate registry written records name full compare environment interpretation Γ locals raw = some decoded) ↔
    ∃ operands : Fin raw.count → Synthesized Γ,
      (∀ i, SignatureUnifiedSurface.Raw.elaborate registry written.domains records full environment Γ locals (raw.operands i) =
        some (operands i)) ∧
        Admitted registry written records name (environment.operands Γ) ⟨raw.head, raw.external, raw.count, operands⟩ := by
  unfold elaborate
  constructor
  · rintro ⟨decoded, compiled⟩
    obtain ⟨operands, operandsRead, rest⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨row, selected, _⟩ := Option.map_eq_some_iff.mp rest
    exact ⟨operands, (Finite.tables_eq_some _ _ _).mp operandsRead,
      (check_succeeds registry written records name (environment.operands Γ) full compare _).mp ⟨row, selected⟩⟩
  · rintro ⟨operands, operandsRead, admitted⟩
    obtain ⟨row, selected⟩ := (check_succeeds registry written records name (environment.operands Γ) full compare _).mpr admitted
    exact ⟨_, Option.bind_eq_some_iff.mpr ⟨operands, (Finite.tables_eq_some _ _ _).mpr operandsRead,
      Option.map_eq_some_iff.mpr ⟨row, selected, rfl⟩⟩⟩

/-- The motive and method are checked in the actual scopes induced by
    the constructor, and the output retains the formal typed expression. -/
structure Elimination (Γ : Context.{u}) where
  cell : Decoded Γ
  motive : MotiveJudgement cell.binder
  body : Expr motive.code
  method : Expr motive.method

namespace Elimination

def execute {Γ : Context.{u}} (judgement : Elimination Γ) :
    Expr (judgement.motive.elimination judgement.cell.arguments) :=
  judgement.cell.eliminate judgement.motive judgement.body judgement.method

def result {Γ : Context.{u}} (judgement : Elimination Γ) : Synthesized Γ :=
  let motive := judgement.motive
  let arguments := judgement.cell.arguments
  let term := judgement.execute
  let sectionMap := Expr.execute_eliminate_section motive arguments term
  let checked : SectionAt (motive.family.reindex arguments.identity) :=
    ⟨⟨sectionMap, .named sectionMap⟩, fun parameter =>
      (motive.family.family.reindexLift arguments.identity).lift_parameter parameter
        (term.compile.code.execute.apply parameter) (Expr.execute_eliminate_at motive arguments term parameter)⟩
  .member (motive.atArguments arguments.identity)
    (cast (congrArg SectionAt (Expr.result_type motive arguments)) checked)

end Elimination

/-- In this source rule the scrutinee is a written path constructor.
    Its declaration supplies both endpoints and the whole proof, and
    introduces its actual endpoint and proof variables in the motive. -/
def elaborateJ (Γ : Context.{u}) (locals : List (Synthesized Γ))
    (raw : Kernel.Call SignatureUnifiedSurface.Raw) (motive method : SignatureUnifiedSurface.Raw) :
    Option (Elimination Γ) := do
  let cell ← elaborate registry written records name full compare environment interpretation Γ locals raw
  let .code body ← SignatureUnifiedSurface.Raw.elaborate registry written.domains records full environment
    cell.binder.scope (SignatureLexical.extend cell.binder locals) motive | none
  let supplied ← SignatureUnifiedSurface.Raw.elaborate registry written.domains records full environment Γ locals method
  let ⟨prepared, body, method⟩ ← Binding.motive environment.identity cell.binder body supplied
  return ⟨cell, prepared, body, method⟩

theorem elaborateJ_succeeds (Γ : Context.{u}) (locals : List (Synthesized Γ))
    (raw : Kernel.Call SignatureUnifiedSurface.Raw) (motive method : SignatureUnifiedSurface.Raw) :
    (∃ judgement, elaborateJ registry written records name full compare environment interpretation Γ locals raw motive method =
      some judgement) ↔
    ∃ cell, elaborate registry written records name full compare environment interpretation Γ locals raw = some cell ∧
      ∃ body : Term cell.binder.scope russellUniverse.{u},
        SignatureUnifiedSurface.Raw.elaborate registry written.domains records full environment
          cell.binder.scope (SignatureLexical.extend cell.binder locals) motive = some (.code body) ∧
      ∃ supplied, SignatureUnifiedSurface.Raw.elaborate registry written.domains records full environment Γ locals method =
        some supplied ∧ Binding.MethodPremise environment.identity cell.binder body supplied := by
  unfold elaborateJ
  constructor
  · rintro ⟨judgement, compiled⟩
    obtain ⟨cell, selected, rest⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨body, bodyRead, rest⟩ := Option.bind_eq_some_iff.mp rest
    cases body with
    | member _ _ => cases rest
    | codePath _ _ => cases rest
    | code code =>
      obtain ⟨supplied, methodRead, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨prepared, preparedRead, _⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨cell, selected, code, bodyRead, supplied, methodRead,
        (Binding.motive_succeeds environment.identity cell.binder code supplied).mp ⟨prepared, preparedRead⟩⟩
  · rintro ⟨cell, selected, code, bodyRead, supplied, methodRead, typed⟩
    obtain ⟨⟨prepared, body, method⟩, preparedRead⟩ :=
      (Binding.motive_succeeds environment.identity cell.binder code supplied).mpr typed
    exact ⟨⟨cell, prepared, body, method⟩, Option.bind_eq_some_iff.mpr ⟨cell, selected,
      Option.bind_eq_some_iff.mpr ⟨.code code, bodyRead, Option.bind_eq_some_iff.mpr ⟨supplied, methodRead,
        Option.bind_eq_some_iff.mpr ⟨⟨prepared, body, method⟩, preparedRead, rfl⟩⟩⟩⟩⟩

end Elaboration

end

namespace Examples

private inductive Symbol where
  | start | finish | edge

private def cube : Symbol → Nat
  | .start | .finish => 0
  | .edge => 1

private def exampleSignature : InterleavedSignature UnboundedProfile.sorts where
  Constructor := Symbol
  declare tag := .result () (cube tag)

private def operation (tag : Symbol) : exampleSignature.lower.Operation :=
  exampleSignature.encode ⟨tag, PUnit.unit⟩

private def registry : HeadResolution.Registry exampleSignature where
  constructors :=
    let lookup : Nat → Option Symbol
      | 0 => some .start
      | 1 => some .finish
      | 2 => some .edge
      | _ => none
    ⟨lookup, fun key tag => lookup key = some tag, fun _ _ => Iff.rfl⟩
  binders _ := .result

private def written : exampleSignature.lower.Presentation where
  domains := ⟨fun _ => .empty⟩
  IndexLaw _ _ := PEmpty
  indexEquation := PEmpty.elim
  Identity := PUnit
  cell _ := operation .edge
  dimension _ := 0
  identity _ :=
    { dimension := rfl
      endpoint := fun side => by
        cases side
        · exact .apply (operation .start) (fun slot => PEmpty.elim slot)
        · exact .apply (operation .finish) (fun slot => PEmpty.elim slot) }

private def interval : Diagram UnboundedProfile.sorts where
  carrier _ := representable 1
  arrow _ := Map.identityMap _
  identity _ := rfl
  compose _ _ _ := rfl

private def cellOutput : (tag : Symbol) → (representable 1).At (cube tag)
  | .start => Quot.mk _ (CubeSub.close false)
  | .finish => Quot.mk _ (CubeSub.close true)
  | .edge => Quot.mk _ CubeSub.identity

private def records : DemandInterpretation (exampleSignature.lower.profile UnboundedProfile.chain) interval where
  Row _ := PUnit
  input _ slot := PEmpty.elim slot
  output {op} _ := cellOutput op.1

private theorem law : EndpointLaw written records PUnit.unit := by
  intro row side
  have comparison := cube_left_identity (CubeSub.close side : CubeSub 1 0)
  cases side
  all_goals
    refine Eq.mp (congrArg (fun value => DemandTerm.Eval records (fun slot => records.input row slot) _ value)
      (congrArg (Quot.mk CubeEquivalent) comparison.symm)) ?_
    exact .call _ PUnit.unit (fun slot => PEmpty.elim slot)

private theorem full : LedgerIteration.FullTarget records (written.domains.templates UnboundedProfile.chain) where
  functional := fun _ _ _ => rfl
  eligible := fun _ _ => ⟨PUnit.unit, fun slot => PEmpty.elim slot⟩
  reverse _ impossible := PEmpty.elim impossible

private def noSlots : Layout PEmpty where
  size := 0
  slot := Fin.elim0
  number := PEmpty.elim
  slot_number entry := PEmpty.elim entry
  number_slot i := Fin.elim0 i

private def kernel : Kernel written.domains records Unit where
  positions _ := noSlots
  guards _ := noSlots
  read _ := none
  operand _ _ := False
  read_exact _ _ := by simp
  test _ _ guard := PEmpty.elim guard
  row _ _ _ := ⟨PUnit.unit, fun slot => PEmpty.elim slot⟩

private def compare : ∀ op : exampleSignature.lower.Operation, Decidable (op = written.cell PUnit.unit)
  | ⟨.start, .unit⟩ => .isFalse (fun same => Symbol.noConfusion (congrArg Sigma.fst same))
  | ⟨.finish, .unit⟩ => .isFalse (fun same => Symbol.noConfusion (congrArg Sigma.fst same))
  | ⟨.edge, .unit⟩ => .isTrue rfl

private def raw (head : Nat) : Kernel.Call Unit := ⟨head, [], 0, Fin.elim0⟩

/-- The requested source declaration reads both of its constructor-written
    endpoints from the checked edge row. -/
theorem reads_both_endpoints :
    ∃ edge, check registry written records PUnit.unit kernel full compare (raw 2) = some edge ∧
      ∀ side, (edge.line registry written records PUnit.unit (Map.identityMap (representable 0))).endpoint side =
        (Map.identityMap (representable 0)).thenMap (nameMap (Quot.mk CubeEquivalent (CubeSub.close side : CubeSub 1 0))) := by
  obtain ⟨edge, accepted⟩ := (check_succeeds registry written records PUnit.unit kernel full compare (raw 2)).mpr (by
    refine ⟨⟨rfl, rfl⟩, rfl, fun slot => PEmpty.elim slot, ?_, trivial⟩
    intro index
    exact Fin.elim0 index)
  refine ⟨edge, accepted, fun side => ?_⟩
  apply edge.written_endpoint registry written records PUnit.unit full law _ side
  cases side <;> exact .call _ PUnit.unit (fun slot => PEmpty.elim slot)

/-- A valid ordinary point call cannot be used as the requested edge. -/
theorem rejects_point_as_edge :
    (∃ accepted, Kernel.check registry written.domains records kernel full (raw 0) = some accepted) ∧
      check registry written records PUnit.unit kernel full compare (raw 0) = none := by
  constructor
  · apply (Kernel.check_succeeds registry written.domains records kernel full (raw 0)).mpr
    refine ⟨operation .start, ⟨rfl, rfl⟩, rfl, fun slot => PEmpty.elim slot, ?_, trivial⟩
    intro index
    exact Fin.elim0 index
  · apply (check_rejects registry written records PUnit.unit kernel full compare (raw 0)).mpr
    rintro ⟨⟨impossible, _⟩, _⟩
    cases impossible

end Examples

end NatCubical.Glue.Sections.SignatureIdentityCalls
