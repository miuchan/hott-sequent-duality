import CubicalSignatureInfinitaryNaturality
import CubicalSignatureIdentityCalls

namespace NatCubical.Glue.Sections.SignatureInfinitaryIdentity

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.InfinitaryOperands
open SignatureIdentityCalls (Decoded EndpointLaw Elimination)
open SignatureIdentityCompiler (Context)
open SignatureSurface
open SignatureUnifiedSurface (LocalCompiler ResultName)
open ConstructorIdentityIntegration

universe m u v w

section CheckedCell

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {written : signature.lower.Presentation} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {Input : Type v} {Token : Type w} {host : InfinitaryOperands.Host written.domains records Token}
  {compile : Input → Option Token} {call : Call registry Input} {head : CheckedHead registry call}
  (certificate : Certificate registry written.domains records host compile call head)
  (name : written.Identity)
  (aligned : head.val = written.cell name)
  (full : LedgerIteration.FullTarget records (written.domains.templates C))

/-- A declared identity selected by the written constructor head. This
    alignment uses determinism of lookup at the actual external arguments. -/
theorem head_of_declared (reads : registry.resolves call.head call.external (signature.decode (written.cell name))) :
    head.val = written.cell name := by
  let other : CheckedHead registry call := ⟨written.cell name, reads⟩
  have same := (lookup_found registry call head).symm.trans (lookup_found registry call other)
  exact congrArg Subtype.val (Option.some.inj same)

def inputTable : Inputs Y (written.cell name) := aligned ▸ certificate.inputs

def actualRow : records.Row (written.cell name) := aligned ▸ (certificate.row full).val

theorem row_input (slot : Slot (written.cell name)) :
    records.input (actualRow certificate name aligned full) slot = inputTable certificate name aligned slot := by
  let read {op} (eq : head.val = op) (slot : Slot op) :
      records.input (eq ▸ (certificate.row full).val) slot = (eq ▸ certificate.inputs) slot := by
    cases eq
    exact (certificate.row full).property slot
  exact read aligned slot

theorem row_output :
    records.output (actualRow certificate name aligned full) =
      (aligned ▸ certificate.value full : (Y.carrier (signature.lower.head (written.cell name)).sort).At
        (signature.lower.head (written.cell name)).cube) := by
  let read {op} (eq : head.val = op) :
      records.output (eq ▸ (certificate.row full).val) =
        (eq ▸ certificate.value full :
          (Y.carrier (signature.lower.head op).sort).At (signature.lower.head op).cube) := by
    cases eq
    rfl
  exact read aligned

def namedCell : Map (representable (written.dimension name+1)) (Y.carrier (signature.lower.head (written.cell name)).sort) :=
  (written.identity name).name (records.output (actualRow certificate name aligned full))

def decode {Γ : Context.{u}}
    (meaning : ResultName Γ (Y.carrier (signature.lower.head (written.cell name)).sort) (written.dimension name)) : Decoded Γ :=
  Decoded.fromName meaning (namedCell certificate name aligned full)

theorem decode_substitute {Γ Δ : Context.{u}}
    (meaning : ResultName Γ (Y.carrier (signature.lower.head (written.cell name)).sort) (written.dimension name))
    (change : Map Δ Γ) :
    (decode certificate name aligned full meaning).substitute change =
      decode certificate name aligned full (Decoded.reindexName change meaning) :=
  Decoded.fromName_substitute meaning _ change

section Endpoints

variable (law : EndpointLaw written records name) (side : Bool)
  {scope : DemandScope.{m,m,m} J} {env : scope.Env Y}
  (entries : Signature.Code.Substitution signature.lower (signature.lower.head (written.cell name)).inputs.scope scope)
  (reads : ∀ slot, DemandTerm.Eval records env ((entries slot).lower C) (inputTable certificate name aligned slot))

include law reads in
/-- The substituted boundary expression evaluates exactly at the face of
    the very same certified constructor output. This uses all the slots. -/
theorem endpoint_evaluates_iff
    (value : (Y.carrier (signature.lower.head (written.cell name)).sort).At (written.dimension name)) :
    DemandTerm.Eval records env ((((written.identity name).endpoint side).substitute entries).lower C) value ↔
      value = (Y.carrier (signature.lower.head (written.cell name)).sort).restrict
        (records.output (actualRow certificate name aligned full)) ((written.identity name).face side) := by
  let row := actualRow certificate name aligned full
  let expr := (written.identity name).endpoint side
  let used : ∀ slot, DemandTerm.Eval records env ((entries slot).lower C) (records.input row slot) :=
    fun slot => (row_input certificate name aligned full slot).symm ▸ reads slot
  refine (Signature.Code.substitution_evaluates_iff records full.functional entries expr used value).trans ?_
  exact ⟨fun evaluated => LedgerIteration.TargetEvaluation.unique records (fun slot => records.input row slot)
    full.functional _ evaluated (law row side), fun same => same.symm ▸ law row side⟩

include law reads in
theorem named_endpoint {value : (Y.carrier (signature.lower.head (written.cell name)).sort).At (written.dimension name)}
    (evaluated : DemandTerm.Eval records env ((((written.identity name).endpoint side).substitute entries).lower C) value) :
    (cubeMap (BoundSides.CubeSub.close side : BoundSides.CubeSub (written.dimension name+1) (written.dimension name))).thenMap
      (namedCell certificate name aligned full) = nameMap value := by
  exact ((written.identity name).name_endpoint (records.output (actualRow certificate name aligned full)) side).trans
    (congrArg nameMap ((endpoint_evaluates_iff certificate name aligned full law side entries reads value).mp evaluated).symm)

include law reads in
/-- The generated endpoint names used by J are synthesized directly
    from the corresponding substituted constructor-boundary expressions. -/
theorem decoded_endpoint {Γ : Context.{u}}
    (meaning : ResultName Γ (Y.carrier (signature.lower.head (written.cell name)).sort) (written.dimension name))
    {value : (Y.carrier (signature.lower.head (written.cell name)).sort).At (written.dimension name)}
    (evaluated : DemandTerm.Eval records env ((((written.identity name).endpoint side).substitute entries).lower C) value) :
    (decode certificate name aligned full meaning).endpoint side = meaning.read value := by
  let cell := namedCell certificate name aligned full
  have endpoint (parameters : Map Γ (representable (written.dimension name))) :
      (NamedLine.ofMap cell parameters).endpoint side = parameters.thenMap (nameMap value) :=
    NamedLine.endpoint_from_written cell parameters side value
      (named_endpoint certificate name aligned full law side entries reads evaluated)
  cases meaning with
  | code parameters interpret =>
    change Synthesized.code (Term.named (((NamedLine.ofMap cell parameters).endpoint side).thenMap interpret)) = _
    rw [endpoint parameters]
    rfl
  | member parameters target interpret =>
    let rawEndpoint := ((NamedLine.ofMap cell parameters).endpoint side).thenMap interpret
    change Synthesized.member (MemberInput.typeCode target Γ)
      ⟨Term.named (MemberInput.memberTerm target rawEndpoint), MemberInput.memberTerm_at target rawEndpoint⟩ = _
    dsimp only [rawEndpoint]
    rw [endpoint parameters]
    rfl

end Endpoints

section Elaboration

variable {Γ : Context.{u}}
  (meaning : ResultName Γ (Y.carrier (signature.lower.head (written.cell name)).sort) (written.dimension name))
  (localCompiler : LocalCompiler.{u}) (locals : List (Synthesized Γ))

/-- The checked arbitrary-index call supplies the proof for a raw J.
    The motive binds its endpoint and the whole proof at their actual types. -/
def elaborateJ (motive method : SignatureUnifiedSurface.Raw) : Option (Elimination Γ) := do
  let cell := decode certificate name aligned full meaning
  let .code body ← SignatureUnifiedSurface.Raw.elaborateWith localCompiler cell.binder.scope
    (SignatureLexical.extend cell.binder locals) motive | none
  let supplied ← SignatureUnifiedSurface.Raw.elaborateWith localCompiler Γ locals method
  let ⟨prepared, body, method⟩ ← Binding.motive localCompiler.identity cell.binder body supplied
  return ⟨cell, prepared, body, method⟩

theorem elaborateJ_succeeds (motive method : SignatureUnifiedSurface.Raw) :
    (∃ result, elaborateJ certificate name aligned full meaning localCompiler locals motive method = some result) ↔
    let cell := decode certificate name aligned full meaning
    ∃ body : Term cell.binder.scope russellUniverse.{u},
      SignatureUnifiedSurface.Raw.elaborateWith localCompiler cell.binder.scope
        (SignatureLexical.extend cell.binder locals) motive = some (.code body) ∧
      ∃ supplied, SignatureUnifiedSurface.Raw.elaborateWith localCompiler Γ locals method = some supplied ∧
        Binding.MethodPremise localCompiler.identity cell.binder body supplied := by
  unfold elaborateJ
  constructor
  · rintro ⟨result, compiled⟩
    obtain ⟨body, bodyRead, rest⟩ := Option.bind_eq_some_iff.mp compiled
    cases body with
    | member _ _ => cases rest
    | codePath _ _ => cases rest
    | code code =>
      obtain ⟨supplied, methodRead, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨prepared, preparedRead, _⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨code, bodyRead, supplied, methodRead,
        (Binding.motive_succeeds localCompiler.identity _ code supplied).mp ⟨prepared, preparedRead⟩⟩
  · rintro ⟨body, bodyRead, supplied, methodRead, typed⟩
    obtain ⟨⟨prepared, bodyExpr, methodExpr⟩, preparedRead⟩ :=
      (Binding.motive_succeeds localCompiler.identity _ body supplied).mpr typed
    exact ⟨⟨_, prepared, bodyExpr, methodExpr⟩,
      Option.bind_eq_some_iff.mpr ⟨.code body, bodyRead,
        Option.bind_eq_some_iff.mpr ⟨supplied, methodRead,
          Option.bind_eq_some_iff.mpr ⟨⟨prepared, bodyExpr, methodExpr⟩, preparedRead, rfl⟩⟩⟩⟩

end Elaboration

end CheckedCell

section ChangeModel

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {written : signature.lower.Presentation} {Y Z : Diagram.{m,m,m} J}
  {firstRecords : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {nextRecords : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Z}
  {f : DiagramMap Y Z} (rows : DemandInterpretation.Map firstRecords nextRecords f)
  {Input : Type v} {Token : Type w}
  {firstHost : InfinitaryOperands.Host written.domains firstRecords Token}
  {nextHost : InfinitaryOperands.Host written.domains nextRecords Token}
  {firstCompile nextCompile : Input → Option Token} {firstCall nextCall : Call registry Input}
  {firstHead : CheckedHead registry firstCall} {nextHead : CheckedHead registry nextCall}
  (first : Certificate registry written.domains firstRecords firstHost firstCompile firstCall firstHead)
  (next : Certificate registry written.domains nextRecords nextHost nextCompile nextCall nextHead)
  (name : written.Identity) (firstAligned : firstHead.val = written.cell name) (nextAligned : nextHead.val = written.cell name)
  (firstFull : LedgerIteration.FullTarget firstRecords (written.domains.templates C))
  (nextFull : LedgerIteration.FullTarget nextRecords (written.domains.templates C))

include rows in
/-- The whole actual identity cell, including its faces and interior, is
    natural in a row-preserving interpretation of all its certified inputs. -/
theorem namedCell_natural (agrees : next.inputs = first.moveInputs (f := f) (firstAligned.trans nextAligned.symm)) :
    (namedCell first name firstAligned firstFull).thenMap (f.component (signature.lower.head (written.cell name)).sort) =
      namedCell next name nextAligned nextFull := by
  let i := (signature.lower.head (written.cell name)).sort
  let id := written.identity name
  have aligned_value {op₁ op₂ op : signature.lower.Operation} (eq₁ : op₁ = op) (eq₂ : op₂ = op)
      (value : (Y.carrier (signature.lower.head op₁).sort).At (signature.lower.head op₁).cube) :
      (eq₂ ▸ ((eq₁.trans eq₂.symm) ▸ (f.component (signature.lower.head op₁).sort).apply value :
        (Z.carrier (signature.lower.head op₂).sort).At (signature.lower.head op₂).cube) :
        (Z.carrier (signature.lower.head op).sort).At (signature.lower.head op).cube) =
        (f.component (signature.lower.head op).sort).apply (eq₁ ▸ value) := by
    cases eq₁
    cases eq₂
    rfl
  have output_eq :
      (f.component i).apply (firstRecords.output (actualRow first name firstAligned firstFull)) =
        nextRecords.output (actualRow next name nextAligned nextFull) := by
    rw [row_output, row_output, first.value_of_move_inputs rows _ firstFull nextFull next agrees]
    exact (aligned_value firstAligned nextAligned (first.value firstFull)).symm
  have lift_computes {n} (dimension : (signature.lower.head (written.cell name)).cube = n) :
      (f.component i).apply (dimension ▸ firstRecords.output (actualRow first name firstAligned firstFull)) =
        (dimension ▸ nextRecords.output (actualRow next name nextAligned nextFull) : (Z.carrier i).At n) := by
    cases dimension
    exact output_eq
  let start : (Y.carrier i).At (written.dimension name+1) :=
    id.dimension ▸ firstRecords.output (actualRow first name firstAligned firstFull)
  exact (nameMap_natural (f.component i) start).trans
    (congrArg nameMap (lift_computes id.dimension))

/-- Read a named code or member interpretation after changing the carrier. -/
def precomposeResult {Γ : Context.{u}} {source target : Presheaf.{m}} {d : Nat} (change : Map source target) :
    ResultName Γ target d → ResultName Γ source d
  | .code parameters interpret => .code parameters (change.thenMap interpret)
  | .member parameters ambient interpret => .member parameters ambient (change.thenMap interpret)

include rows in
/-- Changing the interpretation of the actual infinitary operands and
    substituting the ordinary context commute on the whole decoded proof. -/
theorem decode_mixed_natural {Γ Δ : Context.{u}}
    (agrees : next.inputs = first.moveInputs (f := f) (firstAligned.trans nextAligned.symm))
    (meaning : ResultName Γ (Z.carrier (signature.lower.head (written.cell name)).sort) (written.dimension name))
    (change : Map Δ Γ) :
    (decode first name firstAligned firstFull (precomposeResult
      (f.component (signature.lower.head (written.cell name)).sort) meaning)).substitute change =
      decode next name nextAligned nextFull (Decoded.reindexName change meaning) := by
  rw [decode_substitute]
  unfold decode
  rw [← namedCell_natural rows first next name firstAligned nextAligned firstFull nextFull agrees]
  cases meaning <;> rfl

end ChangeModel

end NatCubical.Glue.Sections.SignatureInfinitaryIdentity
