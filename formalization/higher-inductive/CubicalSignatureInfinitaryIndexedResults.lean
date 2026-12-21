import CubicalSignatureFiniteIndexedResults

namespace NatCubical.Glue.Sections.SignatureInfinitaryIndexedResults

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open InfinitaryOperands (Slot Inputs)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureNestedInfinitary (Resolved Attempts NodeCertificate certificate_iff)
open SignatureCompleteTerms (Raw Adapter Supplier)
open SignatureUnifiedSurface (InfinitaryEnvironment ResultName)
open SignatureFiniteIndexedResults (ResultArrow)
open SignatureConstructorObservation (IndexedChart indexedOutput)
open BoundSides (CubeSub)

universe m u

noncomputable section

section PartialCall

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  {domains : Signature.Domains signature.lower} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X}
  (environment : InfinitaryEnvironment.{m,u} domains rows) {V : Context.{u} → Type (u+2)}
  (supplier : Supplier registry environment V) (adapter : Adapter V)
  {Γ : Context.{u}} (locals : List (V Γ))
  (head : Nat) (labels : List Nat)
  (operands : ∀ selected : Resolved registry head labels, Slot selected.val → Raw registry)
  (read : Raw registry → Option (V Γ))

def children (selected : Resolved registry head labels) : Attempts Γ selected.val :=
  fun slot => (read (operands selected slot)).bind adapter.eraseCore

/-- The certificate is tied to the actual resolved branch and to
    precisely the recursive readings supplied to that branch. -/
structure Checked where
  selected : Resolved registry head labels
  resolved : registry.check head labels = some selected
  certificate : NodeCertificate environment (children registry adapter head labels operands read selected)
  supplied : supplier.node Γ locals head labels selected (operands selected)
      (children registry adapter head labels operands read selected) = some certificate

def check : Option (Checked registry environment supplier adapter locals head labels operands read) :=
  (registry.check head labels).attach.bind fun chosen =>
    (supplier.node Γ locals head labels chosen.val (operands chosen.val)
      (children registry adapter head labels operands read chosen.val)).attach.map fun cert =>
      ⟨chosen.val, chosen.property, cert.val, cert.property⟩

variable (full : FullTarget rows (domains.templates C))

namespace Checked

variable {registry environment supplier adapter locals head labels operands read}
  (accepted : Checked registry environment supplier adapter locals head labels operands read)

theorem replay : check registry environment supplier adapter locals head labels operands read = some accepted := by
  rcases accepted with ⟨selected, resolved, certificate, supplied⟩
  unfold check
  rw [Option.attach_eq_some _ ⟨selected, resolved⟩, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨certificate, supplied⟩]
  rfl

abbrev row : rows.Row accepted.selected.val := (accepted.certificate.row full).val

theorem row_input (slot : Slot accepted.selected.val) :
    rows.input (accepted.row full) slot = accepted.certificate.inputs slot :=
  (accepted.certificate.row full).property slot

theorem operand_read (slot : Slot accepted.selected.val) :
    ∃ original core, read (operands accepted.selected slot) = some original ∧
      adapter.eraseCore original = some core ∧
      (environment.host Γ).operand core (rows.input (accepted.row full) slot) := by
  obtain ⟨core, typed, atInput⟩ := accepted.certificate.typed slot
  obtain ⟨original, given, erased⟩ := Option.bind_eq_some_iff.mp typed
  exact ⟨original, core, given, erased, (accepted.row_input full slot).symm ▸ atInput⟩


/-- The chosen supplier row computes the constructor at the actual
    symbolic inputs, uniformly in the retained slot family. -/
theorem evaluates_restriction
    {scope : DemandScope.{m,m,m} J} (valuation : scope.Env X)
    (entries : ∀ slot : Slot accepted.selected.val, Signature.Code signature.lower scope
      ((signature.lower.head accepted.selected.val).inputs.scope.sort slot)
      ((signature.lower.head accepted.selected.val).inputs.scope.cube slot))
    (reads : ∀ slot, DemandTerm.Eval rows valuation ((entries slot).lower C)
      (rows.input (accepted.row full) slot))
    (substitution : CubeSub (signature.lower.head accepted.selected.val).cube d) :
    DemandTerm.Eval rows valuation
      (((Signature.Code.apply accepted.selected.val entries).restrict substitution).lower C)
      ((X.carrier (signature.lower.head accepted.selected.val).sort).restrict (rows.output (accepted.row full)) substitution) :=
  .restrict substitution (accepted.certificate.evaluates full valuation entries
    (fun slot => (accepted.row_input full slot) ▸ reads slot))

end Checked

/-- A single constructor production can choose how to name its actual
    row. Returning none declines that output without trying a new row. -/
abbrev OutputReader (Γ : Context.{u}) :=
  ∀ operation : signature.lower.Operation, rows.Row operation → Option (Synthesized Γ)

variable (output : OutputReader (rows := rows) Γ)

def callWithOutput : Option (V Γ) :=
  (check registry environment supplier adapter locals head labels operands read).bind fun checked =>
    (output checked.selected.val (checked.row full)).map adapter.reflect

theorem call_eq_some_iff (value : V Γ) :
    callWithOutput registry environment supplier adapter locals head labels operands read full output = some value ↔
      ∃ (checked : Checked registry environment supplier adapter locals head labels operands read)
        (named : Synthesized Γ),
        output checked.selected.val (checked.row full) = some named ∧ value = adapter.reflect named := by
  constructor
  · intro found
    obtain ⟨checked, _, selected⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨named, outputRead, same⟩ := Option.map_eq_some_iff.mp selected
    exact ⟨checked, named, outputRead, same.symm⟩
  · rintro ⟨checked, named, outputRead, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨checked, checked.replay,
      Option.map_eq_some_iff.mpr ⟨named, outputRead, rfl⟩⟩

theorem call_eq_bind :
    callWithOutput registry environment supplier adapter locals head labels operands read full output =
      (registry.check head labels).bind fun selected =>
        (supplier.node Γ locals head labels selected (operands selected)
          (children registry adapter head labels operands read selected)).bind fun cert =>
          (output selected.val (cert.row full).val).map adapter.reflect := by
  unfold callWithOutput check
  by_cases absent : registry.check head labels = none
  · rw [Option.attach_eq_none_iff.mpr absent, Option.bind_none, Option.bind_none, absent, Option.bind_none]
  · obtain ⟨selected, resolved⟩ := Option.ne_none_iff_exists.mp absent
    rw [Option.attach_eq_some _ ⟨selected, resolved.symm⟩, Option.bind_some]
    conv => rhs; rw [← resolved, Option.bind_some]
    simp only
    by_cases missing : supplier.node Γ locals head labels selected (operands selected)
      (children registry adapter head labels operands read selected) = none
    · rw [Option.attach_eq_none_iff.mpr missing, Option.map_none, Option.bind_none, missing, Option.bind_none]
    · obtain ⟨cert, supplied⟩ := Option.ne_none_iff_exists.mp missing
      conv => rhs; rw [← supplied, Option.bind_some]
      rw [Option.attach_eq_some _ ⟨cert, supplied.symm⟩, Option.map_some, Option.bind_some]

include full in
/-- For a complete supplier, the independent fibre criterion remains
    the ordinary one even for arbitrarily many dependent arguments. -/
theorem check_iff_fibres (complete : supplier.Complete) :
    (check registry environment supplier adapter locals head labels operands read).isSome ↔
      ∃ selected : Resolved registry head labels,
        registry.check head labels = some selected ∧
        ∃ values : Inputs (Y := X) selected.val,
          (∀ slot, ∃ core, children registry adapter head labels operands read selected slot = some core ∧
            (environment.host Γ).operand core (values slot)) ∧
          (domains.context selected.val).Valid rows values := by
  constructor
  · intro success
    let checked := (check registry environment supplier adapter locals head labels operands read).get success
    exact ⟨checked.selected, checked.resolved,
      (certificate_iff environment full _).mp ⟨checked.certificate⟩⟩
  · rintro ⟨head, resolved, values, reads, valid⟩
    have available := (certificate_iff environment full _).mpr ⟨values, reads, valid⟩
    obtain ⟨cert, found⟩ := Option.isSome_iff_exists.mp
      (complete Γ locals _ _ head (operands head) (children registry adapter _ _ operands read head) available)
    let checked : Checked registry environment supplier adapter locals _ _ operands read :=
      ⟨head, resolved, cert, found⟩
    exact Option.isSome_of_eq_some checked.replay


def ordinaryOutput (Γ : Context.{u}) : OutputReader (rows := rows) Γ :=
  fun operation row => some ((environment.result Γ operation).read (rows.output row))

variable (external : SignatureExternalProducts.Host.{u})

/-- Keeping the ordinary result reader gives the exact old call clause
    with the very same recursive evaluator for its children. -/
theorem ordinary_call_replays :
    callWithOutput registry environment supplier adapter locals head labels operands
      (SignatureCompleteTerms.elaborate registry environment external full supplier adapter Γ locals)
      full (ordinaryOutput environment Γ) =
      SignatureCompleteTerms.elaborate registry environment external full supplier adapter Γ locals
        (.call head labels operands) := by
  rw [call_eq_bind, SignatureCompleteTerms.elaborate_call]
  apply congrArg (Option.bind (registry.check head labels))
  funext selected
  let certificate := supplier.node Γ locals head labels selected (operands selected)
    (children registry adapter head labels operands
      (SignatureCompleteTerms.elaborate registry environment external full supplier adapter Γ locals) selected)
  change (certificate.bind fun cert => some (adapter.reflect (cert.result full))) =
    certificate.map fun cert => adapter.reflect (cert.result full)
  cases certificate <;> rfl

end PartialCall

section IndexedCall

open SignatureLexicalTypeClosure (Value)
open SignatureCompleteSignature (termAdapter)
open SignatureDependentResultRealization (code)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {domains : Signature.Domains signature.lower} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X}
  (environment : InfinitaryEnvironment.{m,m} domains rows)
  (Γ : Context.{m}) (operation : signature.lower.Operation) (row : rows.Row operation)
  (selection : ResultArrow X (signature.lower.head operation).sort)

def selectedChart : IndexedChart X Γ (signature.lower.head operation).sort :=
  indexedOutput selection.arrow selection.kan (environment.result Γ operation).parameterMap (rows.output row)

def indexedName : Synthesized Γ :=
  (selectedChart environment Γ operation row selection).nameResult
    (environment.result Γ operation).parameterMap (rows.output row) rfl

/-- The index is the selected row's output followed by the written
    structural arrow. It depends on the actual checked row. -/
theorem indexed_name_index :
    (selectedChart environment Γ operation row selection).index =
      ((environment.result Γ operation).parameterMap.thenMap (nameMap (rows.output row))).thenMap (X.arrow selection.arrow) := rfl


theorem read_indexed_restriction (point : Γ.At (signature.lower.head operation).cube)
    (generic : (environment.result Γ operation).parameterMap.apply point = genericCube (signature.lower.head operation).cube)
    (reflects : environment.localCompiler.identity.converts
      (code selection.kan (selectedChart environment Γ operation row selection).index)
      (code selection.kan (selectedChart environment Γ operation row selection).index))
    (substitution : CubeSub (signature.lower.head operation).cube d) :
    (selectedChart environment Γ operation row selection).readAt environment.localCompiler.identity (Γ.restrict point substitution)
      (indexedName environment Γ operation row selection) =
      some ((X.carrier (signature.lower.head operation).sort).restrict (rows.output row) substitution) :=
  (selectedChart environment Γ operation row selection).read_named_signed environment.localCompiler.identity
    (environment.result Γ operation).parameterMap (rows.output row) point generic rfl reflects substitution

variable (indices : ∀ op : signature.lower.Operation, Option (ResultArrow X (signature.lower.head op).sort))

def indexedOutputReader : OutputReader (rows := rows) Γ :=
  fun operation row => (indices operation).map (indexedName environment Γ operation row)

variable (registry)
  {V : Context.{m} → Type (m+2)} (supplier : Supplier registry environment V) (adapter : Adapter V)
  (locals : List (V Γ))
  (head : Nat) (labels : List Nat)
  (operands : ∀ selected : Resolved registry head labels, Slot selected.val → Raw registry)
  (read : Raw registry → Option (V Γ))
  (full : FullTarget rows (domains.templates C))

set_option hygiene false in
local notation "Clause" => Checked registry environment supplier adapter locals head labels operands read

set_option hygiene false in
local notation "RunIndexed" =>
  callWithOutput registry environment supplier adapter locals head labels operands read full (indexedOutputReader environment Γ indices)

/-- A site must have an actual indexed declaration, and the observed
    native member is the result of that same accepted clause. -/
theorem indexed_call_eq_some_iff (result : V Γ) :
    RunIndexed = some result ↔
      ∃ (checked : Clause) (chosen : ResultArrow X (signature.lower.head checked.selected.val).sort),
        indices checked.selected.val = some chosen ∧
          result = adapter.reflect (indexedName environment Γ checked.selected.val (checked.row full) chosen) := by
  rw [call_eq_some_iff]
  constructor
  · rintro ⟨checked, named, outputRead, rfl⟩
    obtain ⟨chosen, selected, rfl⟩ := Option.map_eq_some_iff.mp outputRead
    exact ⟨checked, chosen, selected, rfl⟩
  · rintro ⟨checked, chosen, selected, rfl⟩
    exact ⟨checked, _, Option.map_eq_some_iff.mpr ⟨chosen, selected, rfl⟩, rfl⟩

theorem indexed_call_replays (checked : Clause)
    (chosen : ResultArrow X (signature.lower.head checked.selected.val).sort)
    (found : indices checked.selected.val = some chosen) :
    RunIndexed = some (adapter.reflect (indexedName environment Γ checked.selected.val (checked.row full) chosen)) :=
  (indexed_call_eq_some_iff registry environment Γ indices supplier adapter locals head labels operands read full _).mpr
    ⟨checked, chosen, found, rfl⟩

/-- Choosing an indexed output adds only a check for its declaration
    to the existing arbitrary-arity guard and operand criteria. -/
theorem indexed_call_iff_fibres (complete : supplier.Complete) :
    (RunIndexed).isSome ↔
      ∃ selected : Resolved registry head labels,
        registry.check head labels = some selected ∧
        (indices selected.val).isSome ∧
        ∃ values : Inputs (Y := X) selected.val,
          (∀ slot, ∃ core, children registry adapter head labels operands read selected slot = some core ∧
            (environment.host Γ).operand core (values slot)) ∧
          (domains.context selected.val).Valid rows values := by
  constructor
  · intro accepted
    obtain ⟨value, readback⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨checked, chosen, found, _⟩ :=
      (indexed_call_eq_some_iff registry environment Γ indices supplier adapter locals head labels operands read full value).mp readback
    exact ⟨checked.selected, checked.resolved, Option.isSome_of_eq_some found,
      (certificate_iff environment full _).mp ⟨checked.certificate⟩⟩
  · rintro ⟨selected, resolved, indexed, values, readings, fibre⟩
    have any := (certificate_iff environment full _).mpr ⟨values, readings, fibre⟩
    obtain ⟨cert, supplied⟩ :=
      Option.isSome_iff_exists.mp (complete Γ locals head labels selected (operands selected)
        (children registry adapter head labels operands read selected) any)
    obtain ⟨chosen, found⟩ := Option.isSome_iff_exists.mp indexed
    let checked : Clause := ⟨selected, resolved, cert, supplied⟩
    exact Option.isSome_of_eq_some (indexed_call_replays registry environment Γ indices supplier adapter locals head labels
      operands read full checked chosen found)

end IndexedCall


section NativeCall

open SignatureLexicalTypeClosure (Value)
open SignatureCompleteSignature (termAdapter)
open SignatureDependentResultRealization (code)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
  {domains : Signature.Domains signature.lower} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) X}
  (environment : InfinitaryEnvironment.{m,m} domains rows) (Γ : Context.{m})
  (indices : ∀ op : signature.lower.Operation, Option (ResultArrow X (signature.lower.head op).sort))
  (external : SignatureExternalProducts.Host.{m}) (full : FullTarget rows (domains.templates C))
  (supplier : Supplier registry environment Value) (locals : List (Value Γ))
  (head : Nat) (labels : List Nat)
  (operands : ∀ selected : Resolved registry head labels, Slot selected.val → Raw registry)

set_option hygiene false in
local notation "NativeAdapter" => termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "NativeRead" =>
  SignatureCompleteTerms.elaborate registry environment external full supplier NativeAdapter Γ locals

variable
  (accepted : Checked registry environment supplier NativeAdapter locals head labels operands NativeRead)
  (chosen : ResultArrow X (signature.lower.head accepted.selected.val).sort)
  (found : indices accepted.selected.val = some chosen)

set_option hygiene false in
local notation "Original" => accepted.row full
set_option hygiene false in
local notation "Chart" => selectedChart environment Γ accepted.selected.val Original chosen

include found in
/-- Read the indexed partial cut after running the real recursive
    compiler on every child of the actual selected branch. The signed
    restrictions are those of the same chosen row. -/
theorem native_call_observes_indexed (point : Γ.At (signature.lower.head accepted.selected.val).cube)
    (generic : (environment.result Γ accepted.selected.val).parameterMap.apply point =
      genericCube (signature.lower.head accepted.selected.val).cube)
    (reflects : environment.localCompiler.identity.converts (code chosen.kan (Chart).index) (code chosen.kan (Chart).index))
    (substitution : CubeSub (signature.lower.head accepted.selected.val).cube d) :
    ((callWithOutput registry environment supplier NativeAdapter locals head labels operands NativeRead full
      (indexedOutputReader environment Γ indices)).bind Value.eraseCore).bind
      ((Chart).readAt environment.localCompiler.identity (Γ.restrict point substitution)) =
      some ((X.carrier (signature.lower.head accepted.selected.val).sort).restrict (rows.output Original) substitution) := by
  rw [indexed_call_replays registry environment Γ indices supplier NativeAdapter locals head labels operands NativeRead full
    accepted chosen found]
  exact read_indexed_restriction environment Γ accepted.selected.val Original chosen point generic reflects substitution

end NativeCall

end
end NatCubical.Glue.Sections.SignatureInfinitaryIndexedResults
