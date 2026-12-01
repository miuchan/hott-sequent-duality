import CubicalSignatureOrderedRawBlocks
import CubicalSignatureOrderedAppendReflection

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open Signature
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

namespace DependencyProvenance

variable {J : SortCategory.{m,m}}

/-- Constructor roots actually called by a typed expression, including
    the roots called inside every argument of the selected operation. -/
def code {sig : Signature J} {scope : DemandScope.{m,m,m} J}
    (root : sig.Constructor) : ∀ {i d}, Code sig scope i d → Prop
  | _, _, .var _ => False
  | _, _, .restrict _ term => code root term
  | _, _, .project _ term => code root term
  | _, _, .apply op args => op.1 = root ∨ ∃ slot, code root (args slot)
termination_by structural _ _ body => body

private def optionUse {A : Type _} (used : A → Prop) : Option A → Prop
  | none => False
  | some value => used value

/-- All optional dependent-index fields of a decoded telescope are
    considered at the exact earlier prefixes in which they are checked. -/
def context {sig : Signature J} (root : sig.Constructor) : ∀ {arity}, Context sig arity → Prop
  | _, .empty => False
  | _, .extend priorBody fields =>
    context root priorBody ∨ ∃ pos, optionUse (fun index => code root index.expected) (fields pos)

section Reindexing

variable (base : Signature J) {Label : Type m} (lookup : Label → base.Constructor)
  {scope : DemandScope.{m,m,m} J}

set_option hygiene false in
local notation "Local" => OperationReindex.indexed base lookup

theorem code_reindex {i d} (original : Code (Local) scope i d) (root : base.Constructor) :
    code root (OperationReindex.code base lookup original) ↔
      ∃ name, lookup name = root ∧ code name original := by
  induction original with
  | var name =>
    simp [code, OperationReindex.code]
  | restrict sub body ih =>
    simpa only [code, OperationReindex.code] using ih
  | project arrow body ih =>
    simpa only [code, OperationReindex.code] using ih
  | apply op args ih =>
    change (lookup op.1 = root ∨ ∃ slot, code root (OperationReindex.code base lookup (args slot))) ↔
      ∃ name, lookup name = root ∧ (op.1 = name ∨ ∃ slot, code name (args slot))
    constructor
    · rintro (own | ⟨slot, nested⟩)
      · exact ⟨op.1, own, .inl rfl⟩
      · obtain ⟨name, later, place⟩ := (ih slot).mp nested
        exact ⟨name, later, .inr ⟨slot, place⟩⟩
    · rintro ⟨name, renamed, own | ⟨slot, nested⟩⟩
      · exact .inl ((congrArg lookup own).trans renamed)
      · exact .inr ⟨slot, (ih slot).mpr ⟨name, renamed, nested⟩⟩

/-- Check the real caller when bringing an operation back to a priorBody.
    The external choice is transported along its declaration equality. -/
private def recoverOperation (op : base.Operation) (name : Label) (fits : lookup name = op.1) :
    { candidate : (Local).Operation // OperationReindex.operation base lookup candidate = op } := by
  obtain ⟨root, Args⟩ := op
  refine ⟨⟨name, cast (congrArg (fun root => (base.declare root).Instance) fits.symm) Args⟩, ?_⟩
  apply Sigma.ext fits
  exact cast_heq _ _

private def assembleCall (op : base.Operation) (candidate : { available : (Local).Operation //
      OperationReindex.operation base lookup available = op })
    (args : ∀ slot, Code base scope ((base.head op).inputs.scope.sort slot) ((base.head op).inputs.scope.cube slot))
    (back : ∀ slot, { localArg : Code (Local) scope ((base.head op).inputs.scope.sort slot)
      ((base.head op).inputs.scope.cube slot) // OperationReindex.code base lookup localArg = args slot }) :
    { written : Code (Local) scope (base.head op).sort (base.head op).cube //
      OperationReindex.code base lookup written = Code.apply op args } := by
  rcases candidate with ⟨selected, exactAddress⟩
  subst op
  exact ⟨Code.apply selected (fun slot => (back slot).val),
    congrArg (Code.apply (OperationReindex.operation base lookup selected)) (funext fun slot => (back slot).property)⟩

/-- A typed expression whose actual constructor calls lie in the
    included roots reconstructs a source expression over that signature. -/
noncomputable def reconstruct : ∀ {i d} (written : Code base scope i d),
    (∀ root, code root written → ∃ name, lookup name = root) →
    { original : Code (Local) scope i d // OperationReindex.code base lookup original = written }
  | _, _, .var pos, _ => ⟨.var pos, rfl⟩
  | _, _, .restrict sub body, inside =>
    let back := reconstruct body inside
    ⟨.restrict sub back.val, congrArg (Code.restrict sub) back.property⟩
  | _, _, .project arrow body, inside =>
    let back := reconstruct body inside
    ⟨.project arrow back.val, congrArg (Code.project arrow) back.property⟩
  | _, _, .apply op args, inside =>
    let available := inside op.1 (.inl rfl)
    let picked := recoverOperation base lookup op (Classical.choose available) (Classical.choose_spec available)
    assembleCall base lookup op picked args (fun slot => reconstruct (args slot)
      (fun root used => inside root (.inr ⟨slot, used⟩)))
termination_by structural _ _ written _ => written

theorem code_image_iff {i d} (written : Code base scope i d) :
    (∃ original : Code (Local) scope i d, OperationReindex.code base lookup original = written) ↔
      ∀ root, code root written → ∃ name, lookup name = root := by
  constructor
  · rintro ⟨original, rfl⟩ root used
    obtain ⟨name, found, _⟩ := (code_reindex base lookup original root).mp used
    exact ⟨name, found⟩
  · intro each
    exact ⟨(reconstruct base lookup written each).val, (reconstruct base lookup written each).property⟩

theorem context_reindex {arity} (original : Context (Local) arity) (root : base.Constructor) :
    context root (OperationReindex.context base lookup original) ↔
      ∃ name, lookup name = root ∧ context name original := by
  induction original with
  | empty =>
    simp [context, OperationReindex.context]
  | extend prior fields ih =>
    change (context root (OperationReindex.context base lookup prior) ∨
      ∃ pos, optionUse (fun index => code root index.expected) ((fields pos).map (OperationReindex.index base lookup))) ↔ _
    have field (pos : _) :
        optionUse (fun index => code root index.expected) ((fields pos).map (OperationReindex.index base lookup)) ↔
          ∃ name, lookup name = root ∧ optionUse (fun index => code name index.expected) (fields pos) := by
      cases h : fields pos with
      | none => simp [optionUse]
      | some index => exact code_reindex base lookup index.expected root
    constructor
    · rintro (earlier | ⟨pos, used⟩)
      · obtain ⟨name, found, uses⟩ := ih.mp earlier
        exact ⟨name, found, .inl uses⟩
      · obtain ⟨name, found, uses⟩ := (field pos).mp used
        exact ⟨name, found, .inr ⟨pos, uses⟩⟩
    · rintro ⟨name, found, earlier | ⟨pos, used⟩⟩
      · exact .inl (ih.mpr ⟨name, found, earlier⟩)
      · exact .inr ⟨pos, (field pos).mpr ⟨name, found, used⟩⟩

private noncomputable def reconstructField {arity : Arity J} {sort dim}
    (field : Option (IndexAt base arity.scope sort dim))
    (within : ∀ root, optionUse (fun index => code root index.expected) field → ∃ label, lookup label = root) :
    { value : Option (IndexAt (Local) arity.scope sort dim) //
        value.map (OperationReindex.index base lookup) = field } := by
  cases field with
  | none => exact ⟨none, rfl⟩
  | some field =>
    let back := reconstruct base lookup field.expected within
    let build := IndexAt.mk (sig := base) (scope := arity.scope) field.parent field.indexCube field.project field.restrict
    exact ⟨some ⟨field.parent, field.indexCube, field.project, field.restrict, back.val⟩,
      congrArg some (congrArg build back.property)⟩

/-- Reconstruct every actual dependent field in its own prefix. The
    option tags and all observations survive the inclusion literally. -/
noncomputable def reconstructContext : ∀ {arity} (written : Context base arity),
    (∀ root, context root written → ∃ name, lookup name = root) →
    { original : Context (Local) arity // OperationReindex.context base lookup original = written }
  | _, .empty, _ => ⟨.empty, rfl⟩
  | _, .extend prior fields, inside =>
    let recovered := reconstructContext prior (fun root used => inside root (.inl used))
    let replayed := fun pos => reconstructField base lookup (fields pos) (fun root used => inside root (.inr ⟨pos, used⟩))
    ⟨.extend recovered.val (fun pos => (replayed pos).val), by
      change Context.extend (OperationReindex.context base lookup recovered.val) _ = Context.extend prior _
      rw [recovered.property]
      exact congrArg (Context.extend prior) (funext fun pos => (replayed pos).property)⟩
termination_by structural _ written _ => written

theorem context_image_iff {arity} (written : Context base arity) :
    (∃ original : Context (Local) arity, OperationReindex.context base lookup original = written) ↔
      ∀ root, context root written → ∃ name, lookup name = root := by
  constructor
  · rintro ⟨original, rfl⟩ root used
    obtain ⟨name, found, _⟩ := (context_reindex base lookup original root).mp used
    exact ⟨name, found⟩
  · intro each
    exact ⟨(reconstructContext base lookup written each).val, (reconstructContext base lookup written each).property⟩

end Reindexing

/-- A law uses its selected subject independently of the calls in
    its typed right-hand side. -/
def equation {sig : Signature J} {sort dim} (root : sig.Constructor) (law : Signature.Equation sig sort dim) : Prop :=
  law.op.1 = root ∨ code root law.result

theorem equation_reindex {base : Signature J} {Label : Type m} (lookup : Label → base.Constructor)
    {i d} (law : Signature.Equation (OperationReindex.indexed base lookup) i d) (root : base.Constructor) :
    equation root (OperationReindex.equation base lookup law) ↔
      ∃ name, lookup name = root ∧ equation name law := by
  constructor
  · rintro (own | uses)
    · exact ⟨law.op.1, own, .inl rfl⟩
    · obtain ⟨name, found, used⟩ := (code_reindex base lookup law.result root).mp uses
      exact ⟨name, found, .inr used⟩
  · rintro ⟨name, found, own | uses⟩
    · exact .inl ((congrArg lookup own).trans found)
    · exact .inr ((code_reindex base lookup law.result root).mpr ⟨name, found, uses⟩)

theorem equation_image_iff {base : Signature J} {Label : Type m} (lookup : Label → base.Constructor)
    {i d} (written : Signature.Equation base i d) :
    (∃ original : Signature.Equation (OperationReindex.indexed base lookup) i d,
      OperationReindex.equation base lookup original = written) ↔
      ∀ root, equation root written → ∃ name, lookup name = root := by
  constructor
  · rintro ⟨original, rfl⟩ root used
    obtain ⟨name, found, _⟩ := (equation_reindex lookup original root).mp used
    exact ⟨name, found⟩
  · intro within
    obtain ⟨op, face, arrow, body⟩ := written
    obtain ⟨name, selected⟩ := within op.1 (.inl rfl)
    rcases recoverOperation base lookup op name selected with ⟨earlier, exactOperation⟩
    subst op
    let resolved := reconstruct base lookup body (fun root uses => within root (.inr uses))
    exact ⟨⟨earlier, face, arrow, resolved.val⟩,
      congrArg (Signature.Equation.mk (OperationReindex.operation base lookup earlier) face arrow) resolved.property⟩

open ProfileCompiler
open ProfileCompiler.Independent

section Raw

variable {SortLabel VarLabel Token Root Head : Type m}
  {table : Table SortLabel VarLabel Token Root Head}

/-- The independent source uses the actual selected raw lookup and
    visits only the input slots of that selected external instance. -/
def term (root : Root) : Term (J := J) table → Prop
  | .var _ => False
  | .restrict _ _ _ child => term root child
  | .project _ _ _ child => term root child
  | .call name args =>
    ∃ ref : table.RawReference name, ref.val.1 = root ∨ ∃ slot, term root (args ref slot)
termination_by structural body => body

private theorem raw_reference_unique {name : Table.HeadName (RootLabel := Head) (Token := Token)}
    (one two : table.RawReference name) : one = two :=
  Subtype.ext (Option.some.inj (one.property.symm.trans two.property))

variable {sorts : Names SortLabel J.Obj} (header : Table.Checked sorts table)

/-- Successful named scoping preserves and reflects dependency on
    each independently named constructor root. The proof follows the
    argument at the exact slot of the selected raw constructor. -/
theorem term_code {scope : DemandScope.{m,m,m} J} {variables : Names VarLabel scope.Variable}
    {raw : Term (J := J) table} {i d} {typed : Code header.signature scope i d}
    (found : DeclarativeRaw.Named.Reads variables (raw.lower header) typed) (root : Root) :
    term root raw ↔ code root typed := by
  induction raw generalizing i d typed with
  | var name =>
    rw [Term.lower] at found
    cases found
    exact Iff.rfl
  | restrict d e face child ih =>
    rw [Term.lower] at found
    cases found with
    | restrict _ found =>
      simpa only [term, code] using ih found
  | project i k arrow child ih =>
    rw [Term.lower] at found
    cases found with
    | project _ found =>
      simpa only [term, code] using ih found
  | call name args ih =>
    rw [Term.lower] at found
    cases found with
    | @call _ _ selected values reads =>
      let raw := header.rawReference selected
      let fit := header.inputFit selected.val
      change (∃ ref : table.RawReference name, ref.val.1 = root ∨ ∃ slot, term root (args ref slot)) ↔
        selected.val.1 = root ∨ ∃ slot, code root (values slot)
      constructor
      · rintro ⟨ref, own | ⟨slot, child⟩⟩
        · have identifies : ref = raw := raw_reference_unique ref raw
          subst ref
          exact .inl own
        · have identifies : ref = raw := raw_reference_unique ref raw
          subst ref
          let position := fit.encode slot
          have childAt : term root (args raw (fit.decode position)) :=
            (fit.decode_encode slot).symm ▸ child
          exact .inr ⟨position, (ih raw (fit.decode position) (reads position)).mp childAt⟩
      · rintro (own | ⟨slot, child⟩)
        · exact ⟨raw, .inl own⟩
        · exact ⟨raw, .inr ⟨fit.decode slot, (ih raw (fit.decode slot) (reads slot)).mpr child⟩⟩

def domains (root : Root) : ∀ {layout}, Domains (J := J) table layout → Prop
  | _, .empty => False
  | _, .extend priorBody _ fields =>
    domains root priorBody ∨ ∃ pos, optionUse (fun index => term root index.expected) (fields pos)

open PointwiseCompiler (DomainReading FieldReading printField)

private theorem field_context {prior : Arity J} {sort : J.Obj} {cube : Nat}
    {variables : Names VarLabel prior.scope.Variable} {raw : Option (Index (J := J) table)}
    (reading : FieldReading sort cube raw) {decoded : Option (IndexAt header.signature prior.scope sort cube)}
    (checked : DeclarativeRaw.Named.Telescope.FieldRead variables (printField header reading) decoded)
    (root : Root) :
    optionUse (fun field => term root field.expected) raw ↔
      optionUse (fun index => code root index.expected) decoded := by
  cases raw with
  | none =>
    cases checked
    exact Iff.rfl
  | some field =>
    cases checked with
    | present _ found =>
      exact term_code header found root

/-- The independently written dependency support is exactly the
    support in any successively checked dependent telescope. -/
theorem domains_reading_context {layout arity} {fits : Layout.Fits J layout arity} {body : Domains (J := J) table layout}
    (reading : DomainReading J table fits body) {decoded : Context header.signature arity}
    (checked : (reading.print header).Reads decoded) (root : Root) :
    domains root body ↔ context root decoded := by
  induction reading with
  | empty =>
    cases checked
    exact Iff.rfl
  | extend before fields ih =>
    cases checked with
    | extend earlier all =>
      exact or_congr (ih earlier) (exists_congr (fun pos => field_context header (fields pos) (all pos) root))

theorem domains_context (sortEq : DecidableEq J.Obj) {layout arity}
    (fit : Layout.Fits J layout arity) (written : Domains (J := J) table layout)
    {raw : DeclarativeRaw.Named.Telescope VarLabel header.names arity}
    {decoded : Context header.signature arity} (lowered : Domains.lower header sortEq Assembly.classical fit written = some raw)
    (checked : raw.Reads decoded) (root : Root) :
    domains root written ↔ context root decoded := by
  obtain ⟨read, exactRaw⟩ := DomainReading.reflect header sortEq fit written lowered
  subst raw
  exact domains_reading_context header read checked root

def rawEquation {i d} (root : Root) (raw : Independent.Equation (J := J) table i d) : Prop :=
  ∃ caller : table.RawReference raw.subject, caller.val.1 = root ∨ term root (raw.rhs caller)

def rawCellEndpoint (root : Root) (raw : Cell (J := J) table) (side : Bool) : Prop :=
  ∃ caller : table.RawReference raw.subject, caller.val.1 = root ∨ term root (raw.endpoint caller side)

open PointwiseCompiler (EquationReading)

theorem equation_checked_exact (sortEq : DecidableEq J.Obj) {i d} (raw : Independent.Equation (J := J) table i d)
    {named : DeclarativeRaw.Named.Equation VarLabel header.names i d} (lowered : raw.lower header sortEq = some named)
    (found : named.Checked) (root : Root) :
    rawEquation root raw ↔ equation root
      (⟨found.op.val, named.face found.op, named.arrow found.op, found.body.code⟩ :
        Signature.Equation header.signature i d) := by
  obtain ⟨reading, agrees⟩ := EquationReading.reflect header sortEq lowered
  subst named
  let caller := header.rawReference found.op
  have compared := term_code header (raw := raw.rhs caller) found.body.read root
  constructor
  · rintro ⟨ref, uses⟩
    have same := raw_reference_unique ref caller
    subst ref
    exact (or_congr Iff.rfl compared).mp uses
  · intro uses
    exact ⟨caller, (or_congr Iff.rfl compared).mpr uses⟩

/-- A checked cell is traced separately at each signed endpoint.
    The subject and all calls in the written endpoint remain visible. -/
theorem cell_endpoint_exact (raw : Cell (J := J) table) (found : (raw.lower header).Checked)
    (size : (header.signature.head found.op.val).cube = raw.dimension + 1) (root : Root) (side : Bool) :
    rawCellEndpoint root raw side ↔ equation root
      ((⟨size, fun here => (found.ends here).code⟩ :
        IdentityConstructor header.signature found.op.val raw.dimension).equation side) := by
  let caller := header.rawReference found.op
  have compared := term_code header (raw := raw.endpoint caller side) (found.ends side).read root
  constructor
  · rintro ⟨ref, uses⟩
    have same := raw_reference_unique ref caller
    subst ref
    exact (or_congr Iff.rfl compared).mp uses
  · intro uses
    exact ⟨caller, (or_congr Iff.rfl compared).mpr uses⟩

section Accepted

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sortEq : DecidableEq J.Obj} {source : Body (J := J) table}
  {named : DeclarativeRaw.Named.Source VarLabel header.names}
  {policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C}
  (lowered : source.lower header sortEq Assembly.classical = some named)
  (checked : named.Accepted policy)

include lowered in
theorem compiler_domains_exact (op : header.signature.Operation) (root : Root) :
    domains root (source.arguments (header.rawOperation op)) ↔ context root (checked.certificate.lower.domains.context op) := by
  obtain ⟨_, _, readAt, _, agrees⟩ := source.lower_exact header sortEq Assembly.classical lowered
  subst named
  exact domains_context header sortEq (header.inputFit op) _ (readAt op) (checked.named.arguments op).reads root

theorem compiler_index_exact {i d} (name : source.IndexLaw i d) (root : Root) :
    rawEquation root (source.index name) ↔ equation root
      (checked.certificate.lower.indexEquation (cast (AppendConstruction.acceptedIndexType lowered checked).symm name)) := by
  obtain ⟨_, _, _, readAt, agrees⟩ := source.lower_exact header sortEq Assembly.classical lowered
  subst named
  exact equation_checked_exact header sortEq (source.index name) (readAt ⟨i, d, name⟩) (checked.named.indices ⟨i, d, name⟩) root

theorem compiler_endpoint_exact (name : source.Identity) (root : Root) (side : Bool) :
    rawCellEndpoint root (source.identity name) side ↔ equation root
      (checked.certificate.lower.equation (.endpoint (cast (AppendConstruction.acceptedCellType lowered checked).symm name) side)) := by
  obtain ⟨_, _, _, _, agrees⟩ := source.lower_exact header sortEq Assembly.classical lowered
  subst named
  exact cell_endpoint_exact header (source.identity name) (checked.named.cells name) (checked.guards.2.2.1 name) root side

end Accepted

end Raw

section Ordered

open OrderedUnion (Catalogue StageOrder)

variable {Index : Type m} [StageOrder Index] (catalogue : Catalogue.{m,m} Index J)

set_option hygiene false in
local notation "Include(" bound ")" => (fun name : catalogue.Visible bound => name.val)

/-- A dependent context over the full signature comes from a specified
    earlier prefix exactly when all of its actually used roots were born there or earlier. -/
theorem context_at_iff {arity} (bound : Index) (written : Context catalogue.signature arity) :
    (∃ before : Context (catalogue.signatureAt bound) arity,
      OperationReindex.context catalogue.signature (Include(bound)) before = written) ↔
      ∀ root, context root written → root.1 ≤ bound := by
  refine (context_image_iff catalogue.signature (Include(bound)) written).trans ?_
  constructor
  · intro roots root uses
    obtain ⟨name, rfl⟩ := roots root uses
    exact name.property
  · intro roots root uses
    exact ⟨⟨root, roots root uses⟩, rfl⟩

/-- A law is available at a prefix exactly when its selected subject
    and every actual call in its scoped result are available there. -/
theorem equation_at_iff {i d} (bound : Index) (written : Signature.Equation catalogue.signature i d) :
    (∃ before : Signature.Equation (catalogue.signatureAt bound) i d,
      OperationReindex.equation catalogue.signature (Include(bound)) before = written) ↔
      ∀ root, equation root written → root.1 ≤ bound := by
  refine (equation_image_iff (Include(bound)) written).trans ?_
  constructor
  · intro roots root uses
    obtain ⟨name, rfl⟩ := roots root uses
    exact name.property
  · intro roots root uses
    exact ⟨⟨root, roots root uses⟩, rfl⟩

/-- In the actual union presentation every computed domain dependency
    is available at the birth of that operation, even across blocks. -/
theorem union_context_birth (written : OrderedUnion.Written catalogue)
    (op : catalogue.signature.Operation) (root : catalogue.signature.Constructor)
    (uses : context root (written.unionDomains.context op)) : root.1 ≤ catalogue.birth op :=
  (context_at_iff catalogue (catalogue.birth op) (written.unionDomains.context op)).mp
    ⟨written.domains op, rfl⟩ root uses

/-- Only genuine domain calls between different declaration blocks
    are edges. Same-block recursive equations are available at birth. -/
def acrossBlocks (written : OrderedUnion.Written catalogue)
    (needed caller : catalogue.signature.Constructor) : Prop :=
  needed.1 ≠ caller.1 ∧ ∃ choice : (catalogue.signature.declare caller).Instance,
    context needed (written.unionDomains.context ⟨caller, choice⟩)

/-- A well-founded strict birth order also makes the actual earlier
    block dependency relation well-founded. -/
theorem acrossBlocks_wellFounded (written : OrderedUnion.Written catalogue)
    (earlier : WellFounded (fun a b : Index => a ≤ b ∧ a ≠ b)) :
    WellFounded (acrossBlocks catalogue written) := by
  apply Subrelation.wf _ (InvImage.wf (fun root : catalogue.signature.Constructor => root.1) earlier)
  rintro needed caller ⟨different, choice, actual⟩
  exact ⟨union_context_birth catalogue written ⟨caller, choice⟩ needed actual, different⟩

end Ordered

section AcceptedBlocks

open OrderedUnion (Catalogue StageOrder)
open AppendConstruction.FiniteAppendTower (Stage)

variable {Index : Type m} [StageOrder Index]
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (blocks : Index → Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical)

set_option hygiene false in
local notation "CatalogueOfBlocks" => OrderedRawBlocks.catalogue blocks
set_option hygiene false in
local notation "Cumulative" => OrderedRawBlocks.written blocks

/-- In an independent accepted block the exact domain dependency in a
    cumulative prefix has the same original raw root and the same birth. -/
theorem compiled_domain_origin {birth n : Index} (before : birth ≤ n) (op : (blocks birth).signature.Operation)
    (root : (CatalogueOfBlocks).Visible n) :
    context root (((Cumulative).prefixDomains n).context
      ((CatalogueOfBlocks).includeOperation before
        (OperationReindex.operation (OrderedRawBlocks.signatureAt blocks birth) (OrderedRawBlocks.atBirthRoot blocks birth) op))) ↔
      ∃ rawRoot, (⟨birth, rawRoot⟩ : (CatalogueOfBlocks).signature.Constructor) = root.val ∧
        domains rawRoot ((blocks birth).body.arguments ((blocks birth).compiled.headers.rawOperation op)) := by
  rw [OrderedRawBlocks.domain_in_prefix blocks before op]
  let old := (blocks birth).written.domains.context op
  have atRaw := fun rawRoot => compiler_domains_exact (blocks birth).compiled.headers (blocks birth).compiled.bodyRead
    (blocks birth).compiled.result op rawRoot
  constructor
  · intro uses
    obtain ⟨there, forced, localUses⟩ := (context_reindex (OrderedRawBlocks.signatureAt blocks n)
      ((CatalogueOfBlocks).includeRoot before) _ root).mp uses
    obtain ⟨rawRoot, seen, selected⟩ := (context_reindex (OrderedRawBlocks.signatureAt blocks birth)
      (OrderedRawBlocks.atBirthRoot blocks birth) old there).mp localUses
    exact ⟨rawRoot, (congrArg (fun pos => pos.val) seen).trans (congrArg (fun pos => pos.val) forced), (atRaw rawRoot).mpr selected⟩
  · rintro ⟨rawRoot, arrives, selected⟩
    let there := OrderedRawBlocks.atBirthRoot blocks birth rawRoot
    exact (context_reindex (OrderedRawBlocks.signatureAt blocks n) ((CatalogueOfBlocks).includeRoot before) _ root).mpr
      ⟨there, Subtype.ext arrives, (context_reindex (OrderedRawBlocks.signatureAt blocks birth)
        (OrderedRawBlocks.atBirthRoot blocks birth) old there).mpr ⟨rawRoot, rfl, (atRaw rawRoot).mp selected⟩⟩

/-- Both an index equation and either signed cell endpoint keep exactly
    the roots occurring in their accepted birth clause. -/
theorem compiled_law_origin {birth n : Index} (before : birth ≤ n) {i d}
    (law : (blocks birth).written.Law i d) (root : (CatalogueOfBlocks).Visible n) :
    equation root (((Cumulative).presentationAt n).equation (OrderedRawBlocks.lawAt blocks before law)) ↔
      ∃ rawRoot, (⟨birth, rawRoot⟩ : (CatalogueOfBlocks).signature.Constructor) = root.val ∧
        equation rawRoot ((blocks birth).written.equation law) := by
  rw [OrderedRawBlocks.equation_at blocks before law]
  constructor
  · intro uses
    obtain ⟨there, forced, localUses⟩ := (equation_reindex (base := OrderedRawBlocks.signatureAt blocks n) ((CatalogueOfBlocks).includeRoot before) _ root).mp uses
    obtain ⟨rawRoot, seen, selected⟩ := (equation_reindex (base := OrderedRawBlocks.signatureAt blocks birth) (OrderedRawBlocks.atBirthRoot blocks birth) _ there).mp localUses
    exact ⟨rawRoot, (congrArg (fun pos => pos.val) seen).trans (congrArg (fun pos => pos.val) forced), selected⟩
  · rintro ⟨rawRoot, arrives, selected⟩
    let there := OrderedRawBlocks.atBirthRoot blocks birth rawRoot
    exact (equation_reindex (base := OrderedRawBlocks.signatureAt blocks n) ((CatalogueOfBlocks).includeRoot before) _ root).mpr
      ⟨there, Subtype.ext arrives, (equation_reindex (base := OrderedRawBlocks.signatureAt blocks birth) (OrderedRawBlocks.atBirthRoot blocks birth) _ there).mpr ⟨rawRoot, rfl, selected⟩⟩

theorem compiled_index_origin {birth n : Index} (before : birth ≤ n) {i d}
    (name : (blocks birth).body.IndexLaw i d) (root : (CatalogueOfBlocks).Visible n) :
    let original := cast (blocks birth).indexType.symm name
    equation root (((Cumulative).presentationAt n).equation (OrderedRawBlocks.lawAt blocks before (.index original))) ↔
      ∃ rawRoot, (⟨birth, rawRoot⟩ : (CatalogueOfBlocks).signature.Constructor) = root.val ∧
        rawEquation rawRoot ((blocks birth).body.index name) := by
  intro original
  apply (compiled_law_origin blocks before (.index original) root).trans
  apply exists_congr
  intro rawRoot
  exact and_congr Iff.rfl
    (compiler_index_exact (blocks birth).compiled.headers (blocks birth).compiled.bodyRead
      (blocks birth).compiled.result name rawRoot).symm

theorem compiled_endpoint_origin {birth n : Index} (before : birth ≤ n)
    (name : (blocks birth).body.Identity) (side : Bool) (root : (CatalogueOfBlocks).Visible n) :
    let original := cast (blocks birth).cellType.symm name
    equation root (((Cumulative).presentationAt n).equation (OrderedRawBlocks.lawAt blocks before (.endpoint original side))) ↔
      ∃ rawRoot, (⟨birth, rawRoot⟩ : (CatalogueOfBlocks).signature.Constructor) = root.val ∧
        rawCellEndpoint rawRoot ((blocks birth).body.identity name) side := by
  intro original
  apply (compiled_law_origin blocks before (.endpoint original side) root).trans
  apply exists_congr
  intro rawRoot
  exact and_congr Iff.rfl
    (compiler_endpoint_exact (blocks birth).compiled.headers (blocks birth).compiled.bodyRead
      (blocks birth).compiled.result name rawRoot side).symm

end AcceptedBlocks

end DependencyProvenance

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
