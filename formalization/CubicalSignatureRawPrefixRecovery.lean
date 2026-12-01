import CubicalSignatureRawDependencyProvenance
import CubicalSignatureIndependentRawMergeAlignment

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

open Signature
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names Raw Reads)

universe m

namespace HeaderInclusion

variable {J : SortCategory.{m,m}}
  {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {target : Table SortLabel VarLabel Token New NewLabel} {sorts : Names SortLabel J.Obj}
  (header : Table.Checked sorts target)
  (names : Names OldLabel Old) (root : Old → New) (label : OldLabel → NewLabel)
  (namesRead : ∀ name, target.names.lookup (label name) = (names.lookup name).map root)

set_option hygiene false in
local notation "Before" => checked header names root
set_option hygiene false in
local notation "RawIn" => rawInclusion (target := target) names root label namesRead
set_option hygiene false in
local notation "Send" => send header names root label namesRead
set_option hygiene false in
local notation "Pull" => pull header names root label namesRead
set_option hygiene false in
local notation "Named" => namedTerm header names root label namesRead

/-- Reflect a successful named scope check from the larger header
    to the smaller header at the exact original written term. -/
theorem named_reads_reflect {scope : DemandScope.{m,m,m} J} {vars : Names VarLabel scope.Variable}
    {i d} (raw : Raw VarLabel (Before).names) {decoded : Code header.signature scope i d}
    (found : Reads vars (Named raw) decoded) :
    ∃ original : Code (Before).signature scope i d, Reads vars raw original ∧
      OperationReindex.code header.signature root original = decoded := by
  induction raw generalizing i d decoded with
  | var token =>
    rw [namedTerm] at found
    cases found with
    | var _ pos reference => exact ⟨.var pos, .var token pos reference, rfl⟩
  | restrict before after face body ih =>
    rw [namedTerm] at found
    cases found with
    | restrict _ checked =>
      obtain ⟨original, localRead, rfl⟩ := ih checked
      exact ⟨.restrict face original, .restrict face localRead, rfl⟩
  | project before after arrow body ih =>
    rw [namedTerm] at found
    cases found with
    | project _ checked =>
      obtain ⟨original, localRead, rfl⟩ := ih checked
      exact ⟨.project arrow original, .project arrow localRead, rfl⟩
  | call name args ih =>
    rw [namedTerm] at found
    cases found with
    | @call _ _ selected codes accepted =>
      generalize right : Pull selected = original
      have exactHead : Send original = selected := right ▸ send_pull header names root label namesRead selected
      clear right
      subst selected
      have child (pos : ((Before).signature.head original.val).inputs.scope.Variable) :
          ∃ back : Code (Before).signature scope (((Before).signature.head original.val).inputs.scope.sort pos)
            (((Before).signature.head original.val).inputs.scope.cube pos),
            Reads vars (args original pos) back ∧ OperationReindex.code header.signature root back = codes pos := by
        have read := accepted pos
        change Reads vars (Named (args (Pull (Send original)) (slot header names root label namesRead (Send original) pos))) (codes pos) at read
        rw [named_argument header names root label namesRead args original pos] at read
        exact ih original pos read
      refine ⟨.apply original.val (fun pos => Classical.choose (child pos)),
          .call original (fun pos => (Classical.choose_spec (child pos)).1), ?_⟩
      exact congrArg (Code.apply (typed header names root original.val)) (funext fun pos => (Classical.choose_spec (child pos)).2)

theorem raw_reads_reflect {scope : DemandScope.{m,m,m} J} {vars : Names VarLabel scope.Variable}
    {i d} (raw : Term (J := J) (table (target := target) names root)) {decoded : Code header.signature scope i d}
    (found : Reads vars (((RawIn).term raw).lower header) decoded) :
    ∃ original : Code (Before).signature scope i d, Reads vars (raw.lower Before) original ∧
      OperationReindex.code header.signature root original = decoded :=
  named_reads_reflect header names root label namesRead _ ((lower_term header names root label namesRead raw) ▸ found)

private theorem same_reference {H O : Type m} (known : Names H O) {name}
    (one two : known.Reference name) : one = two :=
  Subtype.ext (Option.some.inj (((known.exact _ _).mpr one.property).symm.trans ((known.exact _ _).mpr two.property)))

def observation {sig : Signature J} {H : Type m} {known : Names H sig.Operation} {i d}
    {raw : DeclarativeRaw.Named.Equation VarLabel known i d} (read : raw.Checked) : Signature.Equation sig i d :=
  ⟨read.op.val, raw.face read.op, raw.arrow read.op, read.body.code⟩

open PointwiseCompiler (EquationReading)

/-- Reflect the whole indexed law, including its chosen subject and
    exact signed observation, through a literal raw header inclusion. -/
theorem equation_reflect (sortEq : DecidableEq J.Obj) {i d}
    (raw : Equation (J := J) (table (target := target) names root) i d)
    {printed : DeclarativeRaw.Named.Equation VarLabel header.names i d}
    (lowered : ((RawIn).equation raw).lower header sortEq = some printed) (found : printed.Checked) :
    ∃ earlier : EquationReading Before raw, ∃ accepted : (earlier.print Before).Checked,
      OperationReindex.equation header.signature root (observation accepted) = observation found := by
  obtain ⟨⟨selected, shape⟩, agrees⟩ := EquationReading.reflect header sortEq lowered
  subst printed
  obtain ⟨caller, proof⟩ := found
  have actual : caller = selected := same_reference header.names caller selected
  subst caller
  generalize goesBack : Pull selected = prior
  have reaches : Send prior = selected := goesBack ▸ send_pull header names root label namesRead selected
  clear goesBack
  subst selected
  let earlier : EquationReading Before raw := ⟨prior, shape⟩
  let written := raw.rhs ((Before).rawReference prior)
  have speaks : Reads (((Before).inputFit prior.val).bindings (raw.names ((Before).rawReference prior)))
      (((RawIn).term written).lower header) proof.code := by
    have before := proof.read
    change Reads ((header.inputFit (Send prior).val).bindings
      ((RawIn).bindings raw.names (header.rawReference (Send prior))))
      (((RawIn).term (raw.rhs ((RawIn).pull (header.rawReference (Send prior))))).lower header) proof.code at before
    erw [raw_bindings_send header names root label namesRead raw.names prior,
      raw_pull_send header names root label namesRead prior] at before
    exact before
  obtain ⟨localCode, localRead, exactCode⟩ := raw_reads_reflect header names root label namesRead written speaks
  let accepted : (earlier.print Before).Checked := ⟨prior, ⟨localCode, localRead⟩⟩
  refine ⟨earlier, accepted, ?_⟩
  change Signature.Equation.mk (typed header names root prior.val) shape.restrict shape.project
    (OperationReindex.code header.signature root localCode) =
      Signature.Equation.mk (typed header names root prior.val) shape.restrict shape.project proof.code
  exact congrArg (Signature.Equation.mk (typed header names root prior.val) shape.restrict shape.project) exactCode

abbrev CellData (sig : Signature J) := Σ d : Nat, Σ op, IdentityConstructor sig op d

def cellData {sig : Signature J} {H : Type m} {heads : Names H sig.Operation} {d}
    (printed : DeclarativeRaw.Named.Cell VarLabel heads d) (found : printed.Checked)
    (size : (sig.head found.op.val).cube = d + 1) : CellData sig :=
  ⟨d, found.op.val, ⟨size, fun side => (found.ends side).code⟩⟩

def reindexCell (base : Signature J) {Label : Type m} (lookup : Label → base.Constructor)
    (data : CellData (OperationReindex.indexed base lookup)) : CellData base :=
  ⟨data.1, OperationReindex.cellData base lookup data.2⟩

/-- Both endpoint checks descend to the same actual earlier subject. -/
theorem cell_reflect
    (raw : Cell (J := J) (table (target := target) names root))
    (found : (((RawIn).cell raw).lower header).Checked)
    (size : (header.signature.head found.op.val).cube = raw.dimension + 1) :
    ∃ earlier : (raw.lower Before).Checked,
      ∃ priorSize : ((Before).signature.head earlier.op.val).cube = raw.dimension + 1,
        reindexCell header.signature root (cellData (raw.lower Before) earlier priorSize) =
          cellData (((RawIn).cell raw).lower header) found size := by
  obtain ⟨selected, observed⟩ := found
  generalize goesBack : Pull selected = prior
  have reaches : Send prior = selected := goesBack ▸ send_pull header names root label namesRead selected
  clear goesBack
  subst selected
  have backs (side : Bool) := by
    let written := raw.endpoint ((Before).rawReference prior) side
    have speaks : Reads (((Before).inputFit prior.val).bindings (raw.names ((Before).rawReference prior)))
        (((RawIn).term written).lower header) (observed side).code := by
      have before := (observed side).read
      change Reads ((header.inputFit (Send prior).val).bindings
        ((RawIn).bindings raw.names (header.rawReference (Send prior))))
        (((RawIn).term (raw.endpoint ((RawIn).pull (header.rawReference (Send prior))) side)).lower header) _ at before
      erw [raw_bindings_send header names root label namesRead raw.names prior,
        raw_pull_send header names root label namesRead prior] at before
      exact before
    exact raw_reads_reflect header names root label namesRead written speaks
  let earlier : (raw.lower Before).Checked := ⟨prior, fun side =>
    ⟨Classical.choose (backs side), (Classical.choose_spec (backs side)).1⟩⟩
  refine ⟨earlier, size, ?_⟩
  apply congrArg (Sigma.mk raw.dimension)
  apply congrArg (Sigma.mk (typed header names root prior.val))
  apply congrArg (IdentityConstructor.mk size)
  funext side
  exact (Classical.choose_spec (backs side)).2

end HeaderInclusion

namespace RawPrefixRecovery

variable {J : SortCategory.{m,m}}
  {SortLabel VarLabel Token Root Label : Type m}
  {whole : Table SortLabel VarLabel Token Root Label} (visible : Root → Prop)

def StableName (name : Label) : Prop :=
  ∀ root, whole.names.lookup name = some root → visible root

variable (whole)

private def prefixNames : Names {label : Label // StableName (whole := whole) visible label} {root : Root // visible root} where
  denotes label root := whole.names.denotes label.val root.val
  lookup label := (whole.names.lookup label.val).attach.map fun present =>
    ⟨present.val, label.property present.val present.property⟩
  exact label root := by
    constructor
    · intro found
      obtain ⟨requested, _, chosen⟩ := Option.map_eq_some_iff.mp found
      exact (whole.names.exact _ _).mp (requested.property.trans (congrArg (fun found : {root : Root // visible root} =>
        some found.val) chosen))
    · intro found
      let shape := (whole.names.exact _ _).mpr found
      rw [Option.attach_eq_some _ ⟨root.val, shape⟩]
      rfl

private theorem prefixLookup (name : {label : Label // StableName (whole := whole) visible label}) :
    whole.names.lookup name.val = ((prefixNames whole visible).lookup name).map Subtype.val := by
  change whole.names.lookup name.val =
    ((whole.names.lookup name.val).attach.map (fun found =>
      (⟨found.val, name.property found.val found.property⟩ : {root : Root // visible root}))).map Subtype.val
  rw [Option.map_map]
  exact (Option.attach_map_subtype_val _).symm

/-- Prefix declarations retain the exact profiles of selected roots. -/
def table : Table SortLabel VarLabel Token {root : Root // visible root}
    {label : Label // StableName (whole := whole) visible label} :=
  HeaderInclusion.table (target := whole) (prefixNames whole visible) Subtype.val

def inclusion : RawInclusion (table whole visible) whole :=
  HeaderInclusion.rawInclusion (target := whole) (prefixNames whole visible) Subtype.val Subtype.val (prefixLookup whole visible)

variable {sorts : Names SortLabel J.Obj}

def checkedHeader (header : Table.Checked sorts whole) : Table.Checked sorts (table whole visible) :=
  HeaderInclusion.checked header (prefixNames whole visible) Subtype.val

private theorem raw_root_lookup {head : Table.HeadName (RootLabel := Label) (Token := Token)}
    (selected : whole.RawReference head) : whole.names.lookup head.1 = some selected.val.1 := by
  have found := selected.property
  unfold Table.rawLookup at found
  obtain ⟨root, chosen, external⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨instanceName, _, paired⟩ := Option.map_eq_some_iff.mp external
  exact chosen.trans (congrArg (fun op : whole.RawOperation => some op.1) paired)

private theorem name_of_visible {head : Table.HeadName (RootLabel := Label) (Token := Token)}
    (selected : whole.RawReference head) (admitted : visible selected.val.1) :
    StableName (whole := whole) visible head.1 :=
  fun root chosen => show visible root from Option.some.inj ((raw_root_lookup whole selected).symm.trans chosen) ▸ admitted

private theorem raw_reference_unique {head : Table.HeadName (RootLabel := Label) (Token := Token)}
    (one two : whole.RawReference head) : one = two :=
  Subtype.ext (Option.some.inj (one.property.symm.trans two.property))

/-- At each actual call a raw constructor instance is resolved within
    the prefix, and all its retained arguments satisfy the same rule. -/
def Supported : Term (J := J) whole → Prop
  | .var _ => True
  | .restrict _ _ _ child => Supported child
  | .project _ _ _ child => Supported child
  | .call head args => ∃ selected : whole.RawReference head, visible selected.val.1 ∧ ∀ slot, Supported (args selected slot)
termination_by structural body => body

theorem supported_of_checked (header : Table.Checked sorts whole)
    {scope : DemandScope.{m,m,m} J} {variables : Names VarLabel scope.Variable}
    {raw : Term (J := J) whole} {i d} {typed : Code header.signature scope i d}
    (found : Reads variables (raw.lower header) typed)
    (within : ∀ root, DependencyProvenance.term root raw → visible root) :
    Supported whole visible raw := by
  induction raw generalizing i d typed with
  | var _ => exact True.intro
  | restrict d e face child ih =>
    rw [Term.lower] at found
    cases found with
    | restrict _ checked =>
      exact ih checked within
  | project i k arrow child ih =>
    rw [Term.lower] at found
    cases found with
    | project _ checked =>
      exact ih checked within
  | call head args ih =>
    rw [Term.lower] at found
    cases found with
    | @call _ _ selected codes accepted =>
      let ref := header.rawReference selected
      let fit := header.inputFit selected.val
      refine ⟨ref, within ref.val.1 ⟨ref, .inl rfl⟩, fun slot => ?_⟩
      let typedSlot := fit.encode slot
      have rootDependencies : ∀ root, DependencyProvenance.term root (args ref (fit.decode typedSlot)) → visible root :=
        fun root used => within root ⟨ref, .inr ⟨_, used⟩⟩
      exact fit.decode_encode slot ▸ ih ref (fit.decode typedSlot) (accepted typedSlot) rootDependencies

set_option hygiene false in
local notation "Smaller" => table whole visible
set_option hygiene false in
local notation "Embed" => inclusion whole visible
set_option hygiene false in
local notation "Ready" => Supported whole visible

private theorem argument_congruent {name : Table.HeadName (RootLabel := Label) (Token := Token)}
    (args : ∀ ref : whole.RawReference name, (whole.rawLayout ref.val).Slot → Term (J := J) whole)
    {first next : whole.RawReference name} {pos : (whole.rawLayout first.val).Slot} {other : (whole.rawLayout next.val).Slot}
    (same : first = next) (position : HEq pos other) : args first pos = args next other := by
  cases same
  exact congrArg (args first) (eq_of_heq position)

/-- Recover the original raw syntax in the prefix, with all argument
    functions transported along actual raw reference and slot maps. -/
noncomputable def recover : (raw : Term (J := J) whole) → Ready raw → Term (J := J) Smaller
  | .var name, _ => .var name
  | .restrict d e face child, proof => .restrict d e face (recover child proof)
  | .project i k arrow child, proof => .project i k arrow (recover child proof)
  | .call head args, proof =>
    let picked := Classical.choose proof
    let stays := Classical.choose_spec proof
    let name : {name : Label // StableName (whole := whole) visible name} :=
      ⟨head.1, name_of_visible whole visible picked stays.1⟩
    .call (name, head.2) fun ref place =>
      let included : whole.RawReference head := (Embed).includeReference ref
      recover (args included place) (by
        have same := raw_reference_unique whole picked included
        have reads := congrArg (fun selected : whole.RawReference head => ∀ slot, Ready (args selected slot)) same
        exact (Eq.mp reads stays.2) place)
termination_by structural raw _ => raw

/-- Reinclusion preserves the entire independently written term, in
    particular the dependency of the original argument function on its raw slot. -/
theorem recover_exact (raw : Term (J := J) whole) (proof : Ready raw) :
    (Embed).term (recover whole visible raw proof) = raw := by
  induction raw with
  | var name => rfl
  | restrict d e face child ih => exact congrArg (Term.restrict d e face) (ih proof)
  | project i k arrow child ih => exact congrArg (Term.project i k arrow) (ih proof)
  | call head args ih =>
    rw [recover, RawInclusion.term]
    apply congrArg (Term.call head)
    funext ref place
    let localRef := (Embed).pull ref
    let included := (Embed).includeReference localRef
    let location := (Embed).slot ref place
    have exactRef : included = ref := Subtype.ext ((Embed).pull_exact ref)
    have samePlace : HEq location place := cast_heq _ _
    exact (ih included location _).trans (argument_congruent whole args exactRef samePlace)

/-- Recover both a raw term and its verified reading. The original
    successful typing and the exact root support are the only premises. -/
theorem recover_checked (header : Table.Checked sorts whole)
    {scope : DemandScope.{m,m,m} J} {variables : Names VarLabel scope.Variable}
    {raw : Term (J := J) whole} {i d} {typed : Code header.signature scope i d}
    (found : Reads variables (raw.lower header) typed)
    (within : ∀ root, DependencyProvenance.term root raw → visible root) :
    ∃ earlier : Term (J := J) Smaller, (Embed).term earlier = raw ∧
      ∃ localCode : Code (checkedHeader whole visible header).signature scope i d,
        Reads variables (earlier.lower (checkedHeader whole visible header)) localCode ∧
          OperationReindex.code header.signature (fun name : {root : Root // visible root} => name.val) localCode = typed := by
  let proof := supported_of_checked whole visible header found within
  let earlier := recover whole visible raw proof
  have included : (Embed).term earlier = raw := recover_exact whole visible raw proof
  have readsBack : Reads variables (((Embed).term earlier).lower header) typed := included.symm ▸ found
  exact ⟨earlier, included, HeaderInclusion.raw_reads_reflect header (prefixNames whole visible) Subtype.val Subtype.val
    (prefixLookup whole visible) earlier readsBack⟩

section DomainClause

open PointwiseCompiler (FieldReading DomainReading printField)

variable (header : Table.Checked sorts whole)

set_option hygiene false in
local notation "Before" => checkedHeader whole visible header
set_option hygiene false in
local notation "Keep" => (fun name : {root : Root // visible root} => name.val)

private def usesField (root : Root) : Option (Index (J := J) whole) → Prop
  | none => False
  | some field => DependencyProvenance.term root field.expected

private structure RecoveredField {prior : Arity J} {sort dim} (variables : Names VarLabel prior.scope.Variable)
    (raw : Option (Index (J := J) whole)) (typed : Option (IndexAt header.signature prior.scope sort dim)) where
  body : Option (Index (J := J) Smaller)
  reading : FieldReading sort dim body
  context : Option (IndexAt (Before).signature prior.scope sort dim)
  scopedField : DeclarativeRaw.Named.Telescope.FieldRead variables (printField Before reading) context
  exactBody : body.map (Embed).index = raw
  exactContext : context.map (OperationReindex.index header.signature Keep) = typed

private theorem recover_field {prior : Arity J} {sort dim} {variables : Names VarLabel prior.scope.Variable}
    {raw : Option (Index (J := J) whole)} {typed : Option (IndexAt header.signature prior.scope sort dim)}
    (read : FieldReading sort dim raw)
    (found : DeclarativeRaw.Named.Telescope.FieldRead variables (printField header read) typed)
    (within : ∀ root, usesField whole root raw → visible root) :
    Nonempty (RecoveredField whole visible header variables raw typed) := by
  cases raw with
  | none =>
    cases found
    exact ⟨⟨none, PUnit.unit, none, .absent, rfl, rfl⟩⟩
  | some field =>
    cases found with
    | present _ scopedField =>
      obtain ⟨earlier, exactSource, localCode, localRead, exactCode⟩ :=
        recover_checked whole visible header scopedField (fun root used => within root used)
      let body : Index (J := J) Smaller := ⟨field.parent, field.dimension, field.observe, earlier⟩
      let printed : DeclarativeRaw.Named.IndexDecl VarLabel (Before).names prior sort dim :=
        ⟨field.parent, field.dimension, read.project, read.restrict, earlier.lower Before⟩
      refine ⟨⟨some body, read, some (printed.lower localCode), .present printed localRead, ?_, ?_⟩⟩
      · exact congrArg some (congrArg (Index.mk field.parent field.dimension field.observe) exactSource)
      · exact congrArg some (congrArg (IndexAt.mk field.parent field.dimension read.project read.restrict) exactCode)

/-- The smaller raw telescope, all original binders and field-presence
    tags, and the smaller reading whose decoded context includes exactly. -/
structure RecoveredDomain {layout arity} (fit : Layout.Fits J layout arity)
    (raw : Domains (J := J) whole layout) (typed : Context header.signature arity) where
  body : Domains (J := J) Smaller layout
  reading : DomainReading J Smaller fit body
  context : Context (Before).signature arity
  checked : (reading.print Before).Reads context
  exactBody : (Embed).domains body = raw
  exactContext : OperationReindex.context header.signature Keep context = typed

private theorem recover_domain_reading {layout arity} {fit : Layout.Fits J layout arity}
    {raw : Domains (J := J) whole layout} {typed : Context header.signature arity}
    (read : DomainReading J whole fit raw) (accepted : (read.print header).Reads typed)
    (within : ∀ root, DependencyProvenance.domains root raw → visible root) :
    Nonempty (RecoveredDomain whole visible header fit raw typed) := by
  induction read with
  | empty =>
    cases accepted
    exact ⟨⟨.empty, .empty, .empty, .empty, rfl, rfl⟩⟩
  | @extend layout prior I sort cube fits earlier names fields before reads ih =>
    cases accepted with
    | extend priorAccepted actual =>
      obtain ⟨previous⟩ := ih priorAccepted (fun root used => within root (.inl used))
      let each := fun pos => Classical.choice
        (recover_field whole visible header (reads pos) (actual pos) (fun root used => by
          apply within root
          refine .inr ⟨pos, ?_⟩
          cases exactField : fields pos <;> rw [exactField] at used <;> exact used))
      refine ⟨⟨.extend previous.body names (fun pos => (each pos).body),
        .extend previous.reading (fun pos => (each pos).reading),
        .extend previous.context (fun pos => (each pos).context),
        .extend previous.checked (fun pos => (each pos).scopedField), ?_, ?_⟩⟩
      · change Domains.extend ((Embed).domains previous.body) names _ = Domains.extend earlier names fields
        rw [previous.exactBody]
        exact congrArg (Domains.extend earlier names) (funext fun pos => (each pos).exactBody)
      · change Context.extend (OperationReindex.context header.signature Keep previous.context) _ = Context.extend _ _
        rw [previous.exactContext]
        exact congrArg (Context.extend _) (funext fun pos => (each pos).exactContext)

/-- Actual complete scoping of a dependent raw domain descends to the
    supported roots and replays there with its exact context. -/
theorem recover_checked_domain (sortEq : DecidableEq J.Obj)
    {layout arity} (fit : Layout.Fits J layout arity)
    (raw : Domains (J := J) whole layout) {named : DeclarativeRaw.Named.Telescope VarLabel header.names arity}
    (lowered : Domains.lower header sortEq Assembly.classical fit raw = some named)
    {typed : Context header.signature arity} (found : named.Reads typed)
    (within : ∀ root, DependencyProvenance.domains root raw → visible root) :
    ∃ earlier : RecoveredDomain whole visible header fit raw typed,
      Domains.lower Before sortEq Assembly.classical fit earlier.body = some (earlier.reading.print Before) ∧
      ∃ accepted : DeclarativeRaw.Named.Telescope.Checked (earlier.reading.print Before),
        DeclarativeRaw.Named.Telescope.check sortEq Assembly.classical (earlier.reading.print Before) = some accepted ∧
          accepted.context = earlier.context := by
  obtain ⟨reading, agrees⟩ := DomainReading.reflect header sortEq fit raw lowered
  subst named
  obtain ⟨earlier⟩ := recover_domain_reading whole visible header reading found within
  exact ⟨earlier, earlier.reading.lower Before sortEq,
    DeclarativeRaw.Named.Telescope.check_of_reads sortEq Assembly.classical Assembly.classical_complete earlier.checked⟩

section AcceptedSource

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (sortEq : DecidableEq J.Obj) (original : Body (J := J) whole)
  {policy : ∀ checked : Table.Checked sorts whole, DeclarativeRaw.Named.Source.GuardPolicy (sig := checked.signature) C}
  (compiled : Compiled original sortEq Assembly.classical policy)

set_option hygiene false in
local notation "PrefixHeader" => checkedHeader whole visible compiled.headers

set_option hygiene false in
local notation "Expanded(" op ")" => OperationReindex.operation compiled.headers.signature Keep op

private theorem actual_argument_lower (op : compiled.headers.signature.Operation) :
    Domains.lower compiled.headers sortEq Assembly.classical (compiled.headers.inputFit op)
      (original.arguments (compiled.headers.rawOperation op)) = some (compiled.named.arguments op) := by
  obtain ⟨_, _, each, _, agrees⟩ := original.lower_exact compiled.headers sortEq Assembly.classical compiled.bodyRead
  exact (each op).trans (congrArg (fun body => some (body.arguments op)) agrees.symm)

/-- Recover at once all actual constructor declarations in the smaller
    header, including each independent external choice. Only the raw
    dependency closure of their domains is required. -/
theorem compiler_domains_recover
    (within : ∀ (op : (PrefixHeader).signature.Operation) root,
      DependencyProvenance.domains root
        (original.arguments (compiled.headers.rawOperation (Expanded(op)))) → visible root) :
    ∃ earlier : ∀ op : (PrefixHeader).signature.Operation,
      RecoveredDomain whole visible compiled.headers (compiled.headers.inputFit (Expanded(op)))
        (original.arguments (compiled.headers.rawOperation (Expanded(op))))
        (compiled.result.certificate.lower.domains.context (Expanded(op))),
      ∀ op, Domains.lower (PrefixHeader) sortEq Assembly.classical (compiled.headers.inputFit (Expanded(op)))
          (earlier op).body = some ((earlier op).reading.print PrefixHeader) ∧
        ∃ accepted : DeclarativeRaw.Named.Telescope.Checked ((earlier op).reading.print PrefixHeader),
          DeclarativeRaw.Named.Telescope.check sortEq Assembly.classical ((earlier op).reading.print PrefixHeader) =
            some accepted ∧ accepted.context = (earlier op).context := by
  let evidence (op : (PrefixHeader).signature.Operation) :=
    recover_checked_domain whole visible compiled.headers sortEq (compiled.headers.inputFit (Expanded(op)))
      (original.arguments (compiled.headers.rawOperation (Expanded(op)))) (actual_argument_lower whole sortEq original compiled _)
      (compiled.result.named.arguments (Expanded(op))).reads (within op)
  exact ⟨fun op => Classical.choose (evidence op), fun op => Classical.choose_spec (evidence op)⟩

end AcceptedSource

end DomainClause

section IndexedClause

open PointwiseCompiler (EquationReading)

variable (header : Table.Checked sorts whole)

set_option hygiene false in
local notation "Before" => checkedHeader whole visible header
set_option hygiene false in
local notation "Keep" => (fun name : {root : Root // visible root} => name.val)

private theorem follows {A : Type m} {B : A → Type m} (data : ∀ input, B input)
    {one two : A} (same : one = two) : HEq (data one) (data two) := by
  cases same
  rfl

private theorem include_pull {head : Table.HeadName (RootLabel := {label : Label // StableName (whole := whole) visible label})
    (Token := Token)} (ref : whole.RawReference ((Embed).name head)) :
    (Embed).includeReference ((Embed).pull ref) = ref :=
  Subtype.ext ((Embed).pull_exact ref)

private theorem bindings_exact
    {head : Table.HeadName (RootLabel := {label : Label // StableName (whole := whole) visible label}) (Token := Token)}
    (data : ∀ ref : whole.RawReference ((Embed).name head), Names VarLabel (whole.rawLayout ref.val).Slot)
    (ref : whole.RawReference ((Embed).name head)) :
    (Embed).bindings (fun ref => data ((Embed).includeReference ref)) ref = data ref := by
  exact eq_of_heq ((cast_heq _ _).trans (follows data (include_pull whole visible ref)))

private theorem equation_fields {i d} (raw : Equation (J := J) whole i d)
    {names : ∀ ref : whole.RawReference raw.subject, Names VarLabel (whole.rawLayout ref.val).Slot}
    {rhs : whole.RawReference raw.subject → Term (J := J) whole}
    (binds : names = raw.names) (body : rhs = raw.rhs) :
    (⟨raw.subject, raw.observe, names, rhs⟩ : Equation whole i d) = raw := by
  cases binds
  cases body
  rfl

/-- Recover the whole checked raw index clause at the selected subject.
    Its binders, signed observation and right-hand side reinclude literally. -/
theorem recover_checked_index (sortEq : DecidableEq J.Obj) {i d}
    (raw : Equation (J := J) whole i d)
    {printed : DeclarativeRaw.Named.Equation VarLabel header.names i d}
    (lowered : raw.lower header sortEq = some printed) (found : printed.Checked)
    (within : ∀ root, DependencyProvenance.rawEquation root raw → visible root) :
    ∃ prior : Equation (J := J) Smaller i d, (Embed).equation prior = raw ∧
      ∃ reading : EquationReading Before prior, ∃ accepted : (reading.print Before).Checked,
        prior.lower Before sortEq = some (reading.print Before) ∧
        (reading.print Before).check sortEq Assembly.classical = some accepted ∧
        OperationReindex.equation header.signature Keep (HeaderInclusion.observation accepted) =
          HeaderInclusion.observation found := by
  obtain ⟨looked, exactPrinted⟩ := EquationReading.reflect header sortEq lowered
  subst printed
  let ref : whole.RawReference raw.subject := header.rawReference found.op
  let allows := name_of_visible whole visible ref (within ref.val.1 ⟨ref, .inl rfl⟩)
  let head : Table.HeadName (RootLabel := {label : Label // StableName (whole := whole) visible label}) (Token := Token) :=
    (⟨raw.subject.1, allows⟩, raw.subject.2)
  have keeps : ∀ selected : whole.RawReference raw.subject, Ready (raw.rhs selected) := by
    intro selected
    have uses : Ready (raw.rhs ref) := supported_of_checked whole visible header found.body.read
      (fun root used => within root ⟨ref, .inr used⟩)
    exact (raw_reference_unique whole ref selected) ▸ uses
  let prior : Equation (J := J) Smaller i d :=
    ⟨head, raw.observe, (fun selected => raw.names ((Embed).includeReference selected)),
      fun selected => recover whole visible (raw.rhs ((Embed).includeReference selected)) (keeps ((Embed).includeReference selected))⟩
  have exactBody : (Embed).equation prior = raw := by
    apply equation_fields whole raw
    · funext selected
      exact bindings_exact whole visible (head := head) raw.names selected
    · funext selected
      let there := (Embed).includeReference ((Embed).pull selected)
      exact (recover_exact whole visible (raw.rhs there) (keeps there)).trans
        (congrArg raw.rhs (include_pull whole visible selected))
  have loweredAgain : ((Embed).equation prior).lower header sortEq = some (looked.print header) :=
    exactBody.symm ▸ lowered
  obtain ⟨reading, accepted, exactCode⟩ := HeaderInclusion.equation_reflect header (prefixNames whole visible) Subtype.val
    Subtype.val (prefixLookup whole visible) sortEq prior loweredAgain found
  exact ⟨prior, exactBody, reading, accepted, reading.lower Before sortEq,
    (reading.print Before).check_replay sortEq Assembly.classical Assembly.classical_complete accepted, exactCode⟩

private theorem cell_fields (raw : Cell (J := J) whole)
    {names : ∀ ref : whole.RawReference raw.subject, Names VarLabel (whole.rawLayout ref.val).Slot}
    {ends : whole.RawReference raw.subject → Bool → Term (J := J) whole}
    (binds : names = raw.names) (body : ends = raw.endpoint) :
    (⟨raw.subject, raw.dimension, names, ends⟩ : Cell (J := J) whole) = raw := by
  cases binds
  cases body
  rfl

private theorem cell_observation_retag {first next : Cell (J := J) whole} (same : first = next)
    (accepted : (next.lower header).Checked)
    (dimension : (header.signature.head accepted.op.val).cube = next.dimension + 1) :
    ∃ previous : (first.lower header).Checked,
      ∃ size : (header.signature.head previous.op.val).cube = first.dimension + 1,
        HeaderInclusion.cellData (first.lower header) previous size = HeaderInclusion.cellData (next.lower header) accepted dimension := by
  cases same
  exact ⟨accepted, dimension, rfl⟩

/-- Recover a complete raw cell with both signed endpoints, run its
    smaller scope checker and preserve the full typed cell bundle. -/
theorem recover_checked_cell (sortEq : DecidableEq J.Obj) (raw : Cell (J := J) whole)
    (found : (raw.lower header).Checked)
    (size : (header.signature.head found.op.val).cube = raw.dimension + 1)
    (within : ∀ (root : Root) side, DependencyProvenance.rawCellEndpoint root raw side → visible root) :
    ∃ prior : Cell (J := J) Smaller, (Embed).cell prior = raw ∧
      ∃ accepted : (prior.lower Before).Checked,
        (prior.lower Before).check sortEq Assembly.classical = some accepted ∧
        ∃ priorSize : ((Before).signature.head accepted.op.val).cube = prior.dimension + 1,
          HeaderInclusion.reindexCell header.signature Keep (HeaderInclusion.cellData (prior.lower Before) accepted priorSize) =
            HeaderInclusion.cellData (raw.lower header) found size := by
  let ref : whole.RawReference raw.subject := header.rawReference found.op
  let allows := name_of_visible whole visible ref (within ref.val.1 false ⟨ref, .inl rfl⟩)
  let head : Table.HeadName (RootLabel := {label : Label // StableName (whole := whole) visible label}) (Token := Token) :=
    (⟨raw.subject.1, allows⟩, raw.subject.2)
  have keeps : ∀ (selected : whole.RawReference raw.subject) side, Ready (raw.endpoint selected side) := by
    intro selected side
    have uses : Ready (raw.endpoint ref side) := supported_of_checked whole visible header (found.ends side).read
      (fun root used => within root side ⟨ref, .inr used⟩)
    exact (raw_reference_unique whole ref selected) ▸ uses
  let prior : Cell (J := J) Smaller :=
    ⟨head, raw.dimension, (fun selected => raw.names ((Embed).includeReference selected)),
      fun selected side =>
        recover whole visible (raw.endpoint ((Embed).includeReference selected) side) (keeps ((Embed).includeReference selected) side)⟩
  have exactBody : (Embed).cell prior = raw := by
    apply cell_fields whole raw
    · funext selected
      exact bindings_exact whole visible (head := head) raw.names selected
    · funext selected side
      let there := (Embed).includeReference ((Embed).pull selected)
      exact (recover_exact whole visible (raw.endpoint there side) (keeps there side)).trans
        (congrArg (fun selected => raw.endpoint selected side) (include_pull whole visible selected))
  obtain ⟨widened, widenedSize, observation⟩ := cell_observation_retag whole header exactBody found size
  obtain ⟨accepted, priorSize, exactCode⟩ := HeaderInclusion.cell_reflect header (prefixNames whole visible) Subtype.val
    Subtype.val (prefixLookup whole visible) prior widened widenedSize
  exact ⟨prior, exactBody, accepted, (prior.lower Before).check_replay sortEq Assembly.classical Assembly.classical_complete accepted,
    priorSize, exactCode.trans observation⟩

end IndexedClause

end RawPrefixRecovery

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
