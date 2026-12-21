import CubicalSignatureNestedInfinitary

namespace NatCubical.Glue.Sections.SignatureScheduledInfinitary

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Inputs Slot)
open ConstructorOperands
open SignatureIdentityCompiler SignatureSurface SignatureUnifiedSurface
open SignatureNestedInfinitary (Resolved NodeCertificate checkedInput)

universe m u v

/-- A finite description of an arbitrary small index. Each class has a
    witness, so deciding a representative never adds a spurious condition. -/
structure Partition (Index : Type m) where
  size : Nat
  label : Index → Fin size
  representative : Fin size → Index
  label_representative : ∀ i, label (representative i) = i

namespace Partition

def uniform {Index : Type m} (chosen : Index) : Partition Index :=
  ⟨1, fun _ => 0, fun _ => chosen, fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm⟩

end Partition

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}

/-- Each group has a finite collection of source expressions and dependent
    fibre templates, instantiated through a partition of its actual indices.
    The earlier telescope remains fully available in every fibre expression. -/
inductive Scheme (signature : InterleavedSignature J) :
    ∀ arity : Arity J, Signature.Context signature.lower arity → Type (m+1) where
  | empty : Scheme signature .empty .empty
  | extend {prior : Arity J} {baseContext : Signature.Context signature.lower prior}
      (base : Scheme signature prior baseContext) {Index : Type m} (partition : Partition Index)
      (sort : J.Obj) (cube : Nat)
      (fibres : Fin partition.size → Option (Signature.IndexAt signature.lower prior.scope sort cube)) :
      Scheme signature (.extend prior Index (fun _ => sort) (fun _ => cube))
        (.extend baseContext (fun index => fibres (partition.label index)))

namespace Scheme

variable {arity : Arity J} {context : Signature.Context signature.lower arity}

def size : ∀ {arity context}, Scheme signature arity context → Nat
  | _, _, .empty => 0
  | _, _, .extend base partition _ _ _ => base.size + partition.size

def label : ∀ {arity context}, (scheme : Scheme signature arity context) → arity.scope.Variable → Fin scheme.size
  | _, _, .empty, impossible => impossible.elim
  | _, _, .extend base partition _ _ _, .inl old => (base.label old).castAdd partition.size
  | _, _, .extend base partition _ _ _, .inr index => (partition.label index).natAdd base.size

def representative : ∀ {arity context}, (scheme : Scheme signature arity context) → Fin scheme.size → arity.scope.Variable
  | _, _, .empty => fun impossible => impossible.elim0
  | _, _, .extend base partition _ _ _ =>
    Fin.addCases (fun old => .inl (base.representative old)) (fun group => .inr (partition.representative group))

theorem label_representative : ∀ {arity context}, (scheme : Scheme signature arity context) →
    (label : Fin scheme.size) → scheme.label (scheme.representative label) = label
  | _, _, .empty, label => label.elim0
  | _, _, @extend _ _ prior _ base Index partition sort cube fibres, label => by
    let left : Fin base.size → prior.scope.Variable ⊕ Index :=
      fun old => .inl (base.representative old)
    let right : Fin partition.size → prior.scope.Variable ⊕ Index :=
      fun group => .inr (partition.representative group)
    refine Fin.addCases (fun before => ?_) (fun after => ?_) label
    · have eq :
          (Scheme.extend base partition sort cube fibres).representative (before.castAdd partition.size) =
            Sum.inl (base.representative before) :=
        show Fin.addCases left right (before.castAdd partition.size) = left before from Fin.addCases_left before
      rw [eq]
      exact congrArg (Fin.castAdd partition.size) (base.label_representative before)
    · have eq :
          (Scheme.extend base partition sort cube fibres).representative (after.natAdd base.size) =
            Sum.inr (partition.representative after) :=
        show Fin.addCases left right (after.natAdd base.size) = right after from Fin.addCases_right after
      rw [eq]
      exact congrArg (Fin.natAdd base.size) (partition.label_representative after)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {Y : Diagram.{m,m,m} J}

/-- The model test associated to each class is extracted from the actual
    dependent telescope. A missing fibre contributes the vacuous test. -/
def obligation (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y) : ∀ {arity context}, (scheme : Scheme signature arity context) →
    arity.scope.Env Y → Fin scheme.size → Prop
  | _, _, .empty, _ => fun impossible => impossible.elim0
  | _, _, .extend base partition sort _ fibres, values =>
    Fin.addCases
      (fun prior => base.obligation records (fun slot => values (.inl slot)) prior)
      (fun label =>
        match fibres label with
        | none => True
        | some fibre =>
          DemandTerm.Eval records (fun slot => values (.inl slot)) (fibre.expected.lower C)
            ((Y.arrow fibre.project).apply
              ((Y.carrier sort).restrict (values (.inr (partition.representative label))) fibre.restrict)))

/-- This equality is an invariant of a successfully read class program.
    It says that a representative computes the value of every slot in
    its class. -/
def Coherent : ∀ {arity context}, Scheme signature arity context → arity.scope.Env Y → Prop
  | _, _, .empty, _ => True
  | _, _, .extend base partition _ _ _, values =>
    base.Coherent (fun slot => values (.inl slot)) ∧
      ∀ index, values (.inr index) = values (.inr (partition.representative (partition.label index)))

theorem valid_iff_obligations (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y) : ∀ {arity context}, (scheme : Scheme signature arity context) →
    (values : arity.scope.Env Y) → scheme.Coherent values →
    (context.Valid records values ↔ ∀ label, scheme.obligation records values label)
  | _, _, .empty, _, _ =>
    ⟨fun _ impossible => impossible.elim0, fun _ => True.intro⟩
  | _, _, .extend base partition sort _ fibres, values, coherent => by
    constructor
    · rintro ⟨earlier, fresh⟩ label
      refine Fin.addCases (motive := fun label => (Scheme.extend base partition sort _ fibres).obligation records values label)
        (fun old => ?_) (fun group => ?_) label
      · simpa only [obligation, Fin.addCases_left] using
          (base.valid_iff_obligations records _ coherent.1).mp earlier old
      · simp only [obligation, Fin.addCases_right]
        cases chosen : fibres group with
        | none => trivial
        | some fibre =>
          have present : (fibres (partition.label (partition.representative group))).isSome := by
            rw [partition.label_representative, chosen]; rfl
          let picked := (fibres (partition.label (partition.representative group))).get present
          have tested := fresh ⟨partition.representative group, present⟩
          change DemandTerm.Eval records _ (picked.expected.lower C)
            ((Y.arrow picked.project).apply
              ((Y.carrier sort).restrict (values (.inr (partition.representative group))) picked.restrict)) at tested
          have sameFibre : picked = fibre := by
            apply Option.some.inj
            unfold picked
            rw [Option.some_get, partition.label_representative, chosen]
          rwa [sameFibre] at tested
    · intro tests
      refine ⟨(base.valid_iff_obligations records _ coherent.1).mpr fun old => ?_, ?_⟩
      · simpa only [obligation, Fin.addCases_left] using tests (old.castAdd partition.size)
      · rintro ⟨index, present⟩
        let group := partition.label index
        let fibre := (fibres group).get present
        have chosen : fibres group = some fibre := (Option.some_get present).symm
        have tested := tests (group.natAdd base.size)
        simp only [obligation, Fin.addCases_right, chosen] at tested
        change DemandTerm.Eval records _ (fibre.expected.lower C)
          ((Y.arrow fibre.project).apply ((Y.carrier sort).restrict (values (.inr index)) fibre.restrict))
        rw [coherent.2 index]
        exact tested

variable {Token : Type v}

/-- The compiler reads each finite class once at the group's actual type
    and expands the resulting dependent table over the original slots. -/
def readInputs (read : ∀ {i : J.Obj} {d : Nat}, Token → Option ((Y.carrier i).At d)) : ∀ {arity context}, (scheme : Scheme signature arity context) →
    (Fin scheme.size → Option Token) → Option (arity.scope.Env Y)
  | _, _, .empty, _ => some fun impossible => impossible.elim
  | _, _, .extend base partition sort cube _, children =>
    (base.readInputs read (fun label => children (label.castAdd partition.size))).bind fun earlier =>
      let newValues := Finite.tables partition.size
        (fun label => (children (label.natAdd base.size)).bind (read (i := sort) (d := cube)))
      newValues.map fun newValues slot =>
        match slot with
        | .inl name => earlier name
        | .inr index => newValues (partition.label index)

def readsAt (read : ∀ {i : J.Obj} {d : Nat}, Token → Option ((Y.carrier i).At d)) (scheme : Scheme signature arity context) (children : Fin scheme.size → Option Token)
    (slot : arity.scope.Variable) : Option ((Y.carrier (arity.scope.sort slot)).At (arity.scope.cube slot)) :=
  (children (scheme.label slot)).bind read

theorem readInputs_iff (read : ∀ {i : J.Obj} {d : Nat}, Token → Option ((Y.carrier i).At d)) : ∀ {arity context}, (scheme : Scheme signature arity context) →
    ∀ (children : Fin scheme.size → Option Token) (values : arity.scope.Env Y),
    scheme.readInputs read children = some values ↔
      ∀ slot, scheme.readsAt read children slot = some (values slot)
  | _, _, .empty, _, values => by
    constructor
    · intro _ impossible
      exact impossible.elim
    · intro _
      exact congrArg some (funext fun impossible => impossible.elim)
  | _, _, .extend base partition sort cube fibres, children, values => by
    let oldChildren := fun label : Fin base.size => children (label.castAdd partition.size)
    let newChildren := fun label : Fin partition.size =>
      (children (label.natAdd base.size)).bind (read (i := sort) (d := cube))
    constructor
    · intro assessed
      obtain ⟨earlier, found, more⟩ := Option.bind_eq_some_iff.mp assessed
      obtain ⟨fresh, freshRead, agrees⟩ := Option.map_eq_some_iff.mp more
      have old := (base.readInputs_iff read oldChildren _).mp found
      have new := (Finite.tables_eq_some partition.size newChildren _).mp freshRead
      intro slot
      cases agrees
      cases slot with
      | inl oldSlot => exact old oldSlot
      | inr index => exact new (partition.label index)
    · intro expected
      have oldFound : base.readInputs read oldChildren = some (fun slot => values (.inl slot)) :=
        (base.readInputs_iff read oldChildren _).mpr (fun slot => expected (.inl slot))
      let fresh := fun label : Fin partition.size => values (.inr (partition.representative label))
      have freshFound : Finite.tables partition.size newChildren = some fresh := by
        apply (Finite.tables_eq_some partition.size newChildren fresh).mpr
        intro label
        have read := expected (.inr (partition.representative label))
        change newChildren (partition.label (partition.representative label)) = some (fresh label) at read
        exact (congrArg newChildren (partition.label_representative label)).symm.trans read
      refine Option.bind_eq_some_iff.mpr ⟨_, oldFound, Option.map_eq_some_iff.mpr ⟨fresh, freshFound, ?_⟩⟩
      funext slot
      cases slot with
      | inl oldSlot => rfl
      | inr index =>
        let label := partition.label index
        have read := expected (.inr index)
        change newChildren label = some (values (.inr index)) at read
        have known := (Finite.tables_eq_some partition.size newChildren fresh).mp freshFound label
        exact Option.some.inj (known.symm.trans read)

theorem coherent_of_reads (read : ∀ {i : J.Obj} {d : Nat}, Token → Option ((Y.carrier i).At d)) : ∀ {arity context}, (scheme : Scheme signature arity context) →
    ∀ (children : Fin scheme.size → Option Token) (values : arity.scope.Env Y),
    (∀ slot, scheme.readsAt read children slot = some (values slot)) → scheme.Coherent values
  | _, _, .empty, _, _, _ => True.intro
  | _, _, .extend base partition sort cube _, children, values, known => by
    refine ⟨base.coherent_of_reads read (fun label => children (label.castAdd partition.size)) _
      (fun slot => known (.inl slot)), ?_⟩
    intro index
    let newChildren := fun label : Fin partition.size =>
      (children (label.natAdd base.size)).bind (read (i := sort) (d := cube))
    let label := partition.label index
    have first := known (.inr index)
    have next := known (.inr (partition.representative label))
    change newChildren label = some (values (.inr index)) at first
    change newChildren (partition.label (partition.representative label)) = some (values (.inr (partition.representative label))) at next
    rw [partition.label_representative] at next
    exact Option.some.inj (first.symm.trans next)

end Scheme

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains records)

abbrev Profile (op : signature.lower.Operation) :=
  Scheme signature (signature.lower.head op).inputs (domains.context op)

namespace Profile

variable {op : signature.lower.Operation} (profile : Profile (domains := domains) op) {Γ : Context.{u}}

abbrev ScalarDecisions :=
  ∀ (inputs : Inputs Y op) (label : Fin profile.size),
    Decidable (profile.obligation records inputs label)

private def makeCertificate
    (full : LedgerIteration.FullTarget records (domains.templates C))
    (children : Fin profile.size → Option (Synthesized Γ)) (inputs : Inputs Y op)
    (reads : ∀ slot, profile.readsAt (environment.host Γ).read children slot = some (inputs slot))
    (valid : (domains.context op).Valid records inputs) :
    NodeCertificate environment (fun slot => children (profile.label slot)) :=
  let each := fun slot => Option.isSome_of_eq_some (reads slot)
  let same := (InfinitaryOperands.Pointwise.collect_iff _ each inputs).mpr reads
  ⟨each, same.symm ▸ ((domains.context op).valid_iff_checks records full.functional inputs).mp valid⟩

/-- Proof-producing checking of all actual operands and guards from the
    finite source description. Only the extracted scalar obligations
    need decisions from the model. -/
def infer (full : LedgerIteration.FullTarget records (domains.templates C))
    (decide : ScalarDecisions (records := records) profile)
    (children : Fin profile.size → Option (Synthesized Γ)) :
    Option (NodeCertificate environment (fun slot => children (profile.label slot))) :=
  ((profile.readInputs (environment.host Γ).read children).attach).bind fun assessed =>
    let reads := (profile.readInputs_iff (environment.host Γ).read children _).mp assessed.property
    match Finite.all profile.size _ (decide assessed.val) with
    | .isFalse _ => none
    | .isTrue checks =>
      let stable := profile.coherent_of_reads (environment.host Γ).read children assessed.val reads
      let valid := (profile.valid_iff_obligations records assessed.val stable).mpr checks
      some (makeCertificate environment profile full children assessed.val reads valid)

theorem infer_succeeds
    (full : LedgerIteration.FullTarget records (domains.templates C))
    (decide : ScalarDecisions (records := records) profile)
    (children : Fin profile.size → Option (Synthesized Γ)) :
    (∃ certificate, infer environment profile full decide children = some certificate) ↔
      Nonempty (NodeCertificate environment (fun slot => children (profile.label slot))) := by
  constructor
  · rintro ⟨certificate, _⟩
    exact ⟨certificate⟩
  · rintro ⟨certificate⟩
    have agrees (slot : Slot op) :
        profile.readsAt (environment.host Γ).read children slot = some (certificate.inputs slot) :=
      (Option.some_get (certificate.each slot)).symm
    let found := (profile.readInputs_iff (environment.host Γ).read children _).mpr agrees
    let coherent := profile.coherent_of_reads (environment.host Γ).read children certificate.inputs agrees
    have trueChecks :=
      (profile.valid_iff_obligations records certificate.inputs coherent).mp (certificate.domain full)
    unfold infer
    rw [Option.attach_eq_some _ ⟨certificate.inputs, found⟩]
    simp only [Option.bind]
    cases decided : Finite.all profile.size _ (decide certificate.inputs) with
    | isFalse absent => exact (absent trueChecks).elim
    | isTrue valid => exact ⟨_, rfl⟩

theorem infer_iff
    (full : LedgerIteration.FullTarget records (domains.templates C))
    (decide : ScalarDecisions (records := records) profile)
    (children : Fin profile.size → Option (Synthesized Γ)) :
    (∃ certificate, infer environment profile full decide children = some certificate) ↔
      ∃ inputs : Inputs Y op,
        (∀ slot, ∃ child, children (profile.label slot) = some child ∧
          (environment.host Γ).operand child (inputs slot)) ∧ (domains.context op).Valid records inputs :=
  (infer_succeeds environment profile full decide children).trans
    (SignatureNestedInfinitary.certificate_iff environment full _)

end Profile

variable (registry : HeadResolution.Registry signature)
  (profiles : ∀ op : signature.lower.Operation, Profile (domains := domains) op)

/-- A constructor supplies one actual source program per class in the
    declared profile. The full collection of slots remains in its lowering. -/
inductive Program where
  | surface (term : SignatureUnifiedSurface.Raw)
  | letE (value body : Program)
  | call (head : Nat) (external : List Nat)
      (operands : ∀ resolved : Resolved registry head external, Fin (profiles resolved.val).size → Program)

namespace Program

def lower : Program registry profiles → SignatureNestedInfinitary.Raw registry
  | .surface term => .surface term
  | .letE value body => .letE (lower value) (lower body)
  | .call head external operands =>
    .call head external fun resolved slot => lower (operands resolved ((profiles resolved.val).label slot))

variable (full : LedgerIteration.FullTarget records (domains.templates C))
  (decide : ∀ op, Profile.ScalarDecisions (records := records) (profiles op))

/-- The only model decisions concern actual scalar obligations. Every
    derivation for the expanded tree is constructed by structural recursion. -/
def infer : ∀ (Γ : Context.{u}) (locals : List (Synthesized Γ)) (source : Program registry profiles),
    Option (SignatureNestedInfinitary.Certified registry environment full Γ locals (lower registry profiles source))
  | Γ, locals, .surface term =>
    (SignatureUnifiedSurface.Raw.elaborateWith environment.localCompiler Γ locals term).attach.map fun found =>
      SignatureNestedInfinitary.Certified.surface registry environment full found.property
  | Γ, locals, .letE value body =>
    (infer Γ locals value).bind fun named =>
      (infer Γ (named.value :: locals) body).map fun inside =>
        SignatureNestedInfinitary.Certified.letE registry environment full named inside
  | Γ, locals, .call head external operands =>
    (registry.check head external).bind fun resolved =>
      let profile := profiles resolved.val
      (Finite.tables profile.size (fun label => infer Γ locals (operands resolved label))).bind fun children =>
        (Profile.infer environment profile full (decide resolved.val) (fun label => some (children label).value)).map
          fun cert => SignatureNestedInfinitary.Certified.call registry environment full resolved
            (fun slot => children (profile.label slot)) cert

theorem result_sound {Γ : Context.{u}} {locals : List (Synthesized Γ)} {source : Program registry profiles}
    {value : Synthesized Γ} (found : ∃ output, infer environment registry profiles full decide Γ locals source = some output ∧ output.value = value) :
    SignatureNestedInfinitary.Derives registry environment full Γ locals (lower registry profiles source) value := by
  obtain ⟨output, _, rfl⟩ := found
  exact output.derives


/-- Every relational derivation for a program's full expansion is
    reproduced by inference, at the same result. The finite readings
    follow from the representative's derivation, and determinism of the
    recursively inferred results covers every other member of its class. -/
theorem result_complete : ∀ (Γ : Context.{u}) (locals : List (Synthesized Γ))
    (source : Program registry profiles) {value : Synthesized Γ},
    SignatureNestedInfinitary.Derives registry environment full Γ locals (lower registry profiles source) value →
      ∃ output, infer environment registry profiles full decide Γ locals source = some output ∧ output.value = value
  | Γ, locals, .surface term, value, derivation => by
    change SignatureNestedInfinitary.Derives registry environment full Γ locals (.surface term) value at derivation
    cases derivation with
    | surface found =>
      rw [infer, Option.attach_eq_some _ ⟨value, found⟩]
      exact ⟨_, rfl, rfl⟩
  | Γ, locals, .letE definition body, value, derivation => by
    change SignatureNestedInfinitary.Derives registry environment full Γ locals
      (.letE (lower registry profiles definition) (lower registry profiles body)) value at derivation
    cases derivation with
    | letE definitionTyped bodyTyped =>
      obtain ⟨named, definitionRead, rfl⟩ := result_complete Γ locals definition definitionTyped
      obtain ⟨inside, bodyRead, rfl⟩ := result_complete Γ (named.value :: locals) body bodyTyped
      rw [infer, definitionRead]
      exact ⟨SignatureNestedInfinitary.Certified.letE registry environment full named inside,
        by simp only [Option.bind, bodyRead, Option.map], rfl⟩
  | Γ, locals, .call head external operands, value, derivation => by
    change SignatureNestedInfinitary.Derives registry environment full Γ locals
      (.call head external (fun resolved slot => lower registry profiles (operands resolved ((profiles resolved.val).label slot))))
      value at derivation
    obtain ⟨resolved, tokens, inputs, typed, legal, row, rowInputs, resultEq⟩ :=
      (SignatureNestedInfinitary.Derives.call_iff registry environment full).mp derivation
    let profile := profiles resolved.val
    let attempted := fun label : Fin profile.size =>
      infer environment registry profiles full decide Γ locals (operands resolved label)
    have available (label : Fin profile.size) : (attempted label).isSome := by
      have child := (typed (profile.representative label)).1
      change SignatureNestedInfinitary.Derives registry environment full Γ locals
        (lower registry profiles (operands resolved (profile.label (profile.representative label))))
        (tokens (profile.representative label)) at child
      rw [profile.label_representative] at child
      obtain ⟨_, found, _⟩ := result_complete Γ locals (operands resolved label) child
      exact Option.isSome_of_eq_some found
    let children := InfinitaryOperands.Pointwise.collect attempted available
    have childRead (label : Fin profile.size) : attempted label = some (children label) :=
      (Option.some_get (available label)).symm
    have tableRead : Finite.tables profile.size attempted = some children :=
      (Finite.tables_eq_some _ _ _).mpr childRead
    have childValue (slot : Slot resolved.val) : (children (profile.label slot)).value = tokens slot := by
      obtain ⟨other, inferred, valueEq⟩ :=
        result_complete Γ locals (operands resolved (profile.label slot)) (typed slot).1
      have answer := Option.some.inj ((childRead (profile.label slot)).symm.trans inferred)
      exact (congrArg (fun witness => witness.value) answer).trans valueEq
    let ready := fun label : Fin profile.size => some (children label).value
    obtain ⟨certificate, certified⟩ := (Profile.infer_iff environment profile full (decide resolved.val) ready).mpr
      ⟨inputs, fun slot => ⟨tokens slot, congrArg some (childValue slot), (typed slot).2⟩, legal⟩
    have matchesInputs (slot : Slot resolved.val) : certificate.inputs slot = inputs slot := by
      have reads : checkedInput environment (fun s => ready (profile.label s)) slot = some (inputs slot) := by
        apply Option.bind_eq_some_iff.mpr
        exact ⟨tokens slot, congrArg some (childValue slot), ((environment.host Γ).read_exact _ _).mpr (typed slot).2⟩
      exact Option.some.inj ((Option.some_get (certificate.each slot)).trans reads)
    have same := full.functional (certificate.row full).val row
      (fun slot => ((certificate.row full).property slot).trans ((matchesInputs slot).trans (rowInputs slot).symm))
    let written : InfinitaryOperands.Call registry (SignatureNestedInfinitary.Raw registry) :=
      ⟨head, external, fun op reads slot => lower registry profiles
        (operands ⟨op, reads⟩ ((profiles op).label slot))⟩
    have names : registry.check head external = some resolved :=
      InfinitaryOperands.lookup_found registry written resolved
    refine ⟨SignatureNestedInfinitary.Certified.call registry environment full resolved
      (fun slot => children (profile.label slot)) certificate, ?_, ?_⟩
    · rw [infer, names]
      change (Finite.tables profile.size attempted).bind _ = _
      rw [tableRead]
      change (Profile.infer environment profile full (decide resolved.val) ready).map _ = _
      rw [certified]
      rfl
    · exact (congrArg ((environment.result Γ resolved.val).read) same).trans resultEq.symm

theorem result_iff {Γ : Context.{u}} {locals : List (Synthesized Γ)} {source : Program registry profiles}
    {value : Synthesized Γ} :
    (∃ output, infer environment registry profiles full decide Γ locals source = some output ∧ output.value = value) ↔
    SignatureNestedInfinitary.Derives registry environment full Γ locals (lower registry profiles source) value :=
  ⟨result_sound environment registry profiles full decide, result_complete environment registry profiles full decide Γ locals source⟩

theorem rejects_iff {Γ : Context.{u}} {locals : List (Synthesized Γ)} {source : Program registry profiles} :
    infer environment registry profiles full decide Γ locals source = none ↔
      ∀ value, ¬ SignatureNestedInfinitary.Derives registry environment full Γ locals (lower registry profiles source) value := by
  constructor
  · intro rejected value derived
    obtain ⟨_, found, _⟩ := (result_iff environment registry profiles full decide).mpr derived
    rw [rejected] at found
    cases found
  · intro rejected
    cases observed : infer environment registry profiles full decide Γ locals source with
    | none => rfl
    | some checked => exact (rejected checked.value checked.derives).elim

end Program
end NatCubical.Glue.Sections.SignatureScheduledInfinitary

namespace NatCubical.Glue.Sections.SignatureScheduledInfinitary.Examples

open PrincipalMatching PrincipalMatching.DecodedConstructors
open InfinitaryOperands (Inputs Slot)
open SignatureIdentityCompiler SignatureSurface SignatureUnifiedSurface
open ConstructorIdentityIntegration
open BoundSides (CubeSub)
open LedgerIteration

private def parity : Partition Nat where
  size := 2
  label n := ⟨n % 2, Nat.mod_lt _ (by decide)⟩
  representative i := i.val
  label_representative i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

private def signature : InterleavedSignature UnboundedProfile.sorts where
  Constructor := Unit
  declare _ := .small () 0 (.smallProduct Nat (fun _ => ()) (fun _ => 0) (.result () 0))

private def registry : HeadResolution.Registry signature where
  constructors :=
    { read := fun name => if name = 0 then some () else none
      denotes := fun name _ => name = 0
      exact_read := by intro name value; cases value; simp }
  binders _ := .small (.smallProduct .result)

private def diagram : Diagram UnboundedProfile.sorts where
  carrier _ := PresheafNat.naturals
  arrow _ := Map.identityMap _
  identity _ := rfl
  compose _ _ _ := rfl

private abbrev prior : Arity UnboundedProfile.sorts := Arity.empty.small () 0

private def fibre : Signature.IndexAt signature.lower prior.scope () 0 where
  parent := ()
  indexCube := 0
  project := ()
  restrict := CubeSub.identity
  expected := Signature.Code.var (sig := signature.lower) (scope := prior.scope) (Sum.inr PUnit.unit)

private def domains : Signature.Domains signature.lower where
  context _ := .extend (.extend .empty (fun _ => none)) (fun _ => some fibre)

private def prefixScheme : Scheme signature prior (.extend .empty (fun _ => none)) :=
  Scheme.extend (signature := signature) .empty (Partition.uniform PUnit.unit) () 0 (fun _ => none)

private def profiles (op : signature.lower.Operation) : Profile (domains := domains) op :=
  Scheme.extend prefixScheme parity () 0 (fun _ => some fibre)

private def initial (op : signature.lower.Operation) : Slot op := .inl (.inr PUnit.unit)
private def array (op : signature.lower.Operation) (n : Nat) : Slot op := .inr n

private def Agrees (op : signature.lower.Operation) (inputs : Inputs diagram op) : Prop :=
  ∀ n, inputs (array op n) = inputs (initial op)

private def records : DemandInterpretation (signature.lower.profile UnboundedProfile.chain) diagram where
  Row op := {input : Inputs diagram op // Agrees op input}
  input row slot := row.val slot
  output {op} row := Nat.succ (row.val (array op 4097))

private theorem functional : TargetEvaluation.Functional records := by
  intro op first next same
  exact congrArg Nat.succ (same (array op 4097))

private theorem valid_iff (op : signature.lower.Operation) (inputs : Inputs diagram op) :
    (domains.context op).Valid records inputs ↔ Agrees op inputs := by
  constructor
  · rintro ⟨_, tested⟩ n
    have agreement : inputs (initial op) = inputs (array op n) :=
      TargetEvaluation.inspect records _ (tested ⟨n, rfl⟩)
    exact agreement.symm
  · intro fits
    refine ⟨⟨True.intro, ?_⟩, ?_⟩
    · intro impossible
      cases impossible.property
    · rintro ⟨index, present⟩
      change DemandTerm.Eval records (fun slot => inputs (.inl slot))
        (DemandTerm.var (scope := prior.scope) (Sum.inr PUnit.unit)) (inputs (array op index))
      rw [fits index]
      exact DemandTerm.Eval.var (scope := prior.scope) (Sum.inr PUnit.unit)

private theorem full : FullTarget records (domains.templates UnboundedProfile.chain) where
  functional := functional
  eligible inputs tests :=
    let valid := ((domains.context _).valid_iff_checks records functional inputs).mpr tests
    ⟨⟨inputs, (valid_iff _ _).mp valid⟩, fun _ => rfl⟩
  reverse row guard :=
    let valid := (valid_iff _ _).mpr row.property
    ((domains.context _).valid_iff_checks records functional row.val).mp valid guard

private def identity : SignatureSurface.Host.{0} where
  lookup _ _ := none
  names _ _ _ := False
  lookup_exact _ _ _ := by simp
  converts _ _ := False
  decide _ _ := .isFalse id
  sound absent := False.elim absent

private def readToken {Γ : Context.{0}} : Synthesized Γ → Option Nat
  | .code _ => some 7
  | .member _ _ => some 8
  | .codePath _ _ => none

private def parameter (Γ : Context.{0}) : Map Γ (representable 0) where
  apply _ := Quot.mk _ Fin.elim0
  natural _ _ := Quot.sound fun i => i.elim0

private def environment : InfinitaryEnvironment.{0,0} domains records where
  localCompiler := ⟨identity, fun _ _ => none⟩
  host _ :=
    { read := readToken
      operand := fun token value => readToken token = some value
      read_exact := fun _ _ => Iff.rfl
      row := fun op inputs valid => ⟨⟨inputs, (valid_iff op inputs).mp valid⟩, fun _ => rfl⟩ }
  result Γ _ := .member (parameter Γ) PresheafNat.fibrantNat
    ⟨fun value => ⟨(), value⟩, fun _ _ => rfl⟩

private def scalar (op : signature.lower.Operation) (inputs : Inputs diagram op) :
    ∀ label : Fin (profiles op).size, Decidable ((profiles op).obligation records inputs label) := by
  refine Fin.addCases (motive := fun label : Fin (1+2) =>
    Decidable ((profiles op).obligation records inputs label)) ?start ?block
  · intro i
    apply isTrue
    have first : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt))
    cases first
    exact True.intro
  · intro i
    let left : Fin 1 → Prop := prefixScheme.obligation records (fun slot => inputs (.inl slot))
    let right (label : Fin 2) : Prop :=
      DemandTerm.Eval records (fun slot => inputs (.inl slot))
        (DemandTerm.var (scope := prior.scope) (Sum.inr PUnit.unit)) (inputs (array op label.val))
    have chooses : (profiles op).obligation records inputs (i.natAdd 1) = right i :=
      show Fin.addCases left right (i.natAdd 1) = right i from Fin.addCases_right i
    have obligationIff : (profiles op).obligation records inputs (i.natAdd 1) ↔
        (inputs (initial op) : Nat) = (inputs (array op i.val) : Nat) := by
      rw [chooses]
      constructor
      · intro reads
        exact TargetEvaluation.inspect records _ reads
      · intro same
        unfold right
        rw [← same]
        exact DemandTerm.Eval.var (scope := prior.scope) (Sum.inr PUnit.unit)
    let primitive := Nat.decEq (inputs (initial op)) (inputs (array op i.val))
    exact @decidable_of_iff _ _ obligationIff.symm primitive

private def context : Context.{0} := russellUniverse.{0}

private def seed : Synthesized context :=
  .code (Term.named (MemberInput.typeCode PresheafNat.fibrantNat context))

private def call (prior even odd : Program registry profiles) : Program registry profiles :=
  .call 0 [] fun _ atIndex => Fin.addCases (motive := fun _ => Program registry profiles)
    (fun _ : Fin 1 => prior) (fun label : Fin 2 => if label.val = 0 then even else odd) atIndex

private def leaf : Program registry profiles := .surface (.localVar 0)
private def direct : Program registry profiles := call leaf leaf leaf
private def viaLet : Program registry profiles := .letE direct (.surface (.localVar 0))
private def nested : Program registry profiles := call direct viaLet direct
private def wrongClass : Program registry profiles := call direct viaLet leaf
private def operation : signature.lower.Operation := ⟨(), PUnit.unit⟩

/-- Both infinite classes are admitted from repeated source expressions
    without supplying any per-call evidence. The outer row uses an odd
    coordinate and reads the computed result of the inner call. -/
theorem inferred_nested :
    (Program.infer environment registry profiles full scalar context [seed] nested).map (·.value) =
      some ((environment.result context operation).read (9 : Nat)) := rfl

theorem inferred_direct :
    (Program.infer environment registry profiles full scalar context [seed] direct).map (·.value) =
      some ((environment.result context operation).read (8 : Nat)) := rfl

/-- Changing the odd-class expression violates its generated dependent
    fibre equation, even though all its operands still have host readings. -/
theorem rejected_odd_class :
    Program.infer environment registry profiles full scalar context [seed] wrongClass = none := rfl

end NatCubical.Glue.Sections.SignatureScheduledInfinitary.Examples
