import CubicalSignatureFiniteNamedCompiler

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

open DeclarativeRaw (Assembly)
open DeclarativeRaw
open DeclarativeRaw.Named (Names)
open Signature
open BoundSides (CubeSub)

universe m

namespace PointwiseCompiler

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root RootLabel : Type m}
  {sorts : Names SortLabel J.Obj} {table : Table SortLabel VarLabel Token Root RootLabel}

/-- Each independently written header is read in its actual host
    context. There is no enumeration of roots or external binders. -/
def HeaderReads (sorts : Names SortLabel J.Obj) (table : Table SortLabel VarLabel Token Root RootLabel) : Prop :=
  ∀ root, ∃ telescope, ∃ reader, Written.Reads sorts (table.declare root) (Prefix.empty J) telescope reader

noncomputable def headers (found : HeaderReads sorts table) : Table.Checked sorts table :=
  ⟨fun root =>
    let telescope := Classical.choose (found root)
    let reader := Classical.choose (Classical.choose_spec (found root))
    ⟨telescope, reader, Classical.choose_spec (Classical.choose_spec (found root))⟩⟩

theorem headers_read (header : Table.Checked sorts table) : HeaderReads sorts table :=
  fun root => ⟨(header.declarations root).telescope, (header.declarations root).reader, (header.declarations root).reads⟩

theorem headers_exact (read : HeaderReads sorts table) (header : Table.Checked sorts table) :
    headers read = header :=
  Option.some.inj ((Table.check_replay sorts table Assembly.classical Assembly.classical_complete (headers read)).symm.trans
    (Table.check_replay sorts table Assembly.classical Assembly.classical_complete header))

section Domains

variable (header : Table.Checked sorts table) (sortEq : DecidableEq J.Obj)

def FieldReading (sort : J.Obj) (cube : Nat) : Option (Index (J := J) table) → Type
  | none => PUnit
  | some field => field.observe.Checked sort cube

noncomputable def printField {prior : Arity J} {sort : J.Obj} {cube : Nat} :
    {raw : Option (Index (J := J) table)} → FieldReading sort cube raw →
      Option (DeclarativeRaw.Named.IndexDecl VarLabel header.names prior sort cube)
  | none, _ => none
  | some field, reading => some ⟨field.parent, field.dimension, reading.project, reading.restrict, field.expected.lower header⟩

/-- Profile readings and presence of fields at every actual slot,
    without a compiler run or a prechecked telescope as the evidence. -/
inductive DomainReading (J : SortCategory.{m,m}) (table : Table SortLabel VarLabel Token Root RootLabel) :
    ∀ {layout : Layout.{m}} {arity : Arity J}, Layout.Fits J layout arity → Domains (J := J) table layout → Type (m+1)
  | empty : DomainReading J table .empty .empty
  | extend {layout : Layout.{m}} {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      {fits : Layout.Fits J layout prior} {earlier : Domains (J := J) table layout} {names : Names VarLabel layout.Slot}
      {fields : I → Option (Index (J := J) table)} :
      DomainReading J table fits earlier → (∀ i, FieldReading (J := J) (table := table) (sort i) (cube i) (fields i)) →
      DomainReading J table (Layout.Fits.extend (I := I) (sort := sort) (cube := cube) fits) (.extend earlier names fields)

namespace DomainReading

noncomputable def print : ∀ {layout arity} {fits : Layout.Fits J layout arity} {raw : Domains (J := J) table layout},
    DomainReading J table fits raw → DeclarativeRaw.Named.Telescope VarLabel header.names arity
  | _, _, _, _, .empty => .empty
  | _, _, _, _, .extend (fits := fits) (names := names) preceding fields =>
    .extend (print preceding) (fits.bindings names) fun place => printField header (fields place)

private noncomputable def tryField {prior : Arity J} (sort : J.Obj) (cube : Nat) :
    Option (Index (J := J) table) → Option (Option (DeclarativeRaw.Named.IndexDecl VarLabel header.names prior sort cube))
  | none => some none
  | some field => (field.lower header sortEq sort cube).map some

private theorem field_replay {prior : Arity J} {sort : J.Obj} {cube : Nat}
    {raw : Option (Index (J := J) table)} (reading : FieldReading sort cube raw) :
    tryField (prior := prior) header sortEq sort cube raw =
      some (printField header (prior := prior) reading) := by
  cases raw with
  | none => rfl
  | some field =>
    change (field.lower header sortEq sort cube).map some = _
    unfold Index.lower
    rw [field.observe.check_replay sortEq reading]
    rfl

private theorem field_reflect {prior : Arity J} {sort : J.Obj} {cube : Nat}
    {raw : Option (Index (J := J) table)}
    {printed : Option (DeclarativeRaw.Named.IndexDecl VarLabel header.names prior sort cube)}
    (found : (match raw with
      | none => some none
      | some field => (field.lower header sortEq sort cube).map some) = some printed) :
    ∃ read : FieldReading sort cube raw, printField header read = printed := by
  cases raw with
  | none => exact ⟨PUnit.unit, Option.some.inj found⟩
  | some field =>
    obtain ⟨parsed, readField, exactOutput⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨observation, _, actual⟩ := Option.map_eq_some_iff.mp readField
    exact ⟨observation, (congrArg some actual).trans exactOutput⟩

theorem lower {layout arity} {fits : Layout.Fits J layout arity} {body : Domains (J := J) table layout}
    (read : DomainReading J table fits body) :
    Domains.lower header sortEq Assembly.classical fits body = some (print header read) := by
  induction read with
  | empty => rfl
  | extend old each ih =>
    exact Domains.lower_extend_replay header sortEq Assembly.classical Assembly.classical_complete _
      _ _ _ _ ih _ (fun slot => field_replay header sortEq (each slot))

theorem reflect {layout arity} (fit : Layout.Fits J layout arity) (body : Domains (J := J) table layout)
    {printed : DeclarativeRaw.Named.Telescope VarLabel header.names arity}
    (found : Domains.lower header sortEq Assembly.classical fit body = some printed) :
    ∃ read : DomainReading J table fit body, print header read = printed := by
  induction fit with
  | empty =>
    cases body
    exact ⟨.empty, Option.some.inj found⟩
  | @extend layout prior I sort cube fits ih =>
    cases body with
    | extend old names fields =>
      rw [Domains.lower] at found
      change (Domains.lower header sortEq Assembly.classical fits old).bind _ = some printed at found
      obtain ⟨earlier, first, remaining⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨actual, gathered, exactScope⟩ := Option.bind_eq_some_iff.mp remaining
      obtain ⟨earlierRead, same⟩ := ih old first
      let reads (position : I) := field_reflect header sortEq
        (DeclarativeRaw.Named.Assembly.collect_exact Assembly.classical gathered position)
      let data := fun position => Classical.choose (reads position)
      refine ⟨.extend earlierRead data, ?_⟩
      have fieldsExact : (fun position => printField header (data position)) = actual :=
        funext fun position => Classical.choose_spec (reads position)
      change DeclarativeRaw.Named.Telescope.extend (print header earlierRead) (fits.bindings names) _ = _
      rw [same, fieldsExact]
      exact Option.some.inj exactScope

end DomainReading

end Domains

section BodyClauses

variable (header : Table.Checked sorts table) (sortEq : DecidableEq J.Obj)

/-- A result observation is read at its actual resolved subject, with
    the declared source sort and dimension checked by equalities. -/
structure EquationReading {i e} (raw : Equation (J := J) table i e) where
  subject : header.names.Reference raw.subject
  observation : raw.observe.Checked (header.signature.head subject.val).sort (header.signature.head subject.val).cube

namespace EquationReading

variable {i e} {raw : Equation (J := J) table i e}

private theorem subject_equal (first next : header.names.Reference raw.subject) : first.val = next.val :=
  Option.some.inj (((header.names.exact _ _).mpr first.property).symm.trans ((header.names.exact _ _).mpr next.property))

noncomputable def print (reading : EquationReading header raw) : DeclarativeRaw.Named.Equation VarLabel header.names i e where
  subject := raw.subject
  face ref := congrArg (fun op => (header.signature.head op).cube) (subject_equal header reading.subject ref) ▸
    reading.observation.restrict
  arrow ref := congrArg (fun op => (header.signature.head op).sort) (subject_equal header reading.subject ref) ▸
    reading.observation.project
  names ref := (header.inputFit ref.val).bindings (raw.names (header.rawReference ref))
  rhs ref := (raw.rhs (header.rawReference ref)).lower header

theorem lower (reading : EquationReading header raw) : raw.lower header sortEq = some (print header reading) := by
  unfold Equation.lower
  rw [header.names.read_exact reading.subject]
  change (raw.observe.check sortEq _ _).map _ = _
  rw [raw.observe.check_replay sortEq reading.observation]
  rfl

theorem reflect {printed : DeclarativeRaw.Named.Equation VarLabel header.names i e}
    (found : raw.lower header sortEq = some printed) :
    ∃ reading : EquationReading header raw, print header reading = printed := by
  unfold Equation.lower at found
  cases selected : header.names.read raw.subject with
  | none => rw [selected] at found; cases found
  | some ref =>
    rw [selected] at found
    obtain ⟨read, _, exactPrinted⟩ := Option.map_eq_some_iff.mp found
    exact ⟨⟨ref, read⟩, exactPrinted⟩

end EquationReading

variable (body : Body (J := J) table)

structure BodyReading where
  arguments : ∀ op : header.signature.Operation,
    DomainReading J table (header.inputFit op) (body.arguments (header.rawOperation op))
  indices : ∀ a : (i : J.Obj) × (e : Nat) × body.IndexLaw i e, EquationReading header (body.index a.2.2)

namespace BodyReading

noncomputable def named (reading : BodyReading header body) : DeclarativeRaw.Named.Source VarLabel header.names where
  arguments op := DomainReading.print header (reading.arguments op)
  IndexLaw := body.IndexLaw
  index {i e} rule := EquationReading.print header (reading.indices ⟨i,e,rule⟩)
  Identity := body.Identity
  dimension name := (body.identity name).dimension
  identity name := (body.identity name).lower header

theorem lower (reading : BodyReading header body) : body.lower header sortEq Assembly.classical = some reading.named :=
  body.lower_replay header sortEq Assembly.classical Assembly.classical_complete _ _
    (fun op => DomainReading.lower header sortEq (reading.arguments op))
    (fun addr => EquationReading.lower header sortEq (reading.indices addr))

theorem reflect {printed : DeclarativeRaw.Named.Source VarLabel header.names}
    (found : body.lower header sortEq Assembly.classical = some printed) :
    ∃ reading : BodyReading header body, reading.named = printed := by
  obtain ⟨args, laws, eachArg, eachLaw, same⟩ := body.lower_exact header sortEq Assembly.classical found
  let argsRead op := DomainReading.reflect header sortEq (header.inputFit op) (body.arguments (header.rawOperation op)) (eachArg op)
  let lawsRead a := EquationReading.reflect header sortEq (eachLaw a)
  let reading : BodyReading header body := ⟨fun op => Classical.choose (argsRead op), fun a => Classical.choose (lawsRead a)⟩
  refine ⟨reading, ?_⟩
  have exactArgs : (fun op => DomainReading.print header (reading.arguments op)) = args :=
    funext fun op => Classical.choose_spec (argsRead op)
  have exactLaws : (fun a => EquationReading.print header (reading.indices a)) = laws :=
    funext fun a => Classical.choose_spec (lawsRead a)
  unfold named
  rw [exactArgs]
  exact (congrArg (fun entries => DeclarativeRaw.Named.Source.mk args body.IndexLaw (fun {i e} rule => entries ⟨i,e,rule⟩)
    body.Identity (fun name => (body.identity name).dimension) (fun name => (body.identity name).lower header)) exactLaws).trans same.symm

end BodyReading

end BodyClauses

section WholeSource

variable (body : Body (J := J) table) (sortEq : DecidableEq J.Obj)

noncomputable def scopeOf {sig : Signature J} {Label : Type m} {heads : Names Label sig.Operation}
    {source : DeclarativeRaw.Named.Source VarLabel heads} (well : source.WellScoped) : source.Scoped :=
  Classical.choice (source.scoped_iff.mpr well)

include sortEq in
theorem scopeOf_exact {sig : Signature J} {Label : Type m} {heads : Names Label sig.Operation}
    {source : DeclarativeRaw.Named.Source VarLabel heads} (well : source.WellScoped) (actual : source.Scoped) :
    scopeOf well = actual :=
  Option.some.inj ((source.scope_replay sortEq Assembly.classical Assembly.classical_complete (scopeOf well)).symm.trans
    (source.scope_replay sortEq Assembly.classical Assembly.classical_complete actual))

/-- These are separate declarative conditions for each independently
    written clause. No previous run of the whole body or scope checker is
    required. Guard legality concerns the supplied actual local policy. -/
structure ClausesAt (header : Table.Checked sorts table)
    (policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C) where
  bodyReads : BodyReading header body
  scopeReads : bodyReads.named.WellScoped
  guards : ((scopeOf scopeReads).plan policy).Conditions

variable (policy : ∀ header : Table.Checked sorts table, DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C)

structure Evidence where
  headerReads : HeaderReads sorts table
  clauses : ClausesAt body (headers headerReads) (policy (headers headerReads))

/-- Build the ordinary compiler certificate from pointwise clauses.
    All genuinely arbitrary families use the internal classical supplier. -/
noncomputable def compile (read : Evidence body policy) : Compiled body sortEq Assembly.classical policy :=
  ⟨headers read.headerReads, read.clauses.bodyReads.named, BodyReading.lower _ sortEq _ read.clauses.bodyReads,
    ⟨scopeOf read.clauses.scopeReads, read.clauses.guards⟩⟩

theorem compiler_replay (read : Evidence body policy) :
    Independent.check body sortEq Assembly.classical policy = some (compile body sortEq policy read) :=
  Independent.check_replay body sortEq Assembly.classical policy Assembly.classical_complete (compile body sortEq policy read)

private theorem reflect_clauses {header : Table.Checked sorts table}
    {named : DeclarativeRaw.Named.Source VarLabel header.names}
    (lowered : body.lower header sortEq Assembly.classical = some named)
    (accepted : named.Accepted (policy header)) : Nonempty (ClausesAt body header (policy header)) := by
  obtain ⟨bodyReads, agreed⟩ := BodyReading.reflect header sortEq body lowered
  subst named
  let well := bodyReads.named.scoped_iff.mp ⟨accepted.named⟩
  exact ⟨⟨bodyReads, well, (scopeOf_exact sortEq well accepted.named).symm ▸ accepted.guards⟩⟩

theorem compiler_reflects (accepted : Compiled body sortEq Assembly.classical policy) : Nonempty (Evidence body policy) := by
  let rawHeaders := headers_read accepted.headers
  have same := headers_exact rawHeaders accepted.headers
  have clauses := reflect_clauses body sortEq policy accepted.bodyRead accepted.result
  exact ⟨⟨rawHeaders, same.symm ▸ Classical.choice clauses⟩⟩

theorem compiler_iff : (Independent.check body sortEq Assembly.classical policy).isSome ↔
    Nonempty (Evidence body policy) :=
  ⟨fun someRun => compiler_reflects body sortEq policy ((Independent.check body sortEq Assembly.classical policy).get someRun),
    fun ⟨read⟩ => Option.isSome_of_eq_some (compiler_replay body sortEq policy read)⟩

theorem compiler_recovers (accepted : Compiled body sortEq Assembly.classical policy) :
    ∃ read : Evidence body policy, compile body sortEq policy read = accepted := by
  obtain ⟨read⟩ := compiler_reflects body sortEq policy accepted
  exact ⟨read, Option.some.inj ((compiler_replay body sortEq policy read).symm.trans
    (Independent.check_replay body sortEq Assembly.classical policy Assembly.classical_complete accepted))⟩

end WholeSource

section FiniteAgreement

open FiniteNamedCompiler.IndependentBody (BodyFootprint Lowered checkBody referencePolicy)

variable (body : Body (J := J) table) (sortEq : DecidableEq J.Obj) (header : Table.Checked sorts table)
  (cover : BodyFootprint header body) (policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C)

/-- On covered inputs, the finite compiler and pointwise declarative
    compiler deliver the very same ordinary accepted certificate. -/
theorem finite_agrees {result : (read : Lowered header body) × read.named.Accepted policy}
    (run : checkBody header sortEq body cover policy = some result) :
    ∃ read : Evidence body (referencePolicy header policy),
      compile body sortEq (referencePolicy header policy) read =
        FiniteNamedCompiler.IndependentBody.compiled header sortEq body cover policy run :=
  compiler_recovers body sortEq _ (FiniteNamedCompiler.IndependentBody.compiled header sortEq body cover policy run)

end FiniteAgreement

end PointwiseCompiler

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
