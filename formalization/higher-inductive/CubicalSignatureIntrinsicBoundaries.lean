import CubicalSignatureLexicalBoundaryLowering

namespace NatCubical.Glue.Sections.SignatureIntrinsicBoundaries

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure
open SignatureCompleteSignature (Locals fullHost)
open SignatureLexicalBoundaryLowering (HeadNames Denotes)
open SignatureNestedInfinitary (Resolved NodeCertificate)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open InfinitaryOperands (Slot)
open DeclarativeRaw.Named (Names)
open BoundSides (CubeSub)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel} {sorts : Names SortLabel J.Obj}
  (header : Table.Checked sorts table) {scope : DemandScope.{m,m,m} J}
  (variables : Names VarLabel scope.Variable)

set_option hygiene false in
local notation "Sig" => header.interleaved

/-- A syntactic boundary has a sort, a cube and a named derivation.
The certificate is independent of a choice of model or valuation. -/
structure Symbolic (i : J.Obj) (d : Nat) where
  term : Independent.Term (J := J) table
  code : Signature.Code (Sig).lower scope i d
  read : DeclarativeRaw.Named.Reads variables (term.lower header) code

namespace Symbolic

variable {header variables}

def ofVariable (token : VarLabel) (slot : scope.Variable) (named : variables.denotes token slot) :
    Symbolic header variables (scope.sort slot) (scope.cube slot) :=
  ⟨.var token, .var slot, .var token slot named⟩

def restrict {i d e} (sub : CubeSub d e) (body : Symbolic header variables i d) :
    Symbolic header variables i e :=
  ⟨.restrict d e sub body.term, .restrict sub body.code, .restrict sub body.read⟩

def project {i j d} (arrow : J.Hom i j) (body : Symbolic header variables i d) :
    Symbolic header variables j d :=
  ⟨.project i j arrow body.term, .project arrow body.code, .project arrow body.read⟩

/-- Reflexivity forgets its fresh path dimension. -/
def refl {i d} (body : Symbolic header variables i d) : Symbolic header variables i (d+1) :=
  body.restrict CubeSub.weaken

variable {registry : HeadResolution.Registry (Sig)}

noncomputable def call {head labels} (heads : HeadNames header registry)
    (selected : Resolved registry head labels)
    (children : ∀ slot : Slot selected.val,
      Symbolic header variables ((header.signature.head selected.val).inputs.scope.sort slot)
        ((header.signature.head selected.val).inputs.scope.cube slot)) :
    Symbolic header variables (header.signature.head selected.val).sort (header.signature.head selected.val).cube where
  term := .call (heads.name head labels)
    (SignatureLexicalBoundaryLowering.callArguments header ⟨selected.val, heads.exact selected⟩
      (fun slot => (children slot).term))
  code := .apply selected.val (fun slot => (children slot).code)
  read := .call ⟨selected.val, heads.exact selected⟩ fun slot => by
    change DeclarativeRaw.Named.Reads variables
      ((SignatureLexicalBoundaryLowering.callArguments header ⟨selected.val, heads.exact selected⟩
        (fun slot => (children slot).term) _ _).lower header) (children slot).code
    rw [SignatureLexicalBoundaryLowering.call_argument]
    exact (children slot).read

variable {Y : Diagram.{m,m,m} J}
  (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Sig).lower.profile C) Y)
  (valuation : scope.Env Y)

theorem refl_evaluates {i d} (body : Symbolic header variables i d) {value : (Y.carrier i).At d}
    (read : DemandTerm.Eval rows valuation (body.code.lower C) value) :
    DemandTerm.Eval rows valuation (body.refl.code.lower C) ((Y.carrier i).restrict value CubeSub.weaken) :=
  .restrict CubeSub.weaken read

/-- Both signed faces of the actual weakened cube evaluate to the
very original body, for all row interpretations and valuations. -/
theorem refl_endpoint {i d} (body : Symbolic header variables i d) {value : (Y.carrier i).At d}
    (read : DemandTerm.Eval rows valuation (body.code.lower C) value) (side : Bool) :
    DemandTerm.Eval rows valuation ((body.refl.restrict (CubeSub.close side)).code.lower C) value := by
  have endpoint := DemandTerm.Eval.restrict (CubeSub.close side) (body.refl_evaluates rows valuation read)
  rwa [restrict_weaken_close] at endpoint

end Symbolic

variable (registry : HeadResolution.Registry (Sig))

set_option hygiene false in
local notation "LexRaw" => SignatureCompleteTerms.Raw registry

abbrev Local := Σ i : J.Obj, Σ d : Nat, Symbolic header variables i d

/-- The extra rules concern the original lexical syntax and a particular
symbolic result. Their semantic validity can be proved separately. -/
abbrev Extension :=
  List (Option (Local header variables)) → LexRaw → ∀ {i d}, Symbolic header variables i d → Prop

/-- Structural cases are interpreted by their own rules. The extension
judgment is reserved for the rest of the lexical grammar. -/
def IsExtension : LexRaw → Prop
  | .localVar _ | .letE _ _ | .finiteCall _ _ _ _ | .call _ _ _ | .refl _ => False
  | _ => True

variable (heads : HeadNames header registry) (extra : Extension header variables registry)

/-- A finite call records one exact numbering of the resolved branch.
The numbering is pre-syntax data, independent of a semantic model. -/
abbrev Numbering (op : header.signature.Operation) (count : Nat) :=
  { layout : ConstructorOperands.Layout (Slot op) // layout.size = count }

/-- A scoped lexical expression can be compiled before choosing any
constructor interpretation. The calls retain all original operands
of the actual resolved branch. -/
inductive Compiles :
    List (Option (Local header variables)) → LexRaw → {i : J.Obj} → {d : Nat} →
      Symbolic header variables i d → Prop where
  | localVar {locals index i d} {term : Symbolic header variables i d}
      (found : locals[index]? = some (some ⟨i, d, term⟩)) :
      Compiles locals (.localVar index) term
  | letE {locals bound body i d k e} {binding : Symbolic header variables i d}
      {term : Symbolic header variables k e}
      (value : Compiles locals bound binding)
      (result : Compiles (some ⟨i, d, binding⟩ :: locals) body term) :
      Compiles locals (.letE bound body) term
  | letUnrepresented {locals bound body i d} {term : Symbolic header variables i d}
      (result : Compiles (none :: locals) body term) :
      Compiles locals (.letE bound body) term
  | finiteCall {locals head labels count} {operands : Fin count → LexRaw}
      (selected : Resolved registry head labels)
      (found : registry.check head labels = some selected)
      (numbering : Numbering header selected.val count)
      (terms : ∀ slot : Slot selected.val,
        Symbolic header variables ((header.signature.head selected.val).inputs.scope.sort slot)
          ((header.signature.head selected.val).inputs.scope.cube slot))
      (children : ∀ slot, Compiles locals (operands (numbering.2 ▸ numbering.1.number slot)) (terms slot)) :
      Compiles locals (.finiteCall head labels count operands) (Symbolic.call heads selected terms)
  | call {locals head labels}
      {operands : ∀ selected : Resolved registry head labels, Slot selected.val → LexRaw}
      (selected : Resolved registry head labels)
      (found : registry.check head labels = some selected)
      (terms : ∀ slot : Slot selected.val,
        Symbolic header variables ((header.signature.head selected.val).inputs.scope.sort slot)
          ((header.signature.head selected.val).inputs.scope.cube slot))
      (children : ∀ slot, Compiles locals (operands selected slot) (terms slot)) :
      Compiles locals (.call head labels operands) (Symbolic.call heads selected terms)
  | refl {locals point i d} {term : Symbolic header variables i d}
      (body : Compiles locals point term) :
      Compiles locals (.refl point) term.refl
  | extension {locals source i d} {term : Symbolic header variables i d}
      (supported : IsExtension header registry source) (translation : extra locals source term) :
      Compiles locals source term

/-- Write initial local positions as their actual scope variables.
Positions which have no constructor representation remain available
to the original lexical checker. -/
def ScopeBindings (locals : List (Option (Local header variables))) : Prop :=
  ∀ entry ∈ locals, entry = none ∨
    ∃ (token : VarLabel) (slot : scope.Variable) (named : variables.denotes token slot),
      entry = some ⟨_, _, Symbolic.ofVariable token slot named⟩

/-- Existence of the syntactic derivation, without access to a model,
suffices for accepting the proposed boundary. -/
structure Checked (locals : List (Option (Local header variables))) (source : LexRaw)
    (i : J.Obj) (d : Nat) where
  body : Symbolic header variables i d
  derives : Compiles header variables registry heads extra locals source body

noncomputable def compile (locals : List (Option (Local header variables))) (source : LexRaw)
    (i : J.Obj) (d : Nat) : Option (Checked header variables registry heads extra locals source i d) := by
  classical
  exact if proof : Nonempty (Checked header variables registry heads extra locals source i d) then
    some (Classical.choice proof) else none

theorem compile_iff (locals : List (Option (Local header variables))) (source : LexRaw)
    (i : J.Obj) (d : Nat) : (compile header variables registry heads extra locals source i d).isSome ↔
      Nonempty (Checked header variables registry heads extra locals source i d) := by
  classical
  unfold compile
  split <;> simp_all


section Interpretation

variable {domains : Signature.Domains (Sig).lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Sig).lower.profile C) Y}
  (environment : InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u})
  (full : LedgerIteration.FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (Γ : Context.{u}) (valuation : scope.Env Y)

set_option hygiene false in
local notation "Check" => (fullHost registry environment external full supplier).term Γ

/-- A symbolic boundary and a lexical reading agree in a specified
model when the same cube witnesses their two denotations. -/
def Realizes {i d} (symbolic : Symbolic header variables i d) (lexical : Value Γ) : Prop :=
  ∃ cube, DemandTerm.Eval rows valuation (symbolic.code.lower C) cube ∧ Denotes header environment lexical cube

/-- Matching variables are related by their position. A lexical value
without a constructor representation can still be used by the lexical
elaborator. -/
def Related (symbolic : List (Option (Local header variables))) (lexical : Locals Γ) : Prop :=
  ∀ (index : Nat) (term : Local header variables), symbolic[index]? = some (some term) →
    ∃ value, lexical[index]? = some value ∧ Realizes header variables environment Γ valuation term.2.2 value

namespace Related

variable {header variables environment Γ valuation}

theorem push {symbolic : List (Option (Local header variables))} {lexical : Locals Γ}
    (related : Related header variables environment Γ valuation symbolic lexical)
    {i d} {term : Symbolic header variables i d} {value : Value Γ}
    (represented : Realizes header variables environment Γ valuation term value) :
    Related header variables environment Γ valuation (some ⟨i, d, term⟩ :: symbolic) (value :: lexical) := by
  intro index entry found
  cases index with
  | zero =>
    simp only [List.getElem?_cons_zero] at found
    cases Option.some.inj (Option.some.inj found)
    exact ⟨value, rfl, represented⟩
  | succ index => exact related index entry found

theorem pushUnrepresented {symbolic : List (Option (Local header variables))} {lexical : Locals Γ}
    (related : Related header variables environment Γ valuation symbolic lexical) (value : Value Γ) :
    Related header variables environment Γ valuation (none :: symbolic) (value :: lexical) := by
  intro index entry found
  cases index with
  | zero => cases found
  | succ index => exact related index entry found

end Related

/-- The finite lexical callback is otherwise opaque. Its agreement is
checked against the resolved operation, actual numbering and row. -/
def FiniteCoherence : Prop :=
  ∀ {head labels count} (selected : Resolved registry head labels)
    (_found : registry.check head labels = some selected)
    (numbering : Numbering header selected.val count)
    (locals : Locals Γ) (operands : Fin count → LexRaw) (result : Value Γ),
    Check locals (.finiteCall head labels count operands) = some result →
    ∃ row : rows.Row selected.val,
      (∀ slot, ∃ value, Check locals (operands (numbering.2 ▸ numbering.1.number slot)) = some value ∧
        Denotes header environment value (rows.input row slot)) ∧
      result = .core ((environment.result Γ selected.val).read (rows.output row))

/-- The host relations in a model preserve the constructor row result
and the directly synthesized reflexivity term. The source can use
additional symbolic rules once their relative interpretations are given. -/
structure Compatible : Prop where
  constructorResult : ∀ op (row : rows.Row op),
    (environment.host Γ).operand ((environment.result Γ op).read (rows.output row)) (rows.output row)
  reflexivity : ∀ {i : J.Obj} {d : Nat} (core proof : Synthesized Γ) (value : (Y.carrier i).At d),
    (environment.host Γ).operand core value → Binding.reflectReflexivity core = some proof →
      (environment.host Γ).operand proof ((Y.carrier i).restrict value CubeSub.weaken)
  finite : FiniteCoherence header registry environment external full supplier Γ
  extension : ∀ {symbolic lexical source i d} {term : Symbolic header variables i d} {result},
    extra symbolic source term →
    Related header variables environment Γ valuation symbolic lexical →
    Check lexical source = some result →
    Realizes header variables environment Γ valuation term result

private theorem denotes_unique {value : Value Γ} {i : J.Obj} {d : Nat} {a b : (Y.carrier i).At d}
    (first : Denotes header environment value a) (second : Denotes header environment value b) : a = b := by
  obtain ⟨core, erased, atA⟩ := first
  obtain ⟨core', erased', atB⟩ := second
  have same := Option.some.inj (erased'.symm.trans erased)
  rw [same] at atB
  have firstRead : (environment.host Γ).read (i := i) (d := d) core = some a :=
    ((environment.host Γ).read_exact _ _).mpr atA
  have lastRead : (environment.host Γ).read (i := i) (d := d) core = some b :=
    ((environment.host Γ).read_exact _ _).mpr atB
  exact Option.some.inj (firstRead.symm.trans lastRead)

private theorem call_realizes {head labels} (selected : Resolved registry head labels)
    (terms : ∀ slot : Slot selected.val,
      Symbolic header variables ((header.signature.head selected.val).inputs.scope.sort slot)
        ((header.signature.head selected.val).inputs.scope.cube slot))
    (row : rows.Row selected.val)
    (operands : ∀ slot, DemandTerm.Eval rows valuation ((terms slot).code.lower C) (rows.input row slot))
    (denotes : (environment.host Γ).operand ((environment.result Γ selected.val).read (rows.output row))
      (rows.output row)) :
    Realizes header variables environment Γ valuation (Symbolic.call heads selected terms)
      (.core ((environment.result Γ selected.val).read (rows.output row))) :=
  ⟨_, DemandTerm.Eval.call (records := rows) (env := valuation)
    (fun slot => (terms slot).code.lower C) row operands, _, rfl, denotes⟩

private theorem read_refl {lexical : Locals Γ} {point : LexRaw} {value : Value Γ}
    (checked : Check lexical (.refl point) = some value) :
    ∃ entry core proof, Check lexical point = some entry ∧ entry.eraseCore = some core ∧
      Binding.reflectReflexivity core = some proof ∧ value = .core proof := by
  change SignatureCompleteTerms.elaborate _ _ _ _ _ _ _ _ (.refl _) = _ at checked
  rw [SignatureCompleteTerms.elaborate_refl] at checked
  obtain ⟨core, checkedChild, reflected⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨entry, entryAt, erased⟩ := Option.bind_eq_some_iff.mp checkedChild
  obtain ⟨proof, reflectedCore, resultAt⟩ := Option.map_eq_some_iff.mp reflected
  exact ⟨entry, core, proof, entryAt, erased, reflectedCore, resultAt.symm⟩

namespace Compiles

variable {header variables registry heads extra environment external full supplier Γ valuation}

/-- The same model-free derivation replays in every compatible model,
with its actual successful lexical reading and relative valuation. -/
theorem interprets (laws : Compatible header variables registry extra environment external full supplier Γ valuation)
    {symbolic : List (Option (Local header variables))} {source : LexRaw} {i d}
    {term : Symbolic header variables i d}
    (translated : Compiles header variables registry heads extra symbolic source term)
    {lexical : Locals Γ} {value : Value Γ}
    (related : Related header variables environment Γ valuation symbolic lexical)
    (checked : Check lexical source = some value) :
    Realizes header variables environment Γ valuation term value := by
  induction translated generalizing lexical value with
  | localVar found =>
    obtain ⟨actual, named, realizes⟩ := related _ _ found
    have equal : actual = value := Option.some.inj (named.symm.trans checked)
    exact equal ▸ realizes
  | letE _ _ boundIH bodyIH =>
    obtain ⟨bound, boundAt, bodyAt⟩ :=
      (SignatureCompleteTerms.let_iff registry environment external full supplier _ _ _ _).mp checked
    exact bodyIH (related.push (boundIH related boundAt)) bodyAt
  | letUnrepresented _ bodyIH =>
    obtain ⟨bound, _, bodyAt⟩ :=
      (SignatureCompleteTerms.let_iff registry environment external full supplier _ _ _ _).mp checked
    exact bodyIH (related.pushUnrepresented bound) bodyAt
  | finiteCall selected found numbering terms _ childrenIH =>
    obtain ⟨row, arguments, resultAt⟩ := laws.finite selected found numbering _ _ _ checked
    subst value
    apply call_realizes header variables registry heads environment Γ valuation selected terms row
      (denotes := laws.constructorResult _ row)
    intro slot
    obtain ⟨entry, entryAt, inputAt⟩ := arguments slot
    obtain ⟨cube, evaluated, denoted⟩ := childrenIH slot related entryAt
    exact denotes_unique header environment Γ denoted inputAt ▸ evaluated
  | call selected found terms _ childrenIH =>
    change SignatureCompleteTerms.elaborate _ _ _ _ _ _ _ _ (.call _ _ _) = _ at checked
    rw [SignatureCompleteTerms.elaborate_call, found] at checked
    obtain ⟨cert, _, resultAt⟩ := Option.map_eq_some_iff.mp checked
    subst value
    apply call_realizes header variables registry heads environment Γ valuation selected terms (cert.row full).val
      (denotes := laws.constructorResult _ _)
    intro slot
    obtain ⟨core, erasedChild, inputAt⟩ := cert.typed slot
    obtain ⟨entry, entryAt, erased⟩ := Option.bind_eq_some_iff.mp erasedChild
    obtain ⟨cube, evaluated, denoted⟩ := childrenIH slot related entryAt
    change entry.eraseCore = some core at erased
    have agrees := denotes_unique header environment Γ denoted ⟨core, erased, inputAt⟩
    exact ((agrees.trans ((cert.row full).property slot).symm) ▸ evaluated)
  | refl body childIH =>
    obtain ⟨entry, core, proof, entryAt, erased, reflectedCore, resultAt⟩ :=
      read_refl header registry environment external full supplier Γ checked
    obtain ⟨cube, evaluated, denotedCore, eraseAt, denotes⟩ := childIH related entryAt
    have same : denotedCore = core := Option.some.inj (eraseAt.symm.trans erased)
    subst denotedCore
    subst value
    exact ⟨_, Symbolic.refl_evaluates _ _ _ evaluated, proof, rfl, laws.reflexivity core proof _ denotes reflectedCore⟩
  | extension _ encoded => exact laws.extension encoded related checked

/-- Direct lexical reflexivity is interpreted by one degenerate cube.
Its two signed restrictions and the reads of both face expressions give
the same value of the original lexical point. -/
theorem refl_faces (laws : Compatible header variables registry extra environment external full supplier Γ valuation)
    {symbolic : List (Option (Local header variables))} {point : LexRaw} {i d}
    {term : Symbolic header variables i d}
    (translated : Compiles header variables registry heads extra symbolic point term)
    {lexical : Locals Γ} {proof : Value Γ}
    (related : Related header variables environment Γ valuation symbolic lexical)
    (checked : Check lexical (.refl point) = some proof) :
    ∃ (entry : Value Γ) (cube : (Y.carrier i).At d),
      Check lexical point = some entry ∧ Denotes header environment entry cube ∧
      DemandTerm.Eval rows valuation (term.refl.code.lower C) ((Y.carrier i).restrict cube CubeSub.weaken) ∧
      Denotes header environment proof ((Y.carrier i).restrict cube CubeSub.weaken) ∧
      ∀ side, (Y.carrier i).restrict ((Y.carrier i).restrict cube CubeSub.weaken) (CubeSub.close side) = cube ∧
        DemandTerm.Eval rows valuation ((term.refl.restrict (CubeSub.close side)).code.lower C) cube := by
  obtain ⟨entry, core, reflected, entryAt, erased, reflectedAt, proofAt⟩ :=
    read_refl header registry environment external full supplier Γ checked
  obtain ⟨cube, evaluated, actual, reading, denotes⟩ := translated.interprets laws related entryAt
  have same : actual = core := Option.some.inj (reading.symm.trans erased)
  subst actual
  subst proof
  exact ⟨entry, cube, entryAt, ⟨core, erased, denotes⟩, term.refl_evaluates rows valuation evaluated,
    ⟨reflected, rfl, laws.reflexivity core reflected cube denotes reflectedAt⟩,
    fun side => ⟨restrict_weaken_close _ cube side, term.refl_endpoint rows valuation evaluated side⟩⟩

end Compiles

end Interpretation


section Body

/-- A written boundary clause carries its actual lexical expression and
the source-variable positions of its constructor prefix. -/
structure Clause where
  locals : List (Option (Local header variables))
  binds : ScopeBindings header variables locals
  source : LexRaw
  extension : Extension header variables registry

namespace Clause

variable {header variables registry} (clause : Clause header variables registry)

noncomputable def check (i : J.Obj) (d : Nat) :
    Option (Checked header variables registry heads clause.extension clause.locals clause.source i d) :=
  compile header variables registry heads clause.extension clause.locals clause.source i d

theorem check_iff (i : J.Obj) (d : Nat) :
    (clause.check heads i d).isSome ↔
      Nonempty (Checked header variables registry heads clause.extension clause.locals clause.source i d) :=
  compile_iff header variables registry heads clause.extension clause.locals clause.source i d

end Clause

structure DomainClause (prior : Arity J) (names : Names VarLabel prior.scope.Variable) where
  parent : J.Obj
  dimension : Nat
  observe : Independent.Observation J parent dimension
  expected : Clause header names registry

namespace DomainClause

variable {header registry} {arity : Arity J} {names : Names VarLabel arity.scope.Variable}
  (source : DomainClause header registry arity names)

noncomputable def lower : Option (Independent.Index (J := J) table) :=
  (source.expected.check heads source.parent source.dimension).map fun checked =>
    ⟨source.parent, source.dimension, source.observe, checked.body.term⟩

theorem lower_exact {target : Independent.Index (J := J) table} (found : source.lower heads = some target) :
    ∃ checked, source.expected.check heads source.parent source.dimension = some checked ∧
      target = ⟨source.parent, source.dimension, source.observe, checked.body.term⟩ := by
  obtain ⟨checked, accepted, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨checked, accepted, rfl⟩

end DomainClause

/-- Each expected index is compiled in the actual earlier slots of its
raw declaration, before any constructor-row interpretation is chosen. -/
inductive Domains : ∀ {layout arity}, Layout.Fits J layout arity → Type (m+1) where
  | empty : Domains (.empty : Layout.Fits J .empty .empty)
  | extend {layout arity} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      {fit : Layout.Fits J layout arity} (earlier : Domains fit)
      (names : Names VarLabel layout.Slot)
      (fields : I → Option (DomainClause header registry arity (fit.bindings names))) :
      Domains (Layout.Fits.extend (sort := sort) (cube := cube) fit)

namespace Domains

variable {header registry}

noncomputable def lower : ∀ {layout arity} {fit : Layout.Fits J layout arity},
    Domains header registry fit → Option (Independent.Domains (J := J) table layout)
  | _, _, _, .empty => some .empty
  | _, _, _, .extend earlier names fields => do
    let prior ← lower earlier
    let next ← DeclarativeRaw.Named.Assembly.collect DeclarativeRaw.Assembly.classical (fun slot =>
      match fields slot with
      | none => some none
      | some field => (field.lower heads).map some)
    return .extend prior names next

theorem lower_exact {layout arity} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
    {fit : Layout.Fits J layout arity} (earlier : Domains header registry fit)
    (names : Names VarLabel layout.Slot) (fields : I → Option (DomainClause header registry arity (fit.bindings names)))
    {target : Independent.Domains (J := J) table (.extend layout I)}
    (found : lower heads (.extend (sort := sort) (cube := cube) earlier names fields) = some target) :
    ∃ prior next, target = .extend prior names next ∧ lower heads earlier = some prior ∧
      ∀ slot, (match fields slot with
        | none => some none
        | some field => (field.lower heads).map some) = some (next slot) := by
  simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at found
  obtain ⟨prior, earlierRead, next, fieldsRead, same⟩ := found
  exact ⟨prior, next, (Option.some.inj same).symm, earlierRead, DeclarativeRaw.Named.Assembly.collect_exact _ fieldsRead⟩

end Domains

structure Equation (i : J.Obj) (d : Nat) where
  subject : Table.HeadName (RootLabel := RootLabel) (Token := Token)
  observe : Independent.Observation J i d
  names : ∀ ref : table.RawReference subject, Names VarLabel (table.rawLayout ref.val).Slot
  rhs : ∀ ref : header.names.Reference subject,
    Clause header ((header.inputFit ref.val).bindings (names (header.rawReference ref))) registry

namespace Equation

variable {header registry} {i d} (source : Equation header registry i d)

noncomputable def lower : Option (Independent.Equation table i d) :=
  match header.names.read source.subject with
  | none => none
  | some ref => ((source.rhs ref).check heads i d).map fun checked =>
    ⟨source.subject, source.observe, source.names, fun _ => checked.body.term⟩

theorem lower_exact {target : Independent.Equation table i d} (found : source.lower heads = some target) :
    ∃ ref, header.names.read source.subject = some ref ∧
      ∃ checked, (source.rhs ref).check heads i d = some checked ∧
        target = ⟨source.subject, source.observe, source.names, fun _ => checked.body.term⟩ := by
  unfold lower at found
  cases selected : header.names.read source.subject with
  | none => simp [selected] at found
  | some ref =>
    rw [selected] at found
    obtain ⟨checked, accepted, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨ref, rfl, checked, accepted, rfl⟩

end Equation

structure Cell where
  subject : Table.HeadName (RootLabel := RootLabel) (Token := Token)
  dimension : Nat
  names : ∀ ref : table.RawReference subject, Names VarLabel (table.rawLayout ref.val).Slot
  endpoint : (ref : header.names.Reference subject) → Bool →
    Clause header ((header.inputFit ref.val).bindings (names (header.rawReference ref))) registry

namespace Cell

variable {header registry} (source : Cell header registry)

noncomputable def checkEndpoints (ref : header.names.Reference source.subject) :=
  DeclarativeRaw.Named.Assembly.collect DeclarativeRaw.Assembly.classical (fun side : ULift.{m,0} Bool =>
    (source.endpoint ref side.down).check heads (header.signature.head ref.val).sort source.dimension)

noncomputable def lower : Option (Independent.Cell (J := J) table) :=
  match header.names.read source.subject with
  | none => none
  | some ref => (source.checkEndpoints heads ref).map fun checked =>
    ⟨source.subject, source.dimension, source.names, fun _ side => (checked ⟨side⟩).body.term⟩

theorem lower_exact {target : Independent.Cell (J := J) table} (found : source.lower heads = some target) :
    ∃ ref, header.names.read source.subject = some ref ∧
      ∃ checked, source.checkEndpoints heads ref = some checked ∧
        target = ⟨source.subject, source.dimension, source.names, fun _ side => (checked ⟨side⟩).body.term⟩ ∧
        ∀ side, (source.endpoint ref side).check heads (header.signature.head ref.val).sort source.dimension =
          some (checked ⟨side⟩) := by
  unfold lower at found
  cases selected : header.names.read source.subject with
  | none => simp [selected] at found
  | some ref =>
    rw [selected] at found
    obtain ⟨checked, accepted, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨ref, rfl, checked, accepted, rfl, fun side => DeclarativeRaw.Named.Assembly.collect_exact _ accepted ⟨side⟩⟩

end Cell

private noncomputable def rawFit (op : table.RawOperation) :
    Layout.Fits J (table.rawLayout op) (header.signature.head (header.typedOperation op)).inputs :=
  congrArg table.rawLayout (header.raw_typed_inverse op) ▸ header.inputFit (header.typedOperation op)

/-- The whole body is written with actual lexical syntax under the
resolved input layouts of the checked raw profile. -/
structure BodySource where
  arguments : ∀ op : table.RawOperation, Domains header registry (rawFit header op)
  IndexLaw : J.Obj → Nat → Type m
  index : ∀ {i d}, IndexLaw i d → Equation header registry i d
  Identity : Type m
  identity : Identity → Cell header registry

namespace BodySource

variable {header registry} (source : BodySource header registry)

abbrev IndexKey := (i : J.Obj) × (d : Nat) × source.IndexLaw i d

noncomputable def lower : Option (Independent.Body (J := J) table) := do
  let arguments ← DeclarativeRaw.Named.Assembly.collect DeclarativeRaw.Assembly.classical
    (fun op => (source.arguments op).lower heads)
  let laws ← DeclarativeRaw.Named.Assembly.collect DeclarativeRaw.Assembly.classical
    (fun law : source.IndexKey => (source.index law.2.2).lower heads)
  let cells ← DeclarativeRaw.Named.Assembly.collect DeclarativeRaw.Assembly.classical
    (fun cell => (source.identity cell).lower heads)
  return ⟨arguments, source.IndexLaw, fun law => laws ⟨_, _, law⟩, source.Identity, cells⟩

/-- Every emitted clause is exactly the result of checking the matching
word of the original source, including every infinitary field. -/
theorem lower_exact {target : Independent.Body (J := J) table} (found : source.lower heads = some target) :
    ∃ (args : ∀ op : table.RawOperation, Independent.Domains (J := J) table (table.rawLayout op))
      (laws : ∀ law : source.IndexKey, Independent.Equation (J := J) table law.1 law.2.1)
      (cells : source.Identity → Independent.Cell (J := J) table),
      target = ⟨args, source.IndexLaw, fun law => laws (⟨_, _, law⟩ : source.IndexKey), source.Identity, cells⟩ ∧
      (∀ op, (source.arguments op).lower heads = some (args op)) ∧
      (∀ law : source.IndexKey, (source.index law.2.2).lower heads = some (laws law)) ∧
      (∀ cell, (source.identity cell).lower heads = some (cells cell)) := by
  simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at found
  obtain ⟨args, argsRead, laws, lawsRead, cells, cellsRead, same⟩ := found
  exact ⟨args, laws, cells, (Option.some.inj same).symm, DeclarativeRaw.Named.Assembly.collect_exact _ argsRead,
    DeclarativeRaw.Named.Assembly.collect_exact _ lawsRead, DeclarativeRaw.Named.Assembly.collect_exact _ cellsRead⟩

end BodySource

end Body


section Append

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

variable {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

set_option hygiene false in
local notation "Joined" => SignatureLexicalBoundaryLowering.joinedHeader earlier table headers

/-- A fresh body can be compiled independently of every row model.
Inherited operations are named in the joined table and keep their
previously checked bodies. -/
structure AppendSource (earlier : Stage) where
  Root : Type m
  Label : Type m
  table : Table SortLabel VarLabel Token Root Label
  headers : Table.Checked sorts table
  registry : HeadResolution.Registry (Joined).interleaved
  heads : HeadNames (Joined) registry
  arguments : ∀ op : table.RawOperation,
    Domains (Joined) registry (SignatureLexicalBoundaryLowering.freshFit earlier table headers op)
  IndexLaw : J.Obj → Nat → Type m
  index : ∀ {i d}, IndexLaw i d → Equation (Joined) registry i d
  Identity : Type m
  identity : Identity → Cell (Joined) registry

namespace AppendSource

variable {earlier : Stage} (source : AppendSource earlier)

abbrev IndexKey := (i : J.Obj) × (d : Nat) × source.IndexLaw i d

structure Accepted where
  arguments : ∀ op : source.table.RawOperation,
    Independent.Domains (J := J) (Table.append earlier.table source.table) (source.table.rawLayout op)
  index : ∀ law : source.IndexKey,
    Independent.Equation (J := J) (Table.append earlier.table source.table) law.1 law.2.1
  identity : source.Identity → Independent.Cell (J := J) (Table.append earlier.table source.table)
  argumentsExact : ∀ op, (source.arguments op).lower source.heads = some (arguments op)
  indexExact : ∀ law : source.IndexKey, (source.index law.2.2).lower source.heads = some (index law)
  identityExact : ∀ cell, (source.identity cell).lower source.heads = some (identity cell)

noncomputable def check : Option source.Accepted := do
  let arguments ← (DeclarativeRaw.Named.Assembly.collect DeclarativeRaw.Assembly.classical
    (fun op => (source.arguments op).lower source.heads)).attach
  let index ← (DeclarativeRaw.Named.Assembly.collect DeclarativeRaw.Assembly.classical
    (fun law : source.IndexKey => (source.index law.2.2).lower source.heads)).attach
  let identity ← (DeclarativeRaw.Named.Assembly.collect DeclarativeRaw.Assembly.classical
    (fun cell => (source.identity cell).lower source.heads)).attach
  return ⟨arguments.val, index.val, identity.val,
    DeclarativeRaw.Named.Assembly.collect_exact _ arguments.property,
    DeclarativeRaw.Named.Assembly.collect_exact _ index.property,
    DeclarativeRaw.Named.Assembly.collect_exact _ identity.property⟩

namespace Accepted

variable {source} (accepted : source.Accepted)

def request : AdaptiveSequential.Request earlier where
  Root := source.Root
  Label := source.Label
  table := source.table
  headers := source.headers
  addition := {
    arguments := accepted.arguments
    IndexLaw := source.IndexLaw
    index := fun law => accepted.index ⟨_, _, law⟩
    Identity := source.Identity
    identity := accepted.identity }

theorem replay : source.check = some accepted := by
  unfold check
  rw [Option.attach_eq_some _ ⟨accepted.arguments, DeclarativeRaw.Named.Assembly.collect_of_exact _
    DeclarativeRaw.Assembly.classical_complete _ accepted.argumentsExact⟩]
  change (Option.attach _).bind _ = _
  rw [Option.attach_eq_some _ ⟨accepted.index, DeclarativeRaw.Named.Assembly.collect_of_exact _
    DeclarativeRaw.Assembly.classical_complete _ accepted.indexExact⟩]
  change (Option.attach _).bind _ = _
  rw [Option.attach_eq_some _ ⟨accepted.identity, DeclarativeRaw.Named.Assembly.collect_of_exact _
    DeclarativeRaw.Assembly.classical_complete _ accepted.identityExact⟩]
  exact congrArg some (by cases accepted; rfl)

end Accepted

noncomputable def lower : Option (AdaptiveSequential.Request earlier) :=
  source.check.map Accepted.request

theorem lower_exact {request : AdaptiveSequential.Request earlier} :
    source.lower = some request ↔ ∃ accepted : source.Accepted, accepted.request = request := by
  unfold lower
  rw [Option.map_eq_some_iff]
  exact ⟨fun ⟨accepted, _, same⟩ => ⟨accepted, same⟩,
    fun ⟨accepted, same⟩ => ⟨accepted, accepted.replay, same⟩⟩

end AppendSource

/-- The formation may select which fresh raw source it introduces, but
checking its symbolic body requires no choice of a semantic model. -/
abbrev BinderSource :=
  ∀ (Γ : Context.{u}) (_locals : Locals Γ), TypeForm Γ → (earlier : Stage) →
    Option (AppendSource earlier)

noncomputable def lowerer {TermSyntax : Type v} :
    SignatureLexicalGuardCertification.Lowerer.{u} C sorts sortEq VarLabel Token TermSyntax
      (BinderSource.{m,u} (C := C) (sorts := sorts) (sortEq := sortEq) (VarLabel := VarLabel) (Token := Token)) :=
  fun Γ locals decl formed earlier => (decl.binder Γ locals formed earlier).bind AppendSource.lower

theorem lowerer_exact {TermSyntax : Type v} {Γ : Context.{u}} {locals : Locals Γ}
    {decl : SignatureLexicalGuardCertification.Declaration TermSyntax
      (BinderSource.{m,u} (C := C) (sorts := sorts) (sortEq := sortEq) (VarLabel := VarLabel) (Token := Token))}
    {formed : TypeForm Γ} {earlier : Stage} {request : AdaptiveSequential.Request earlier} :
    lowerer Γ locals decl formed earlier = some request ↔
      ∃ source, decl.binder Γ locals formed earlier = some source ∧
        ∃ accepted : source.Accepted, accepted.request = request := by
  rw [lowerer, Option.bind_eq_some_iff]
  exact exists_congr fun source => and_congr_right fun _ => source.lower_exact

end Append

end NatCubical.Glue.Sections.SignatureIntrinsicBoundaries
