import CubicalSignatureConsequentDisplayedLimits

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw

open LedgerIteration ConstructorCharts ScheduledTarget
open BoundSides (CubeSub)
open Signature

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {scope : DemandScope.{m,m,m} J}

/-- The structural syntax carries binder addresses and constructor
    instances, but no inferred result or premise derivations. An
    instance may select arbitrary external typed indices. -/
inductive Expr (sig : Signature J) (scope : DemandScope.{m,m,m} J) : Type (m+1) where
  | var (name : scope.Variable)
  | restrict {d e : Nat} (sub : CubeSub d e) (body : Expr sig scope)
  | project {i k : J.Obj} (arrow : J.Hom i k) (body : Expr sig scope)
  | call (op : sig.Operation) (args : (sig.head op).inputs.scope.Variable → Expr sig scope)

namespace Expr

/-- Resolution is declarative, with every actual argument of a
    constructor instance required at its specified sort and cube. -/
inductive Reads : Expr sig scope → {i : J.Obj} → {d : Nat} → Code sig scope i d → Prop where
  | var (name : scope.Variable) : Reads (.var name) (.var name)
  | restrict {i d e} (sub : CubeSub d e) {body} {code : Code sig scope i d} :
      Reads body code → Reads (.restrict sub body) (.restrict sub code)
  | project {i k d} (arrow : J.Hom i k) {body} {code : Code sig scope i d} :
      Reads body code → Reads (.project arrow body) (.project arrow code)
  | call (op : sig.Operation) {args : (sig.head op).inputs.scope.Variable → Expr sig scope}
      {codes : ∀ slot, Code sig scope ((sig.head op).inputs.scope.sort slot) ((sig.head op).inputs.scope.cube slot)} :
      (∀ slot, Reads (args slot) (codes slot)) → Reads (.call op args) (.apply op codes)

def erase : ∀ {i d}, Code sig scope i d → Expr sig scope
  | _, _, .var name => .var name
  | _, _, .restrict sub code => .restrict sub (erase code)
  | _, _, .project arrow code => .project arrow (erase code)
  | _, _, .apply op codes => .call op fun slot => erase (codes slot)

theorem reads_erasure {i d} (code : Code sig scope i d) : Reads (erase code) code := by
  induction code with
  | var name => exact .var name
  | restrict sub _ read => exact .restrict sub read
  | project arrow _ read => exact .project arrow read
  | apply op _ each => exact .call op each

theorem reads_iff_erasure {i d} {raw : Expr sig scope} {code : Code sig scope i d} :
    Reads raw code ↔ raw = erase code := by
  constructor
  · intro reads
    induction reads with
    | var name => rfl
    | restrict sub _ ih => exact congrArg (Expr.restrict sub) ih
    | project arrow _ ih => exact congrArg (Expr.project arrow) ih
    | call op _ ih => exact congrArg (Expr.call op) (funext ih)
  · rintro rfl
    exact reads_erasure code

end Expr

/-- A written fibre index in the scope of the earlier arguments. -/
structure Index (sig : Signature J) (prior : Arity J) (sort : J.Obj) (cube : Nat) where
  parent : J.Obj
  dimension : Nat
  arrow : J.Hom sort parent
  face : CubeSub cube dimension
  expected : Expr sig prior.scope

namespace Index

def erase {prior : Arity J} {sort cube} (value : IndexAt sig prior.scope sort cube) : Index sig prior sort cube :=
  ⟨value.parent, value.indexCube, value.project, value.restrict, Expr.erase value.expected⟩

end Index

/-- A dependent input telescope retains all of its argument positions. -/
inductive Telescope (sig : Signature J) : Arity J → Type (m+1) where
  | empty : Telescope sig .empty
  | extend {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      (earlier : Telescope sig prior) (indices : ∀ slot, Option (Index sig prior (sort slot) (cube slot))) :
      Telescope sig (.extend prior I sort cube)

namespace Telescope

def erase : ∀ {arity}, Context sig arity → Telescope sig arity
  | _, .empty => .empty
  | _, .extend earlier indices => .extend (erase earlier) fun slot => (indices slot).map Index.erase

/-- No field can be added, omitted or changed in a read context.
    Each index is read in exactly its lexical prefix. -/
inductive Reads : ∀ {arity : Arity J}, Telescope sig arity → Context sig arity → Prop where
  | empty : Reads .empty .empty
  | extend {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      {raw : Telescope sig prior} {written : Context sig prior}
      {fields : ∀ slot, Option (Index sig prior (sort slot) (cube slot))}
      {decoded : ∀ slot, Option (IndexAt sig prior.scope (sort slot) (cube slot))} :
      Reads raw written → (∀ slot, fields slot = (decoded slot).map Index.erase) →
      Reads (.extend raw fields) (.extend written decoded)

theorem reads_erasure {arity} (written : Context sig arity) : Reads (erase written) written := by
  induction written with
  | empty => exact .empty
  | extend earlier fields ih => exact .extend ih fun _ => rfl

theorem reads_iff_erasure {arity} {raw : Telescope sig arity} {written : Context sig arity} :
    Reads raw written ↔ raw = erase written := by
  constructor
  · intro reads
    induction reads with
    | empty => rfl
    | extend _ fields ih =>
      cases ih
      exact congrArg (Telescope.extend _) (funext fields)
  · rintro rfl
    exact reads_erasure written

end Telescope

def PrefixAssumptions (C : DiagramChain.{m,m,m,m} S J) {arity : Arity J}
    (earlier : Context sig arity) (test : DemandTest (sig.profile C) arity.scope) : Prop :=
  ∃ guard, earlier.test C guard = test

/-- Each raw index program is licensed in its actual prefix by typed
    entailment. A constructor it calls consults the fully decoded,
    actual dependent domains of that constructor. -/
def PrefixTyped (C : DiagramChain.{m,m,m,m} S J) (domains : Domains sig) :
    ∀ {arity : Arity J}, Context sig arity → Prop
  | _, .empty => True
  | _, .extend earlier fields => PrefixTyped C domains earlier ∧
      ∀ slot : {slot // (fields slot).isSome},
        ((fields slot.val).get slot.property).expected.Licensed domains C
          (DemandTest.Entails (domains.templates C) (PrefixAssumptions C earlier))

/-- Checking the actual prefix guards suffices for the index evaluation
    even in a target where a fibre over its resulting value is empty. -/
theorem index_total {domains : Domains sig} {arity : Arity J} (earlier : Context sig arity)
    {i d} {code : Code sig arity.scope i d}
    (typed : code.Licensed domains C (DemandTest.Entails (domains.templates C) (PrefixAssumptions C earlier)))
    {Y : Diagram.{m,m,m} J}
    {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y}
    (full : FullTarget records (domains.templates C)) (env : arity.scope.Env Y) (valid : earlier.Valid records env) :
    ∃ value, DemandTerm.Eval records env (code.lower C) value := by
  apply DemandTerm.Licensed.evaluate full env _ (typed.lower domains (fun _ derives => derives))
  intro _ derives
  apply derives.sound full env
  rintro _ ⟨guard, rfl⟩
  exact ((earlier.valid_iff_checks records full.functional env).mp valid) guard

/-- Sorts, signed faces and structural projections are explicit in the
    source, while the right-hand expression is still raw. -/
structure RawEquation (sig : Signature J) (i : J.Obj) (d : Nat) where
  op : sig.Operation
  face : CubeSub (sig.head op).cube d
  arrow : J.Hom (sig.head op).sort i
  rhs : Expr sig (sig.head op).inputs.scope

structure Source (sig : Signature J) where
  arguments : ∀ op : sig.Operation, Telescope sig (sig.head op).inputs
  IndexLaw : J.Obj → Nat → Type m
  index : ∀ {i d}, IndexLaw i d → RawEquation sig i d
  Cell : Type m
  cell : Cell → sig.Operation
  dimension : Cell → Nat
  endpoint : ∀ name : Cell, Bool → Expr sig (sig.head (cell name)).inputs.scope

namespace Source

variable (source : Source sig)

def LawAssumptions (C : DiagramChain.{m,m,m,m} S J) (domains : Domains sig) (op : sig.Operation) :=
  DemandTest.Entails (domains.templates C) (PrefixAssumptions C (domains.context op))

/-- Typed declarative proof data, with scope and entailment tracked
    separately, makes no enumeration or decidability assumption. -/
structure ReadTerm (C : DiagramChain.{m,m,m,m} S J) (domains : Domains sig) (op : sig.Operation)
    (expr : Expr sig (sig.head op).inputs.scope) (i : J.Obj) (d : Nat) where
  code : Code sig (sig.head op).inputs.scope i d
  reads : Expr.Reads expr code
  typed : code.Licensed domains C (LawAssumptions C domains op)

/-- The complete certificate for an actual raw package, including all
    constructors, all prefixes and both sides of all higher cells. -/
structure Certificate (C : DiagramChain.{m,m,m,m} S J) where
  domains : Domains sig
  reads : ∀ op, Telescope.Reads (source.arguments op) (domains.context op)
  prefixes : ∀ op, PrefixTyped C domains (domains.context op)
  index : ∀ {i d} (name : source.IndexLaw i d),
    ReadTerm C domains (source.index name).op (source.index name).rhs i d
  dimension : ∀ name, (sig.head (source.cell name)).cube = source.dimension name + 1
  face : ∀ name side, ReadTerm C domains (source.cell name) (source.endpoint name side)
    (sig.head (source.cell name)).sort (source.dimension name)

def Admissible (C : DiagramChain.{m,m,m,m} S J) : Prop :=
  ∃ domains : Domains sig,
    (∀ op, Telescope.Reads (source.arguments op) (domains.context op)) ∧
    (∀ op, PrefixTyped C domains (domains.context op)) ∧
    (∀ {i d} (name : source.IndexLaw i d),
      ∃ code : Code sig (sig.head (source.index name).op).inputs.scope i d,
        Expr.Reads (source.index name).rhs code ∧ code.Licensed domains C (LawAssumptions C domains (source.index name).op)) ∧
    (∀ name, (sig.head (source.cell name)).cube = source.dimension name + 1) ∧
    (∀ name side,
      ∃ code : Code sig (sig.head (source.cell name)).inputs.scope (sig.head (source.cell name)).sort (source.dimension name),
        Expr.Reads (source.endpoint name side) code ∧ code.Licensed domains C (LawAssumptions C domains (source.cell name)))

/-- A complete declarative input criterion, including arbitrary law
    families and all actual argument slots. Its converse chooses typed
    witnesses and is a certificate extraction, not a decision procedure. -/
theorem certificate_iff : Nonempty (source.Certificate C) ↔ source.Admissible C := by
  constructor
  · rintro ⟨cert⟩
    exact ⟨cert.domains, cert.reads, cert.prefixes,
      fun name => ⟨(cert.index name).code, (cert.index name).reads, (cert.index name).typed⟩, cert.dimension,
      fun name side => ⟨(cert.face name side).code, (cert.face name side).reads, (cert.face name side).typed⟩⟩
  · rintro ⟨domains, reads, prefixes, indices, cells, faces⟩
    refine ⟨⟨domains, reads, prefixes, ?_, cells, ?_⟩⟩
    · intro i d name
      exact ⟨Classical.choose (indices name), (Classical.choose_spec (indices name)).1, (Classical.choose_spec (indices name)).2⟩
    · intro name side
      exact ⟨Classical.choose (faces name side), (Classical.choose_spec (faces name side)).1,
        (Classical.choose_spec (faces name side)).2⟩

namespace Certificate

variable {source} (cert : source.Certificate C)

def lower : Presentation sig where
  domains := cert.domains
  IndexLaw := source.IndexLaw
  indexEquation name :=
    ⟨(source.index name).op, (source.index name).face, (source.index name).arrow, (cert.index name).code⟩
  Identity := source.Cell
  cell := source.cell
  dimension := source.dimension
  identity name := ⟨cert.dimension name, fun side => (cert.face name side).code⟩

theorem typed : ConsequentLaws.Typed (C := C) cert.lower := by
  intro i d law
  cases law with
  | index name => exact (cert.index name).typed
  | endpoint name side => exact (cert.face name side).typed

def original {i d} (law : cert.lower.Law i d) : Expr sig (sig.head (cert.lower.equation law).op).inputs.scope :=
  match law with
  | .index name => (source.index name).rhs
  | .endpoint name side => source.endpoint name side

theorem reads_original {i d} (law : cert.lower.Law i d) :
    Expr.Reads (cert.original law) (cert.lower.equation law).result := by
  cases law with
  | index name => exact (cert.index name).reads
  | endpoint name side => exact (cert.face name side).reads

end Certificate

end Source

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw
