import CubicalPrincipalMatchingMultiSortedBoundaries
import CubicalRussellUniverse

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open BoundSides (CubeSub)
open ConstructorCharts

universe m

/-- A small constructor context grows by an ordinary decoded argument
    or a family of such arguments indexed by an external small type. -/
inductive Arity (J : SortCategory.{m,m}) : Type (m + 1) where
  | empty
  | extend (prior : Arity J) (Index : Type m) (sort : Index → J.Obj) (cube : Index → Nat)

namespace Arity

variable {J : SortCategory.{m,m}}

def small (prior : Arity J) (sort : J.Obj) (cube : Nat) : Arity J :=
  .extend prior PUnit (fun _ => sort) (fun _ => cube)

def scope : Arity J → DemandScope.{m,m,m} J
  | .empty => ⟨PEmpty, PEmpty.elim, PEmpty.elim⟩
  | .extend prior index sort cube =>
    ⟨Sum (scope prior).Variable index, Sum.elim (scope prior).sort sort, Sum.elim (scope prior).cube cube⟩

end Arity

structure Head (J : SortCategory.{m,m}) where
  inputs : Arity J
  sort : J.Obj
  cube : Nat

/-- A large external binder selects a constructor instance. In contrast,
    an externally indexed small product stays in the actual input table. -/
inductive Declaration (J : SortCategory.{m,m}) : Type (m + 1) where
  | decoded (head : Head J)
  | external (Index : Type m) (body : Index → Declaration J)

namespace Declaration

variable {J : SortCategory.{m,m}}

def Instance : Declaration J → Type m
  | .decoded _ => PUnit
  | .external index body => (tag : index) × (body tag).Instance

def head : (decl : Declaration J) → decl.Instance → Head J
  | .decoded head, _ => head
  | .external _ body, instanceName => (body instanceName.1).head instanceName.2

end Declaration

structure Signature (J : SortCategory.{m,m}) where
  Constructor : Type m
  declare : Constructor → Declaration J

namespace Signature

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} (C : DiagramChain.{m,m,m,m} S J)
  (sig : Signature J)

abbrev Operation := (name : sig.Constructor) × (sig.declare name).Instance

abbrev head (op : sig.Operation) := (sig.declare op.1).head op.2

/-- The source declaration syntax generates the row signature, including
    the external instances, every argument position, and its actual sort. -/
def profile : SupportBoundRowChain.{m,m,m,m,m,m,m} C where
  Operation := sig.Operation
  Slot op := (sig.head op).inputs.scope.Variable
  inputSort op := (sig.head op).inputs.scope.sort
  inputCube op := (sig.head op).inputs.scope.cube
  outputSort op := (sig.head op).sort
  outputCube op := (sig.head op).cube
  Row _ _ := PEmpty
  input _ {_} row _ := PEmpty.elim row
  output _ {_} row := PEmpty.elim row
  advance _ row := row
  input_move _ row _ := PEmpty.elim row
  output_move _ row := PEmpty.elim row

/-- Saturated constructor applications after instantiating the large
    external binders. Recursive terms may fill each small product slot. -/
inductive Code (sig : Signature J) (scope : DemandScope.{m,m,m} J) : J.Obj → Nat → Type (m + 1) where
  | var (name : scope.Variable) : Code sig scope (scope.sort name) (scope.cube name)
  | restrict {i d e} (sub : CubeSub d e) : Code sig scope i d → Code sig scope i e
  | project {i k d} (arrow : J.Hom i k) : Code sig scope i d → Code sig scope k d
  | apply (op : sig.Operation)
      (arguments : ∀ slot : (sig.head op).inputs.scope.Variable,
        Code sig scope ((sig.head op).inputs.scope.sort slot) ((sig.head op).inputs.scope.cube slot)) :
      Code sig scope (sig.head op).sort (sig.head op).cube

namespace Code

variable {C sig} {scope target : DemandScope.{m,m,m} J}

def lower (C : DiagramChain.{m,m,m,m} S J) :
    ∀ {i d}, Code sig scope i d → DemandTerm (sig.profile C) scope i d
  | _, _, .var name => .var name
  | _, _, .restrict sub child => .restrict sub (lower C child)
  | _, _, .project arrow child => .project arrow (lower C child)
  | _, _, .apply op arguments => DemandTerm.call (R := sig.profile C) (scope := scope) op (fun slot => lower C (arguments slot))

abbrev Substitution (sig : Signature J) (scope target : DemandScope.{m,m,m} J) :=
  ∀ name : scope.Variable, Code sig target (scope.sort name) (scope.cube name)

def substitute (entry : Substitution sig scope target) : ∀ {i d}, Code sig scope i d → Code sig target i d
  | _, _, .var name => entry name
  | _, _, .restrict sub child => .restrict sub (substitute entry child)
  | _, _, .project arrow child => .project arrow (substitute entry child)
  | _, _, .apply op arguments => .apply op (fun slot => substitute entry (arguments slot))

theorem lower_substitute {i d} (entry : Substitution sig scope target) (code : Code sig scope i d) :
    (code.substitute entry).lower C = (code.lower C).substitutePositive (fun name => (entry name).lower C) := by
  induction code with
  | var name => rfl
  | restrict sub child ih => exact congrArg (DemandTerm.restrict sub) ih
  | project arrow child ih => exact congrArg (DemandTerm.project arrow) ih
  | apply op children ih => exact congrArg (DemandTerm.call (R := sig.profile C) (scope := target) op) (funext ih)

theorem substitution_evaluates_iff {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y)
    (functional : LedgerIteration.TargetEvaluation.Functional records)
    {source : scope.Env Y} {destination : target.Env Y} {i d}
    (entry : Substitution sig scope target) (code : Code sig scope i d)
    (read : ∀ name, DemandTerm.Eval records destination ((entry name).lower C) (source name))
    (value : (Y.carrier i).At d) :
    DemandTerm.Eval records destination ((code.substitute entry).lower C) value ↔
      DemandTerm.Eval records source (code.lower C) value := by
  rw [code.lower_substitute entry]
  exact DemandTerm.eval_substitutePositive_iff read functional (code.lower C) value

end Code
/-- A decoded fibre can depend on any computed term in the preceding
    context. The new argument is checked by restricting and projecting it. -/
structure IndexAt (sig : Signature J) (scope : DemandScope.{m,m,m} J) (sort : J.Obj) (cube : Nat) where
  parent : J.Obj
  indexCube : Nat
  project : J.Hom sort parent
  restrict : CubeSub cube indexCube
  expected : Code sig scope parent indexCube

/-- Dependencies in an argument telescope refer only to its earlier
    entries. Every member of an external small product can have its own fibre. -/
inductive Context (sig : Signature J) : Arity J → Type (m + 1) where
  | empty : Context sig .empty
  | extend {prior index sort cube} (base : Context sig prior)
      (fibres : ∀ tag : index, Option (IndexAt sig prior.scope (sort tag) (cube tag))) :
      Context sig (.extend prior index sort cube)

namespace Context

variable {sig C} {args : Arity J}

def Guard : ∀ {args}, Context sig args → Type m
  | _, .empty => PEmpty
  | _, .extend base fibres => Sum base.Guard {tag // (fibres tag).isSome}

def test (C : DiagramChain.{m,m,m,m} S J) :
    ∀ {args} (context : Context sig args), context.Guard → DemandTest (sig.profile C) args.scope
  | _, .empty, guard => PEmpty.elim guard
  | .extend prior index sort cube, .extend base fibres, guard =>
    let scope := (Arity.extend prior index sort cube).scope
    let weaken : DemandSubstitution (sig.profile C) prior.scope scope :=
      fun name => DemandTerm.var (scope := scope) (.inl name)
    match (show Sum base.Guard {tag // (fibres tag).isSome} from guard) with
    | .inl old => (base.test C old).substitutePositive weaken
    | .inr tag =>
      let fibre := (fibres tag.val).get tag.property
      let observed := DemandTerm.project fibre.project
        (DemandTerm.restrict fibre.restrict (DemandTerm.var (scope := scope) (.inr tag.val)))
      .equal observed ((fibre.expected.lower C).substitutePositive weaken)

variable {Y : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y)

def Valid : ∀ {args}, Context sig args → args.scope.Env Y → Prop
  | _, .empty, _ => True
  | .extend prior index sort _, .extend base fibres, env =>
    let earlier : prior.scope.Env Y := fun name => env (.inl name)
    Valid base earlier ∧ ∀ tag : {tag : index // (fibres tag).isSome},
      let fibre := (fibres tag.val).get tag.property
      DemandTerm.Eval records earlier (fibre.expected.lower C)
        ((Y.arrow fibre.project).apply ((Y.carrier (sort tag.val)).restrict (env (.inr tag.val)) fibre.restrict))

/-- These generated operation guards express membership in the actual
    successively computed fibres, including all external argument slots. -/
theorem valid_iff_checks (functional : LedgerIteration.TargetEvaluation.Functional records)
    (context : Context sig args) :
    ∀ env, context.Valid records env ↔ ∀ guard, (context.test C guard).Holds records env := by
  induction context with
  | empty =>
    intro env
    exact ⟨fun _ impossible => PEmpty.elim impossible, fun _ => True.intro⟩
  | @extend prior index sort cube base fibres fromBase =>
    intro env
    let scope := (Arity.extend prior index sort cube).scope
    let earlier : prior.scope.Env Y := fun name => env (.inl name)
    let weaken : DemandSubstitution (sig.profile C) prior.scope scope :=
      fun name => DemandTerm.var (scope := scope) (.inl name)
    have earlierReads : ∀ name, DemandTerm.Eval records env (weaken name) (earlier name) :=
      fun name => DemandTerm.Eval.var (scope := scope) (.inl name)
    have priorTest (guard : base.Guard) :
        ((Context.extend base fibres).test C (.inl guard)).Holds records env ↔
          (base.test C guard).Holds records earlier :=
      DemandTest.holds_substitutePositive_iff weaken earlierReads functional (base.test C guard)
    have fibreTest (tag : {tag : index // (fibres tag).isSome}) :
        let fibre := (fibres tag.val).get tag.property
        ((Context.extend base fibres).test C (.inr tag)).Holds records env ↔
        DemandTerm.Eval records earlier (fibre.expected.lower C)
          ((Y.arrow fibre.project).apply ((Y.carrier (sort tag.val)).restrict (env (.inr tag.val)) fibre.restrict)) := by
      let fibre := (fibres tag.val).get tag.property
      let source := DemandTerm.var (R := sig.profile C) (scope := scope) (.inr tag.val)
      let view := DemandTerm.project fibre.project (DemandTerm.restrict fibre.restrict source)
      let actual := (Y.arrow fibre.project).apply ((Y.carrier (sort tag.val)).restrict (env (.inr tag.val)) fibre.restrict)
      have viewReads : DemandTerm.Eval records env view actual :=
        .project fibre.project (.restrict fibre.restrict (DemandTerm.Eval.var (scope := scope) (.inr tag.val)))
      change (∃ value, DemandTerm.Eval records env view value ∧
        DemandTerm.Eval records env ((fibre.expected.lower C).substitutePositive weaken) value) ↔ _
      refine Iff.trans ?_ (DemandTerm.eval_substitutePositive_iff earlierReads functional (fibre.expected.lower C) actual)
      constructor
      · rintro ⟨value, first, next⟩
        exact (LedgerIteration.TargetEvaluation.unique records env functional view first viewReads) ▸ next
      · intro next
        exact ⟨actual, viewReads, next⟩
    constructor
    · rintro ⟨initial, fields⟩ (guard | tag)
      · exact (priorTest guard).mpr ((fromBase earlier).mp initial guard)
      · exact (fibreTest tag).mpr (fields tag)
    · intro tests
      exact ⟨(fromBase earlier).mpr fun guard => (priorTest guard).mp (tests (.inl guard)),
        fun tag => (fibreTest tag).mp (tests (.inr tag))⟩

end Context

structure Domains (sig : Signature J) where
  context : ∀ op : sig.Operation, Context sig (sig.head op).inputs

namespace Domains

variable {sig} (domains : Domains sig)

def templates : ReverseTemplates.{m,m,m,m,m,m,m,m} (sig.profile C) where
  Index op := (domains.context op).Guard
  test op := (domains.context op).test C

def seed (base : Diagram.{m,m,m} J) : LedgerIteration.State (sig.profile C) where
  carrier := base
  live :=
    { records := { Row := fun _ => PEmpty, input := fun row _ => PEmpty.elim row, output := fun row => PEmpty.elim row }
      templates := domains.templates C
      prior := ⟨fun _ _ => False⟩ }

theorem argument_fibres_iff_rows {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y)
    (full : LedgerIteration.FullTarget records (domains.templates C)) (op : sig.Operation)
    (env : (sig.head op).inputs.scope.Env Y) :
    (domains.context op).Valid records env ↔ ∃ row : records.Row op, ∀ slot, records.input row slot = env slot :=
  ((domains.context op).valid_iff_checks records full.functional env).trans (full.admits_inputs_iff op env).symm

/-- Context replacement of a constructor's entire dependent argument
    table preserves and reflects its original fibre tests. -/
theorem argument_fibres_substitute_iff {target : DemandScope.{m,m,m} J} {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y)
    (functional : LedgerIteration.TargetEvaluation.Functional records)
    (op : sig.Operation) {source : (sig.head op).inputs.scope.Env Y} {destination : target.Env Y}
    (entries : Code.Substitution sig (sig.head op).inputs.scope target)
    (actual : ∀ name, DemandTerm.Eval records destination ((entries name).lower C) (source name)) :
    (domains.context op).Valid records source ↔
      ∀ guard, (((domains.context op).test C guard).substitutePositive
        (fun name => (entries name).lower C)).Holds records destination := by
  refine ((domains.context op).valid_iff_checks records functional source).trans ?_
  constructor
  · intro original guard
    exact (DemandTest.holds_substitutePositive_iff _ actual functional
      ((domains.context op).test C guard)).mpr (original guard)
  · intro substituted guard
    exact (DemandTest.holds_substitutePositive_iff _ actual functional
      ((domains.context op).test C guard)).mp (substituted guard)

end Domains

namespace Code

variable {C sig} (domains : Domains sig) {scope : DemandScope.{m,m,m} J}

/-- Well-formed applications demand the exact instantiated guards of
    their saturated small/external argument tables. -/
inductive Licensed (C : DiagramChain.{m,m,m,m} S J) (known : DemandTest (sig.profile C) scope → Prop) :
    ∀ {i d}, Code sig scope i d → Prop where
  | var (name : scope.Variable) : Licensed C known (.var name)
  | restrict {i d e} (sub : CubeSub d e) {child : Code sig scope i d} :
      Licensed C known child → Licensed C known (.restrict sub child)
  | project {i k d} (arrow : J.Hom i k) {child : Code sig scope i d} :
      Licensed C known child → Licensed C known (.project arrow child)
  | apply (op : sig.Operation)
      (children : ∀ slot : (sig.head op).inputs.scope.Variable,
        Code sig scope ((sig.head op).inputs.scope.sort slot) ((sig.head op).inputs.scope.cube slot)) :
      (∀ slot, Licensed C known (children slot)) →
      (∀ guard, known (((domains.context op).test C guard).substitutePositive (fun slot => (children slot).lower C))) →
      Licensed C known (.apply op children)

theorem Licensed.lower {known available : DemandTest (sig.profile C) scope → Prop}
    {i d} {code : Code sig scope i d} (licensed : code.Licensed domains C known)
    (includes : ∀ test, known test → available test) :
    (code.lower C).Licensed (domains.templates C) available := by
  induction licensed with
  | var name => exact .var name
  | restrict sub _ ih => exact .restrict sub ih
  | project arrow _ ih => exact .project arrow ih
  | apply op children _ required ih =>
    exact DemandTerm.Licensed.call (R := sig.profile C) (Γ := scope)
      (templates := domains.templates C) (assumed := available) op (fun slot => (children slot).lower C)
      ih (fun check => includes _ (required check))

end Code

/-- A result-index or face equation written in decoded constructor
    syntax. Its single constructor is the observation subject. -/
structure Equation (sig : Signature J) (i : J.Obj) (d : Nat) where
  op : sig.Operation
  face : CubeSub (sig.head op).cube d
  project : J.Hom (sig.head op).sort i
  result : Code sig (sig.head op).inputs.scope i d

namespace Equation

variable {sig C} {i d}

def resultIndex (op : sig.Operation) (index : IndexAt sig (sig.head op).inputs.scope (sig.head op).sort (sig.head op).cube) :
    Equation sig index.parent index.indexCube :=
  ⟨op, index.restrict, index.project, index.expected⟩

def lower (C : DiagramChain.{m,m,m,m} S J) (equation : Equation sig i d) :
    ObservedEquation (sig.profile C) i d where
  operation := equation.op
  face := equation.face
  project := equation.project
  Premise := PEmpty
  test := PEmpty.elim
  program := .atom (.term (equation.result.lower C))

variable (domains : Domains sig) (equation : Equation sig i d)

def Licensed : Prop :=
  equation.result.Licensed domains C fun test => ∃ guard, (domains.context equation.op).test C guard = test

theorem Licensed.lower (typed : equation.Licensed (C := C) domains) :
    (equation.lower C).Licensed (domains.templates C) := by
  apply ConstructorTree.Licensed.atom
  apply PositiveExpr.Licensed.term
  exact Code.Licensed.lower domains typed (by
    rintro test ⟨check, rfl⟩
    exact ⟨Sum.inl check, rfl⟩)

end Equation

/-- A cell interpreting a decoded identity constructor has two written
    endpoints in its total sort. The constructor itself remains a cube. -/
structure IdentityConstructor (sig : Signature J) (op : sig.Operation) (d : Nat) where
  dimension : (sig.head op).cube = d + 1
  endpoint : Bool → Code sig (sig.head op).inputs.scope (sig.head op).sort d

namespace IdentityConstructor

variable {sig} {op : sig.Operation} {d}

def face (path : IdentityConstructor sig op d) (upper : Bool) : CubeSub (sig.head op).cube d :=
  path.dimension.symm ▸ (CubeSub.close upper : CubeSub (d + 1) d)

def equation (path : IdentityConstructor sig op d) (upper : Bool) : Equation sig (sig.head op).sort d :=
  ⟨op, path.face upper, J.id (sig.head op).sort, path.endpoint upper⟩

theorem observe_endpoint {Y : Diagram.{m,m,m} J} (path : IdentityConstructor sig op d) (upper : Bool)
    (value : (Y.carrier (sig.head op).sort).At (sig.head op).cube) :
    ((path.equation upper).lower C).observe value = (Y.carrier (sig.head op).sort).restrict value (path.face upper) :=
  Y.identity _

/-- The generated cell gives a natural family of cubes via its Yoneda
    name, whose endpoint maps are its actual prescribed restrictions. -/
def name {Y : Diagram.{m,m,m} J} (path : IdentityConstructor sig op d)
    (value : (Y.carrier (sig.head op).sort).At (sig.head op).cube) :
    Map (representable (d+1)) (Y.carrier (sig.head op).sort) :=
  nameMap (path.dimension ▸ value)

private theorem transported_close {family : Presheaf.{m}} {n d : Nat}
    (dimension : n = d + 1) (value : family.At n) (upper : Bool) :
    family.restrict (dimension ▸ value) (CubeSub.close upper : CubeSub (d+1) d) =
      family.restrict value (dimension.symm ▸ (CubeSub.close upper : CubeSub (d+1) d)) := by
  subst n
  rfl

theorem name_endpoint {Y : Diagram.{m,m,m} J} (path : IdentityConstructor sig op d)
    (value : (Y.carrier (sig.head op).sort).At (sig.head op).cube) (upper : Bool) :
    (cubeMap (CubeSub.close upper : CubeSub (d+1) d)).thenMap (path.name value) =
      nameMap ((Y.carrier (sig.head op).sort).restrict value (path.face upper)) :=
  (nameMap_restrict (path.dimension ▸ value) (CubeSub.close upper)).symm.trans
    (congrArg nameMap (transported_close path.dimension value upper))

end IdentityConstructor

/-- The supported typed constructor fragment generates its index equations
    and both faces of each decoded identity in one simultaneous theory. -/
structure Presentation (sig : Signature J) where
  domains : Domains sig
  IndexLaw : J.Obj → Nat → Type m
  indexEquation : ∀ {i d}, IndexLaw i d → Equation sig i d
  Identity : Type m
  cell : Identity → sig.Operation
  dimension : Identity → Nat
  identity : ∀ name, IdentityConstructor sig (cell name) (dimension name)

namespace Presentation

variable {sig} (written : Presentation sig)

inductive Law : J.Obj → Nat → Type m where
  | index {i d} : written.IndexLaw i d → Law i d
  | endpoint (name : written.Identity) (upper : Bool) :
      Law (sig.head (written.cell name)).sort (written.dimension name)

def equation : ∀ {i d}, written.Law i d → Equation sig i d
  | _, _, .index name => written.indexEquation name
  | _, _, .endpoint name upper => (written.identity name).equation upper

def lower : MultiSortedBoundaries (sig.profile C) where
  Law := written.Law
  equation rule := (written.equation rule).lower C

def Typed : Prop :=
  (∀ {i d} (name : written.IndexLaw i d), (written.indexEquation name).Licensed (C := C) written.domains) ∧
    ∀ name upper, ((written.identity name).equation upper).Licensed (C := C) written.domains

theorem licensed (typed : written.Typed C) :
    (written.lower C).Licensed (written.domains.templates C) := by
  intro i d law
  cases law with
  | index name => exact Equation.Licensed.lower written.domains _ (typed.1 name)
  | endpoint name upper => exact Equation.Licensed.lower written.domains _ (typed.2 name upper)

variable (base : Diagram.{m,m,m} J)

noncomputable abbrev model := (written.lower C).model (written.domains.seed C base)

theorem canonical_computation (typed : written.Typed C)
    {i d} (law : written.Law i d)
    (row : (written.model C base).Row (written.equation law).op) :
    let eq := written.equation law
    DemandTerm.Eval (written.model C base) ((eq.lower C).inputs (written.model C base) row)
      (eq.result.lower C) ((eq.lower C).observe ((written.model C base).output row)) := by
  obtain ⟨mark, evaluated⟩ := (written.lower C).canonical_row_computes
    (written.domains.seed C base) (written.licensed C typed) law row (fun impossible => PEmpty.elim impossible)
  exact PositiveExpr.Eval.compile evaluated

theorem canonical_endpoint (typed : written.Typed C)
    (name : written.Identity) (upper : Bool) (row : (written.model C base).Row (written.cell name)) :
    let id := written.identity name
    let result := (written.model C base).output row
    DemandTerm.Eval (written.model C base) (fun slot => (written.model C base).input row slot)
      ((id.endpoint upper).lower C) (Presheaf.restrict _ result (id.face upper)) := by
  have evaluate := written.canonical_computation C base typed (.endpoint name upper) row
  let id := written.identity name
  let observes := id.observe_endpoint C upper ((written.model C base).output row)
  exact Eq.mp (congrArg (fun result => DemandTerm.Eval (written.model C base)
    (fun slot => (written.model C base).input row slot) ((id.endpoint upper).lower C) result) observes) evaluate

/-- A substituted endpoint computes the same value using the actual
    interpreted arguments of an arbitrary contextual replacement. -/
theorem canonical_endpoint_substitution (typed : written.Typed C)
    (name : written.Identity) (upper : Bool) (row : (written.model C base).Row (written.cell name))
    {target : DemandScope.{m,m,m} J} {targetEnv : target.Env
      (((written.lower C).canonicalTheory (written.domains.seed C base)).canonicalChain (written.domains.seed C base)).colimit}
    (entries : Code.Substitution sig (sig.head (written.cell name)).inputs.scope target)
    (actual : ∀ slot, DemandTerm.Eval (written.model C base) targetEnv ((entries slot).lower C) ((written.model C base).input row slot)) :
    let id := written.identity name
    let result := (written.model C base).output row
    DemandTerm.Eval (written.model C base) targetEnv (((id.endpoint upper).substitute entries).lower C)
      (Presheaf.restrict _ result (id.face upper)) := by
  exact (Code.substitution_evaluates_iff (written.model C base)
    (((written.lower C).canonicalTheory (written.domains.seed C base)).canonical_full (written.domains.seed C base)).functional
    entries ((written.identity name).endpoint upper) actual _).mpr (written.canonical_endpoint C base typed name upper row)

/-- The canonical cell interprets the identity constructor as a
    representable cubical path, with Yoneda names of the evaluated endpoints. -/
theorem canonical_named_endpoint (typed : written.Typed C)
    (name : written.Identity) (upper : Bool) (row : (written.model C base).Row (written.cell name))
    {value} (computed : DemandTerm.Eval (written.model C base) (fun slot => (written.model C base).input row slot)
      (((written.identity name).endpoint upper).lower C) value) :
    let id := written.identity name
    (cubeMap (CubeSub.close upper : CubeSub (written.dimension name + 1) (written.dimension name))).thenMap
      (id.name ((written.model C base).output row)) = nameMap value := by
  let id := written.identity name
  let env := fun slot => (written.model C base).input row slot
  have functional : LedgerIteration.TargetEvaluation.Functional (written.model C base) :=
    (((written.lower C).canonicalTheory (written.domains.seed C base)).canonical_full
      (written.domains.seed C base)).functional
  have same := LedgerIteration.TargetEvaluation.unique (written.model C base) env functional
    ((id.endpoint upper).lower C) (written.canonical_endpoint C base typed name upper row) computed
  exact (id.name_endpoint ((written.model C base).output row) upper).trans (congrArg nameMap same)

end Presentation
end Signature
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
