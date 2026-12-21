import CubicalSignatureInfinitaryOperands
import CubicalSignatureDisplayedRules

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RawBoundary

open BoundSides (CubeSub)
open HeadResolution
open InfinitaryOperands (Slot)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} (registry : Registry signature)

abbrev Resolved (head : Nat) (tape : List Nat) :=
  {op : signature.lower.Operation // registry.resolves head tape (signature.decode op)}

/-- Raw expressions for an index or boundary declaration. The context
    determines the type of each named variable. A constructor's external
    argument tape determines the indexing type of its retained operands. -/
inductive Raw (scope : DemandScope.{m,m,m} J) : Type (m+1) where
  | var (token : Nat)
  | restrict (before after : Nat) (sub : CubeSub before after) (body : Raw scope)
  | project (before after : J.Obj) (arrow : J.Hom before after) (body : Raw scope)
  | call (head : Nat) (tape : List Nat)
      (children : (op : Resolved registry head tape) → Slot op.val → Raw scope)

variable {registry} {scope : DemandScope.{m,m,m} J} (names : Names scope.Variable)

/-- Declarative resolution of an actual raw boundary expression. Neither
    its constructor branch nor its argument expressions can be discarded. -/
inductive Reads : Raw registry scope → {i : J.Obj} → {d : Nat} →
    Signature.Code signature.lower scope i d → Prop where
  | var (token : Nat) (name : scope.Variable) :
      names.denotes token name → Reads (.var token) (.var name)
  | restrict {before after : Nat} (sub : CubeSub before after) {i : J.Obj} {body : Raw registry scope}
      {decoded : Signature.Code signature.lower scope i before} :
      Reads body decoded → Reads (.restrict before after sub body) (.restrict sub decoded)
  | project {before after : J.Obj} (arrow : J.Hom before after) {d : Nat} {body : Raw registry scope}
      {decoded : Signature.Code signature.lower scope before d} :
      Reads body decoded → Reads (.project before after arrow body) (.project arrow decoded)
  | call {head : Nat} {tape : List Nat} {children : (op : Resolved registry head tape) → Slot op.val → Raw registry scope}
      (selected : Resolved registry head tape)
      (decoded : ∀ slot : Slot selected.val,
        Signature.Code signature.lower scope ((signature.lower.head selected.val).inputs.scope.sort slot)
          ((signature.lower.head selected.val).inputs.scope.cube slot)) :
      (∀ slot, Reads (children selected slot) (decoded slot)) →
        Reads (.call head tape children) (.apply selected.val decoded)

variable (domains : Signature.Domains signature.lower) (known : DemandTest (signature.lower.profile C) scope → Prop)

/-- The retained source judgment proves raw resolution as well as
    licensing against structural guards available in this context. -/
structure Checked (source : Raw registry scope) (i : J.Obj) (d : Nat) where
  code : Signature.Code signature.lower scope i d
  source : Reads names source code
  typed : code.Licensed domains C known

namespace Checked

variable {names domains known} {raw : Raw registry scope} {i j : J.Obj} {d e : Nat}

def cast (checked : Checked names domains known raw i d) (sort : i = j) (cube : d = e) :
    Checked names domains known raw j e :=
  sort ▸ cube ▸ checked

end Checked

/-- Candidate operations do not have a finite slot requirement. The
    supplied evidence checks all the actual operands and all the exact
    generated guards for the application. -/
structure CallEvidence {op : signature.lower.Operation} (raw : Slot op → Raw registry scope)
    (attempt : ∀ slot : Slot op, Option (Checked names domains known (raw slot)
      ((signature.lower.head op).inputs.scope.sort slot) ((signature.lower.head op).inputs.scope.cube slot))) : Type (m+1) where
  operands : ∀ slot, (attempt slot).isSome
  admitted : ∀ guard, known (((domains.context op).test C guard).substitutePositive
    (fun slot => ((attempt slot).get (operands slot)).code.lower C))

/-- Only checks over an arbitrary branching type need the certificate
    interface. Name resolution and the two result-index checks are direct. -/
structure Supplier where
  decideSort : DecidableEq J.Obj
  call : ∀ (op : signature.lower.Operation) (raw : Slot op → Raw registry scope)
    (attempt : ∀ slot : Slot op, Option (Checked names domains known (raw slot)
      ((signature.lower.head op).inputs.scope.sort slot) ((signature.lower.head op).inputs.scope.cube slot))),
    Option (CallEvidence names domains known raw attempt)

variable (supplier : Supplier (registry := registry) names domains known)

private def checkIndices {raw : Raw registry scope} {i : J.Obj} {d : Nat}
    (p : Checked names domains known raw i d) (need : J.Obj) (cube : Nat) :
    Option (Checked names domains known raw need cube) :=
  letI : DecidableEq J.Obj := supplier.decideSort
  if sorted : i = need then
    if dimension : d = cube then
      some (p.cast sorted dimension)
    else none
  else none

/-- Elaborate the actual raw syntax at an expected result sort and cube.
    The only infinitary step is to consume evidence over the whole
    already elaborated child table. -/
def check : (raw : Raw registry scope) → (i : J.Obj) → (d : Nat) → Option (Checked names domains known raw i d)
  | .var token, i, d =>
    match (names.read token).attach with
    | none => none
    | some ⟨name, found⟩ =>
      checkIndices names domains known supplier
        ⟨.var name, .var token name ((names.exact_read token name).mp found), .var name⟩ i d
  | .restrict before after sub raw, i, d => do
    if dim : after = d then
      let accepted ← check raw i before
      return (show Checked names domains known (.restrict before after sub raw) i after from
        ⟨.restrict sub accepted.code, .restrict sub accepted.source, .restrict sub accepted.typed⟩).cast rfl dim
    else none
  | .project before after arrow raw, i, d =>
    letI : DecidableEq J.Obj := supplier.decideSort
    if sort : after = i then do
      let accepted ← check raw before d
      return (show Checked names domains known (.project before after arrow raw) after d from
        ⟨.project arrow accepted.code, .project arrow accepted.source, .project arrow accepted.typed⟩).cast sort rfl
    else none
  | .call head tape children, i, d =>
    match registry.check head tape with
    | none => none
    | some selected =>
      let op := selected.val
      letI : DecidableEq J.Obj := supplier.decideSort
      if sorted : (signature.lower.head op).sort = i then
        if dimension : (signature.lower.head op).cube = d then do
          let attempts := fun slot : Slot op => check (children selected slot)
            ((signature.lower.head op).inputs.scope.sort slot) ((signature.lower.head op).inputs.scope.cube slot)
          let cert ← supplier.call op (children selected) attempts
          let checked := fun slot => (attempts slot).get (cert.operands slot)
          let actual : Checked names domains known (.call head tape children)
              (signature.lower.head op).sort (signature.lower.head op).cube :=
            ⟨.apply op (fun slot => (checked slot).code), .call selected _ (fun slot => (checked slot).source),
              .apply op _ (fun slot => (checked slot).typed) cert.admitted⟩
          return actual.cast sorted dimension
        else none
      else none
termination_by structural raw => raw

private theorem resolved_head {head : Nat} {tape : List Nat} (found : Resolved registry head tape) :
    registry.check head tape = some found := by
  unfold Registry.check
  refine Option.map_eq_some_iff.mpr ⟨⟨signature.decode found.val, found.property⟩, ?_, ?_⟩
  · exact (Option.attachWith_eq_some_iff _).mpr ((registry.lookup_iff _ _ _).mpr found.property)
  · exact Subtype.ext (signature.encode_decode found.val)

private theorem checkIndices_exact {raw : Raw registry scope} {i : J.Obj} {d : Nat}
    (p : Checked names domains known raw i d) : checkIndices names domains known supplier p i d = some p := by
  simp [checkIndices, Checked.cast]

/-- A supplier can refute a candidate or supply its whole table. This
    specification of coverage has no assumption of global decidability. -/
def Supplier.Complete : Prop :=
  ∀ op raw attempt, Nonempty (CallEvidence names domains known (op := op) raw attempt) →
    ∃ evidence, supplier.call op raw attempt = some evidence

private def ApplicationPremises : {i : J.Obj} → {d : Nat} → Signature.Code signature.lower scope i d → Prop
  | _, _, .apply op children =>
    (∀ slot, (children slot).Licensed domains C known) ∧
      ∀ guard, known (((domains.context op).test C guard).substitutePositive (fun slot => (children slot).lower C))
  | _, _, _ => True

private theorem application_premises {i : J.Obj} {d : Nat} {code : Signature.Code signature.lower scope i d}
    (licensed : code.Licensed domains C known) : ApplicationPremises domains known code := by
  cases licensed with
  | var _ => exact True.intro
  | restrict _ _ => exact True.intro
  | project _ _ => exact True.intro
  | apply _ _ children guards => exact ⟨children, guards⟩

theorem check_of_reads (complete : supplier.Complete) {raw : Raw registry scope} {i : J.Obj} {d : Nat}
    {code : Signature.Code signature.lower scope i d} (reads : Reads names raw code)
    (licensed : code.Licensed domains C known) :
    ∃ accepted, check names domains known supplier raw i d = some accepted ∧ accepted.code = code := by
  induction reads with
  | var token name denotes =>
    have namesRead := (names.exact_read token name).mpr denotes
    rw [check, Option.attach_eq_some (names.read token) ⟨name, namesRead⟩]
    simp only [checkIndices_exact]
    exact ⟨_, rfl, rfl⟩
  | restrict sub subordinate previous =>
    cases licensed with
    | restrict _ legal =>
      obtain ⟨accepted, found, equal⟩ := previous legal
      rw [check, dite_eq_left rfl, found]
      exact ⟨_, rfl, congrArg (Signature.Code.restrict sub) equal⟩
  | project arrow subordinate previous =>
    cases licensed with
    | project _ legal =>
      obtain ⟨accepted, found, equal⟩ := previous legal
      rw [check, dite_eq_left rfl, found]
      exact ⟨_, rfl, congrArg (Signature.Code.project arrow) equal⟩
  | @call head tape children picked decoded childReads previous =>
    obtain ⟨legal, guardFits⟩ := application_premises domains known licensed
    show ∃ accepted, check names domains known supplier (.call head tape children) _ _ = some accepted ∧
      accepted.code = .apply picked.val decoded
    ·
      let attempts := fun slot : Slot picked.val => check names domains known supplier (children picked slot)
        ((signature.lower.head picked.val).inputs.scope.sort slot) ((signature.lower.head picked.val).inputs.scope.cube slot)
      have defined (slot : Slot picked.val) : (attempts slot).isSome := by
        obtain ⟨_, found, _⟩ := previous slot (legal slot)
        exact Option.isSome_of_eq_some found
      have values (slot : Slot picked.val) : ((attempts slot).get (defined slot)).code = decoded slot := by
        obtain ⟨chosen, found, same⟩ := previous slot (legal slot)
        exact (congrArg Checked.code (Option.get_of_eq_some (defined slot) found)).trans same
      have fits : CallEvidence names domains known (children picked) attempts := by
        refine ⟨defined, ?_⟩
        intro guard
        have table : (fun slot => ((attempts slot).get (defined slot)).code.lower C) =
            (fun slot => (decoded slot).lower C) := funext fun slot => congrArg (Signature.Code.lower C) (values slot)
        rw [table]
        exact guardFits guard
      obtain ⟨evidence, supplied⟩ := complete picked.val (children picked) attempts ⟨fits⟩
      rw [check, resolved_head picked]
      dsimp only
      rw [dite_eq_left (rfl : (signature.lower.head picked.val).sort = _),
        dite_eq_left (rfl : (signature.lower.head picked.val).cube = _)]
      change ∃ accepted : Checked names domains known (.call head tape children)
          (signature.lower.head picked.val).sort (signature.lower.head picked.val).cube,
        (supplier.call picked.val (children picked) attempts).bind _ = some accepted ∧
          accepted.code = .apply picked.val decoded
      rw [supplied]
      simp only [Option.bind]
      exact ⟨_, rfl, congrArg (Signature.Code.apply picked.val) (funext values)⟩

theorem check_iff (complete : supplier.Complete) (raw : Raw registry scope) (i : J.Obj) (d : Nat) :
    (∃ accepted, check names domains known supplier raw i d = some accepted) ↔
      ∃ code : Signature.Code signature.lower scope i d, Reads names raw code ∧ code.Licensed domains C known := by
  constructor
  · rintro ⟨accepted, _⟩
    exact ⟨accepted.code, accepted.source, accepted.typed⟩
  · rintro ⟨code, reads, legal⟩
    obtain ⟨accepted, checked, _⟩ := check_of_reads names domains known supplier complete reads legal
    exact ⟨accepted, checked⟩

/-- A missing head is rejected before consulting the infinitary
    certificate supplier or elaborating any of the nested operands. -/
theorem rejects_unknown_constructor (head : Nat) (tape : List Nat)
    (children : (op : Resolved registry head tape) → Slot op.val → Raw registry scope) (i : J.Obj) (d : Nat)
    (missing : registry.check head tape = none) : check names domains known supplier (.call head tape children) i d = none := by
  rw [check, missing]

/-- The same early rejection applies to the wrong output cube, with
    no condition on success of the nested operand checks. -/
theorem rejects_wrong_cube {head : Nat} {tape : List Nat}
    (children : (op : Resolved registry head tape) → Slot op.val → Raw registry scope) (i : J.Obj) (d : Nat)
    (selected : Resolved registry head tape) (wrong : (signature.lower.head selected.val).cube ≠ d) :
    check names domains known supplier (.call head tape children) i d = none := by
  letI : DecidableEq J.Obj := supplier.decideSort
  rw [check, resolved_head selected]
  by_cases sort : (signature.lower.head selected.val).sort = i
  · simp only [dite_eq_left sort, dite_eq_right wrong]
  · simp only [dite_eq_right sort]

/-- A failure at any retained slot rules out the application,
    including a slot outside every proposed finite test prefix. -/
theorem rejects_missing_child {head : Nat} {tape : List Nat}
    (children : (op : Resolved registry head tape) → Slot op.val → Raw registry scope)
    (selected : Resolved registry head tape) (slot : Slot selected.val)
    (missing : check names domains known supplier (children selected slot)
      ((signature.lower.head selected.val).inputs.scope.sort slot)
      ((signature.lower.head selected.val).inputs.scope.cube slot) = none) :
    check names domains known supplier (.call head tape children)
      (signature.lower.head selected.val).sort (signature.lower.head selected.val).cube = none := by
  let attempts := fun slot : Slot selected.val => check names domains known supplier (children selected slot)
    ((signature.lower.head selected.val).inputs.scope.sort slot) ((signature.lower.head selected.val).inputs.scope.cube slot)
  have refused : supplier.call selected.val (children selected) attempts = none := by
    cases offered : supplier.call selected.val (children selected) attempts with
    | none => rfl
    | some evidence =>
      have accepted := evidence.operands slot
      change (check names domains known supplier (children selected slot)
        ((signature.lower.head selected.val).inputs.scope.sort slot)
        ((signature.lower.head selected.val).inputs.scope.cube slot)).isSome = true at accepted
      rw [missing] at accepted
      cases accepted
  rw [check, resolved_head selected]
  dsimp only
  rw [dite_eq_left (rfl : (signature.lower.head selected.val).sort = _),
    dite_eq_left (rfl : (signature.lower.head selected.val).cube = _)]
  change (supplier.call selected.val (children selected) attempts).bind _ = none
  rw [refused]
  rfl

section Declarations

/-- In a law about one constructor, the only available assumptions are
    the guards of its actual argument telescope. -/
def Available (op : signature.lower.Operation) (test : DemandTest (signature.lower.profile C)
    (signature.lower.head op).inputs.scope) : Prop :=
  ∃ guard, (domains.context op).test C guard = test

structure LawReader (registry : Registry signature) where
  variables : ∀ op : signature.lower.Operation, Names (Slot op)
  supplier : ∀ op, Supplier (registry := registry) (variables op) domains (Available (C := C) domains op)

variable (reader : LawReader (C := C) domains registry)

/-- A written result or face rule names its subject via the same source
    head tape as an expression. Its boundary is raw in that scope. -/
structure IndexEquation (registry : Registry signature) (i : J.Obj) (d : Nat) where
  head : Nat
  tape : List Nat
  face : (selected : Resolved registry head tape) → CubeSub (signature.lower.head selected.val).cube d
  projection : (selected : Resolved registry head tape) → J.Hom (signature.lower.head selected.val).sort i
  result : (selected : Resolved registry head tape) → Raw registry (signature.lower.head selected.val).inputs.scope

namespace IndexEquation

variable {i : J.Obj} {d : Nat} (written : IndexEquation registry i d)

structure Certified where
  operation : Resolved registry written.head written.tape
  checked : Checked (reader.variables operation.val) domains (Available (C := C) domains operation.val)
    (written.result operation) i d

def check : Option (Certified domains reader written) :=
  match registry.check written.head written.tape with
  | none => none
  | some operation =>
    (RawBoundary.check (reader.variables operation.val) domains (Available (C := C) domains operation.val)
      (reader.supplier operation.val) (written.result operation) i d).map (fun accepted => ⟨operation, accepted⟩)

namespace Certified

variable {domains reader written} (certified : Certified domains reader written)

def lower : Signature.Equation signature.lower i d where
  op := certified.operation.val
  face := written.face certified.operation
  project := written.projection certified.operation
  result := certified.checked.code

theorem licensed : certified.lower.Licensed (C := C) domains :=
  certified.checked.typed

end Certified

theorem check_iff (complete : ∀ op, Supplier.Complete (reader.variables op) domains (Available (C := C) domains op) (reader.supplier op)) :
    (∃ certificate, written.check domains reader = some certificate) ↔
      ∃ operation : Resolved registry written.head written.tape,
        ∃ code : Signature.Code signature.lower (signature.lower.head operation.val).inputs.scope i d,
          Reads (reader.variables operation.val) (written.result operation) code ∧
            code.Licensed domains C (Available (C := C) domains operation.val) := by
  constructor
  · rintro ⟨cert, _⟩
    exact ⟨cert.operation, cert.checked.code, cert.checked.source, cert.checked.typed⟩
  · rintro ⟨operation, code, source, typed⟩
    obtain ⟨accepted, found, _⟩ := check_of_reads (reader.variables operation.val) domains _ (reader.supplier operation.val)
      (complete operation.val) source typed
    unfold check
    rw [resolved_head operation]
    change ∃ certificate, (RawBoundary.check (reader.variables operation.val) domains (Available (C := C) domains operation.val)
      (reader.supplier operation.val) (written.result operation) i d).map _ = some certificate
    rw [found]
    exact ⟨⟨operation, accepted⟩, rfl⟩

end IndexEquation

structure Identity (registry : Registry signature) (d : Nat) where
  head : Nat
  tape : List Nat
  endpoint : (side : Bool) → (operation : Resolved registry head tape) →
    Raw registry (signature.lower.head operation.val).inputs.scope

namespace Identity

variable {d : Nat} (written : Identity registry d)

structure Certified where
  operation : Resolved registry written.head written.tape
  dimension : (signature.lower.head operation.val).cube = d + 1
  endpoints : ∀ side, Checked (reader.variables operation.val) domains (Available (C := C) domains operation.val)
    (written.endpoint side operation) (signature.lower.head operation.val).sort d

/-- Both declared endpoints are elaborated at the constructor's
    resolved sort and in its full dependent argument scope. -/
def check : Option (Certified domains reader written) :=
  match registry.check written.head written.tape with
  | none => none
  | some operation => do
    if dimension : (signature.lower.head operation.val).cube = d + 1 then
      let first ← RawBoundary.check (reader.variables operation.val) domains (Available (C := C) domains operation.val)
        (reader.supplier operation.val) (written.endpoint false operation) (signature.lower.head operation.val).sort d
      let next ← RawBoundary.check (reader.variables operation.val) domains (Available (C := C) domains operation.val)
        (reader.supplier operation.val) (written.endpoint true operation) (signature.lower.head operation.val).sort d
      return ⟨operation, dimension, fun | false => first | true => next⟩
    else none

namespace Certified

variable {domains reader written} (certified : Certified domains reader written)

def lower : Signature.IdentityConstructor signature.lower certified.operation.val d where
  dimension := certified.dimension
  endpoint side := (certified.endpoints side).code

theorem licensed (side : Bool) : (certified.lower.equation side).Licensed (C := C) domains :=
  (certified.endpoints side).typed

end Certified

theorem check_iff (complete : ∀ op, Supplier.Complete (reader.variables op) domains (Available (C := C) domains op) (reader.supplier op)) :
    (∃ certificate, written.check domains reader = some certificate) ↔
      ∃ operation : Resolved registry written.head written.tape,
        (signature.lower.head operation.val).cube = d + 1 ∧
        ∀ side, ∃ code : Signature.Code signature.lower (signature.lower.head operation.val).inputs.scope
            (signature.lower.head operation.val).sort d,
          Reads (reader.variables operation.val) (written.endpoint side operation) code ∧
            code.Licensed domains C (Available (C := C) domains operation.val) := by
  constructor
  · rintro ⟨cert, _⟩
    exact ⟨cert.operation, cert.dimension, fun side => ⟨(cert.endpoints side).code, (cert.endpoints side).source,
      (cert.endpoints side).typed⟩⟩
  · rintro ⟨operation, dimension, endpoints⟩
    have accepted (side : Bool) := (RawBoundary.check_iff (reader.variables operation.val) domains _
      (reader.supplier operation.val) (complete operation.val) (written.endpoint side operation)
      (signature.lower.head operation.val).sort d).mpr (endpoints side)
    obtain ⟨first, firstRead⟩ := accepted false
    obtain ⟨next, nextRead⟩ := accepted true
    unfold check
    rw [resolved_head operation]
    simp only [dite_eq_left dimension, firstRead, nextRead]
    exact ⟨_, rfl⟩

end Identity

structure Presentation (registry : Registry signature) where
  IndexLaw : J.Obj → Nat → Type m
  index : ∀ {i d}, IndexLaw i d → IndexEquation registry i d
  Cell : Type m
  dimension : Cell → Nat
  boundary : ∀ name, Identity registry (dimension name)

namespace Presentation

variable (written : Presentation registry)

/-- Arbitrary law families may supply their checked declarations
    pointwise. Each member retains its original written expression. -/
structure Certified where
  indices : ∀ {i d} (law : written.IndexLaw i d), (written.index law).Certified domains reader
  cells : ∀ name, (written.boundary name).Certified domains reader

namespace Certified

variable {domains reader written} (source : Certified domains reader written)

def lower : signature.lower.Presentation where
  domains := domains
  IndexLaw := written.IndexLaw
  indexEquation rule := (source.indices rule).lower
  Identity := written.Cell
  cell name := (source.cells name).operation.val
  dimension := written.dimension
  identity name := (source.cells name).lower

/-- The whole compiled presentation is typed in the existing canonical
    constructor model and displayed-induction interfaces. -/
theorem typed : source.lower.Typed C :=
  ⟨fun rule => (source.indices rule).licensed, fun name side => (source.cells name).licensed side⟩

/-- The canonical model computes the actual decoded raw endpoint of
    an arbitrary identity row, with its original source reading retained. -/
theorem canonical_written_endpoint (base : Diagram.{m,m,m} J) (cell : written.Cell) (side : Bool)
    (row : (source.lower.model C base).Row (source.lower.cell cell)) :
    let accepted := source.cells cell
    let endpoint := (accepted.endpoints side).code
    Reads (reader.variables accepted.operation.val) ((written.boundary cell).endpoint side accepted.operation) endpoint ∧
    DemandTerm.Eval (source.lower.model C base) (fun slot => (source.lower.model C base).input row slot)
      (endpoint.lower C) (Presheaf.restrict _ ((source.lower.model C base).output row) (accepted.lower.face side)) :=
  ⟨((source.cells cell).endpoints side).source,
    source.lower.canonical_endpoint C base source.typed cell side row⟩

theorem relative_of_rows_compute (base : Diagram.{m,m,m} J) {Y : Diagram.{m,m,m} J}
    (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y)
    (full : LedgerIteration.FullTarget records (domains.templates C)) (map : DiagramMap base Y)
    (equations : source.lower.RowsCompute records) :
    ((source.lower.lower C).canonicalTheory (domains.seed C base)).RelativeProperty (domains.seed C base) records full
      (domains.liftSeed records map) :=
  source.lower.relative_of_rows_compute C base source.typed records full map equations

end Certified
end Presentation

end Declarations

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RawBoundary
