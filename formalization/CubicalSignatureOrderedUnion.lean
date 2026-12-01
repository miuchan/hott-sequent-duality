import CubicalSignatureOperationReindex
import CubicalSignatureIndexedModelLimits

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open Signature LedgerIteration ScheduledTarget
open BoundSides (CubeSub)

universe m u v

namespace OrderedUnion

/-- Only reflexivity and transitivity are used by the signature union.
    The designated initial index may in particular be a least index. -/
class StageOrder (Index : Type u) extends LE Index where
  refl : ∀ i, le i i
  trans : ∀ {i j k}, le i j → le j k → le i k
  initial : Index

instance : StageOrder Nat where
  le := Nat.le
  refl := Nat.le_refl
  trans := Nat.le_trans
  initial := 0

variable {Index : Type u} [StageOrder Index] {J : SortCategory.{max u m,max u m}} {S : DirectedStages.{max u m}} {C : DiagramChain.{max u m,max u m,max u m,max u m} S J}

/-- Constructors have an actual ordered birth. Each block
    retains its arbitrary small root, external and input index types. -/
structure Catalogue (Index : Type u) (J : SortCategory.{max u m,max u m}) where
  Root : Index → Type (max u m)
  declare : ∀ n, Root n → Declaration J

namespace Catalogue

variable (catalogue : Catalogue Index J)

def signature : Signature J where
  Constructor := Sigma catalogue.Root
  declare root := catalogue.declare root.1 root.2

abbrev Visible (n : Index) := {root : catalogue.signature.Constructor // root.1 ≤ n}

abbrev signatureAt (n : Index) : Signature J :=
  OperationReindex.indexed catalogue.signature (fun root : catalogue.Visible n => root.val)

def includeRoot {n k : Index} (le : n ≤ k) (root : catalogue.Visible n) : catalogue.Visible k :=
  ⟨root.val, StageOrder.trans root.property le⟩

def includeOperation {n k : Index} (le : n ≤ k) (op : (catalogue.signatureAt n).Operation) :
    (catalogue.signatureAt k).Operation :=
  OperationReindex.operation (catalogue.signatureAt k) (catalogue.includeRoot le) op

def intoUnion {n : Index} (op : (catalogue.signatureAt n).Operation) : catalogue.signature.Operation :=
  OperationReindex.operation catalogue.signature (fun name : catalogue.Visible n => name.val) op

def birth (op : catalogue.signature.Operation) : Index := op.1.1

def atBirth (op : catalogue.signature.Operation) : (catalogue.signatureAt (catalogue.birth op)).Operation :=
  ⟨⟨op.1,StageOrder.refl _⟩,op.2⟩

theorem forget_birth (op : catalogue.signature.Operation) : catalogue.intoUnion (catalogue.atBirth op) = op := rfl

theorem include_birth {n : Index} (op : (catalogue.signatureAt n).Operation) :
    catalogue.includeOperation op.1.property (catalogue.atBirth (catalogue.intoUnion op)) = op := by
  rcases op with ⟨⟨root, visible⟩, tag⟩
  rfl

end Catalogue

section Composition

variable {K : SortCategory.{v,v}} (base : Signature K) {A B : Type (v)} (first : A → base.Constructor) (next : B → A)
  {scope : DemandScope.{v,v,v} K}

private theorem code_compose {i d} (code : Code (OperationReindex.indexed base (first ∘ next)) scope i d) :
    OperationReindex.code base first (OperationReindex.code (OperationReindex.indexed base first) next code) =
      OperationReindex.code base (first ∘ next) code := by
  induction code with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (Code.restrict face) ih
  | project arrow _ ih => exact congrArg (Code.project arrow) ih
  | apply op _ ih =>
    exact congrArg (Code.apply (sig := base) (OperationReindex.operation base (first ∘ next) op)) (funext ih)

private theorem context_compose {arity} (context : Context (OperationReindex.indexed base (first ∘ next)) arity) :
    OperationReindex.context base first (OperationReindex.context (OperationReindex.indexed base first) next context) =
      OperationReindex.context base (first ∘ next) context := by
  induction context with
  | empty => rfl
  | extend before fields ih =>
    change Context.extend (OperationReindex.context base first
      (OperationReindex.context (OperationReindex.indexed base first) next before)) _ =
      Context.extend (OperationReindex.context base (first ∘ next) before) _
    rw [ih]
    apply congrArg (Context.extend _)
    funext slot
    change ((fields slot).map (OperationReindex.index (OperationReindex.indexed base first) next)).map
      (OperationReindex.index base first) = (fields slot).map (OperationReindex.index base (first ∘ next))
    cases fields slot with
    | none => rfl
    | some fitted =>
      exact congrArg some (congrArg (IndexAt.mk fitted.parent fitted.indexCube fitted.project fitted.restrict)
        (code_compose base first next fitted.expected))

private theorem equation_compose {i d} (written : Equation (OperationReindex.indexed base (first ∘ next)) i d) :
    OperationReindex.equation base first (OperationReindex.equation (OperationReindex.indexed base first) next written) =
      OperationReindex.equation base (first ∘ next) written :=
  congrArg (Equation.mk (OperationReindex.operation base (first ∘ next) written.op) written.face written.project)
    (code_compose base first next written.result)

end Composition

variable (catalogue : Catalogue Index J)

/-- Laws are introduced once at a prefix in which all their references
    are available, with their actual signed observations. -/
structure Rules {K : SortCategory.{v,v}} (signature : Signature K) where
  IndexLaw : K.Obj → Nat → Type (v)
  index : ∀ {i d}, IndexLaw i d → Equation signature i d
  Cell : Type (v)
  cell : Cell → signature.Operation
  dimension : Cell → Nat
  path : ∀ name, IdentityConstructor signature (cell name) (dimension name)

/-- Domains are supplied at birth, so each actual computed field may
    call only operations already available at that prefix. -/
structure Written where
  domains : ∀ op : catalogue.signature.Operation,
    Context (catalogue.signatureAt (catalogue.birth op)) (catalogue.signature.head op).inputs
  introduced : ∀ n, Rules (catalogue.signatureAt n)

namespace Written

variable {catalogue} (written : Written catalogue)

def unionDomains : Domains catalogue.signature where
  context op := OperationReindex.context catalogue.signature (fun root : catalogue.Visible (catalogue.birth op) => root.val)
    (written.domains op)

def prefixDomains (n : Index) : Domains (catalogue.signatureAt n) where
  context op := OperationReindex.context (catalogue.signatureAt n) (catalogue.includeRoot op.1.property)
    (written.domains (catalogue.intoUnion op))

theorem domains_exact (n : Index) (op : (catalogue.signatureAt n).Operation) :
    written.unionDomains.context (catalogue.intoUnion op) =
      OperationReindex.context catalogue.signature (fun root : catalogue.Visible n => root.val)
        ((written.prefixDomains n).context op) :=
  (context_compose catalogue.signature (fun root : catalogue.Visible n => root.val)
    (catalogue.includeRoot op.1.property) (written.domains (catalogue.intoUnion op))).symm

theorem domains_along {n k : Index} (le : n ≤ k) (op : (catalogue.signatureAt n).Operation) :
    (written.prefixDomains k).context (catalogue.includeOperation le op) =
      OperationReindex.context (catalogue.signatureAt k) (catalogue.includeRoot le) ((written.prefixDomains n).context op) :=
  (context_compose (catalogue.signatureAt k) (catalogue.includeRoot le)
    (catalogue.includeRoot op.1.property) (written.domains (catalogue.intoUnion op))).symm

def liftPath {n : Index} {op : (catalogue.signatureAt n).Operation} {d : Nat}
    (path : IdentityConstructor (catalogue.signatureAt n) op d) :
    IdentityConstructor catalogue.signature (catalogue.intoUnion op) d :=
  ⟨path.dimension, fun side =>
    OperationReindex.code catalogue.signature (fun root : catalogue.Visible n => root.val) (path.endpoint side)⟩

def liftPathTo {n k : Index} (le : n ≤ k) {op : (catalogue.signatureAt n).Operation} {d : Nat}
    (path : IdentityConstructor (catalogue.signatureAt n) op d) :
    IdentityConstructor (catalogue.signatureAt k) (catalogue.includeOperation le op) d :=
  ⟨path.dimension, fun side => OperationReindex.code (catalogue.signatureAt k) (catalogue.includeRoot le) (path.endpoint side)⟩

def union : Presentation catalogue.signature where
  domains := written.unionDomains
  IndexLaw i d := Sigma.{u,max u m} (fun stage : Index => (written.introduced stage).IndexLaw i d)
  indexEquation address := OperationReindex.equation catalogue.signature (fun root : catalogue.Visible address.1 => root.val)
    ((written.introduced address.1).index address.2)
  Identity := Sigma.{u,max u m} (fun stage : Index => (written.introduced stage).Cell)
  cell address := catalogue.intoUnion ((written.introduced address.1).cell address.2)
  dimension address := (written.introduced address.1).dimension address.2
  identity address := liftPath ((written.introduced address.1).path address.2)

def presentationAt (n : Index) : Presentation (catalogue.signatureAt n) where
  domains := written.prefixDomains n
  IndexLaw i d := Sigma.{u,max u m} (fun stage : {k : Index // k ≤ n} => (written.introduced stage.val).IndexLaw i d)
  indexEquation address := OperationReindex.equation (catalogue.signatureAt n) (catalogue.includeRoot address.1.property)
    ((written.introduced address.1.val).index address.2)
  Identity := Sigma.{u,max u m} (fun stage : {k : Index // k ≤ n} => (written.introduced stage.val).Cell)
  cell address := catalogue.includeOperation address.1.property ((written.introduced address.1.val).cell address.2)
  dimension address := (written.introduced address.1.val).dimension address.2
  identity address := liftPathTo address.1.property ((written.introduced address.1.val).path address.2)

/-- The exact result observation of a cumulative prefix law is
    present in the union, including both endpoint face maps. -/
theorem law_in_union (n : Index) {i d} (law : (written.presentationAt n).Law i d) :
    ∃ visible : written.union.Law i d, written.union.equation visible =
      OperationReindex.equation catalogue.signature (fun root : catalogue.Visible n => root.val) ((written.presentationAt n).equation law) := by
  cases law with
  | index address =>
    exact ⟨.index ⟨address.1.val,address.2⟩,
      (equation_compose catalogue.signature (fun root : catalogue.Visible n => root.val)
        (catalogue.includeRoot address.1.property) ((written.introduced address.1.val).index address.2)).symm⟩
  | endpoint address side =>
    exact ⟨Presentation.Law.endpoint (written := written.union) ⟨address.1.val,address.2⟩ side,
      (equation_compose catalogue.signature (fun root : catalogue.Visible n => root.val)
        (catalogue.includeRoot address.1.property) (((written.introduced address.1.val).path address.2).equation side)).symm⟩

/-- Every union law is already the exact widening of a law at an
    actual prefix, even for infinitary argument tables. -/
theorem law_from_prefix {i d} (law : written.union.Law i d) :
    ∃ n, ∃ before : (written.presentationAt n).Law i d, written.union.equation law =
      OperationReindex.equation catalogue.signature (fun root : catalogue.Visible n => root.val) ((written.presentationAt n).equation before) := by
  cases law with
  | index address =>
    exact ⟨address.1, .index ⟨⟨address.1,StageOrder.refl _⟩,address.2⟩,
      (equation_compose catalogue.signature (fun root : catalogue.Visible address.1 => root.val)
        (catalogue.includeRoot (StageOrder.refl address.1)) ((written.introduced address.1).index address.2)).symm⟩
  | endpoint address side =>
    exact ⟨address.1, Presentation.Law.endpoint (written := written.presentationAt address.1) ⟨⟨address.1,StageOrder.refl _⟩,address.2⟩ side,
      (equation_compose catalogue.signature (fun root : catalogue.Visible address.1 => root.val)
        (catalogue.includeRoot (StageOrder.refl address.1)) (((written.introduced address.1).path address.2).equation side)).symm⟩

theorem law_in_later_prefix {n k : Index} (le : n ≤ k) {i d} (law : (written.presentationAt n).Law i d) :
    ∃ retained : (written.presentationAt k).Law i d, (written.presentationAt k).equation retained =
      OperationReindex.equation (catalogue.signatureAt k) (catalogue.includeRoot le) ((written.presentationAt n).equation law) := by
  cases law with
  | index address =>
    exact ⟨.index ⟨⟨address.1.val, StageOrder.trans address.1.property le⟩,address.2⟩,
      (equation_compose (catalogue.signatureAt k) (catalogue.includeRoot le)
        (catalogue.includeRoot address.1.property) ((written.introduced address.1.val).index address.2)).symm⟩
  | endpoint address side =>
    exact ⟨Presentation.Law.endpoint (written := written.presentationAt k)
      ⟨⟨address.1.val, StageOrder.trans address.1.property le⟩,address.2⟩ side,
      (equation_compose (catalogue.signatureAt k) (catalogue.includeRoot le)
        (catalogue.includeRoot address.1.property) (((written.introduced address.1.val).path address.2).equation side)).symm⟩

end Written

namespace Catalogue

variable {catalogue : Catalogue Index J} {X Y : Diagram.{max u m,max u m,max u m} J}

abbrev UnionRows (catalogue : Catalogue Index J) (C : DiagramChain.{max u m,max u m,max u m,max u m} S J) (X : Diagram.{max u m,max u m,max u m} J) :=
  DemandInterpretation.{max u m,max u m,max u m,max u m,max u m,max u m,max u m,max u m,max u m} (catalogue.signature.profile C) X

abbrev AtRows (catalogue : Catalogue Index J) (C : DiagramChain.{max u m,max u m,max u m,max u m} S J) (n : Index) (X : Diagram.{max u m,max u m,max u m} J) :=
  DemandInterpretation.{max u m,max u m,max u m,max u m,max u m,max u m,max u m,max u m,max u m} ((catalogue.signatureAt n).profile C) X

def restrict (n : Index) (model : catalogue.UnionRows C X) : catalogue.AtRows C n X :=
  OperationReindex.records catalogue.signature (fun root : catalogue.Visible n => root.val) model

def restrictAlong {n k : Index} (le : n ≤ k) (model : catalogue.AtRows C k X) : catalogue.AtRows C n X :=
  OperationReindex.records (catalogue.signatureAt k) (catalogue.includeRoot le) model

theorem restrict_coherent {n k : Index} (le : n ≤ k) (model : catalogue.UnionRows C X) :
    restrictAlong le (restrict k model) = restrict n model := rfl

theorem restrict_trans {n k l : Index} (first : n ≤ k) (next : k ≤ l) (model : catalogue.AtRows C l X) :
    restrictAlong first (restrictAlong next model) = restrictAlong (StageOrder.trans first next) model := rfl

def restrictMap (n : Index) {first : catalogue.UnionRows C X} {next : catalogue.UnionRows C Y} {map : DiagramMap X Y}
    (carry : DemandInterpretation.Map first next map) : DemandInterpretation.Map (restrict n first) (restrict n next) map :=
  OperationReindex.rowMap catalogue.signature (fun root : catalogue.Visible n => root.val) first carry

def restrictMapAlong {n k : Index} (le : n ≤ k) {first : catalogue.AtRows C k X} {next : catalogue.AtRows C k Y}
    {map : DiagramMap X Y} (carry : DemandInterpretation.Map first next map) :
    DemandInterpretation.Map (restrictAlong le first) (restrictAlong le next) map :=
  OperationReindex.rowMap (catalogue.signatureAt k) (catalogue.includeRoot le) first carry

end Catalogue

private theorem restrict_full_from_domains {K : SortCategory.{v,v}} {T : DirectedStages.{v}}
    {D : DiagramChain.{v,v,v,v} T K} {base : Signature K} {Root : Type (v)} (lookup : Root → base.Constructor)
    {X : Diagram.{v,v,v} K} (records : DemandInterpretation.{v,v,v,v,v,v,v,v,v} (base.profile D) X)
    (all : Domains base) (part : Domains (OperationReindex.indexed base lookup))
    (align : ∀ op, all.context (OperationReindex.operation base lookup op) = OperationReindex.context base lookup (part.context op))
    (complete : FullTarget records (all.templates D)) :
    FullTarget (OperationReindex.records base lookup records) (part.templates D) := by
  let earlier := OperationReindex.records base lookup records
  let functional : TargetEvaluation.Functional earlier := fun left right => complete.functional left right
  have valid (op) (env) : (part.context op).Valid earlier env ↔ (all.context (OperationReindex.operation base lookup op)).Valid records env :=
    (OperationReindex.context_iff base lookup records (part.context op) env).trans
      (Iff.of_eq (congrArg (fun ctx => ctx.Valid records env) (align op).symm))
  refine ⟨functional, ?_, ?_⟩
  · intro op env reads
    have exactEarlier := ((part.context op).valid_iff_checks earlier functional env).mpr reads
    have exactUnion := (valid op env).mp exactEarlier
    exact complete.eligible (op := OperationReindex.operation base lookup op) env
      (((all.context (OperationReindex.operation base lookup op)).valid_iff_checks records complete.functional env).mp exactUnion)
  · intro op row guard
    let env := fun slot => earlier.input row slot
    have exactUnion := ((all.context (OperationReindex.operation base lookup op)).valid_iff_checks records complete.functional env).mpr
      (complete.reverse (op := OperationReindex.operation base lookup op) row)
    have exactEarlier := (valid op env).mpr exactUnion
    exact ((part.context op).valid_iff_checks earlier functional env).mp exactEarlier guard

namespace Written

open PresentationEquivalence

variable {catalogue : Catalogue Index J} (written : Written catalogue)
  {X : Diagram.{max u m,max u m,max u m} J} (model : catalogue.UnionRows C X)

private theorem valid_at {n : Index} (op : (catalogue.signatureAt n).Operation)
    (inputs : (catalogue.signature.head (catalogue.intoUnion op)).inputs.scope.Env X) :
    ((written.prefixDomains n).context op).Valid (Catalogue.restrict n model) inputs ↔
      (written.unionDomains.context (catalogue.intoUnion op)).Valid model inputs :=
  (OperationReindex.context_iff catalogue.signature (fun root : catalogue.Visible n => root.val) model
    ((written.prefixDomains n).context op) inputs).trans (Iff.of_eq (congrArg (fun ctx => ctx.Valid model inputs)
      (written.domains_exact n op).symm))

theorem full_at (full : FullTarget model (written.unionDomains.templates C)) (n : Index) :
    FullTarget (Catalogue.restrict n model) ((written.prefixDomains n).templates C) :=
  restrict_full_from_domains (fun root : catalogue.Visible n => root.val) model written.unionDomains
    (written.prefixDomains n) (written.domains_exact n) full

theorem full_along {n k : Index} (le : n ≤ k) (target : catalogue.AtRows C k X)
    (full : FullTarget target ((written.prefixDomains k).templates C)) :
    FullTarget (Catalogue.restrictAlong le target) ((written.prefixDomains n).templates C) :=
  restrict_full_from_domains (base := catalogue.signatureAt k)
    (fun root : catalogue.Visible n => catalogue.includeRoot le root) target (written.prefixDomains k) (written.prefixDomains n)
    (written.domains_along le) full

theorem rows_along {n k : Index} (le : n ≤ k) (target : catalogue.AtRows C k X)
    (computes : (written.presentationAt k).RowsCompute target) :
    (written.presentationAt n).RowsCompute (Catalogue.restrictAlong le target) := by
  intro i d law
  obtain ⟨retained, exactly⟩ := written.law_in_later_prefix le law
  exact (OperationReindex.equation_iff (catalogue.signatureAt k) (catalogue.includeRoot le) target
    ((written.presentationAt n).equation law)).mpr
    (Eq.mp (congrArg (Observation.Computes target) exactly) (computes retained))

theorem full_of_all (every : ∀ n, FullTarget (Catalogue.restrict n model) ((written.prefixDomains n).templates C)) :
    FullTarget model (written.unionDomains.templates C) := by
  let functional : TargetEvaluation.Functional model := fun {op} left right =>
    (every (catalogue.birth op)).functional (op := catalogue.atBirth op) left right
  refine ⟨functional, ?_, ?_⟩
  · intro op env checks
    let earlier := catalogue.atBirth op
    let modelEarlier := Catalogue.restrict (catalogue.birth op) model
    have full := every (catalogue.birth op)
    have validUnion := ((written.unionDomains.context op).valid_iff_checks model functional env).mpr checks
    have validEarlier := (valid_at written model earlier env).mpr validUnion
    exact full.eligible (op := earlier) env
      ((((written.prefixDomains (catalogue.birth op)).context earlier).valid_iff_checks modelEarlier full.functional env).mp validEarlier)
  · intro op row guard
    let earlier := catalogue.atBirth op
    let modelEarlier := Catalogue.restrict (catalogue.birth op) model
    let env := fun slot => model.input row slot
    have full := every (catalogue.birth op)
    have validEarlier := (((written.prefixDomains (catalogue.birth op)).context earlier).valid_iff_checks modelEarlier full.functional env).mpr
      (full.reverse (op := earlier) row)
    exact ((written.unionDomains.context op).valid_iff_checks model functional env).mp
      ((valid_at written model earlier env).mp validEarlier) guard

theorem rows_compute_iff : written.union.RowsCompute model ↔
    ∀ n, (written.presentationAt n).RowsCompute (Catalogue.restrict n model) := by
  constructor
  · intro computed n i d law
    obtain ⟨inUnion, exactly⟩ := written.law_in_union n law
    exact (OperationReindex.equation_iff catalogue.signature (fun root : catalogue.Visible n => root.val) model
      ((written.presentationAt n).equation law)).mpr
      (Eq.mp (congrArg (Observation.Computes model) exactly) (computed inUnion))
  · intro computed i d law
    obtain ⟨n, previous, exactly⟩ := written.law_from_prefix law
    exact Eq.mpr (congrArg (Observation.Computes model) exactly)
      ((OperationReindex.equation_iff catalogue.signature (fun root : catalogue.Visible n => root.val) model
        ((written.presentationAt n).equation previous)).mp (computed n previous))

/-- A model of the ordered union is exactly a model of every
    cumulative prefix after restriction to that actual signature. -/
theorem models_iff : (FullTarget model (written.unionDomains.templates C) ∧ written.union.RowsCompute model) ↔
    ∀ n, FullTarget (Catalogue.restrict n model) ((written.prefixDomains n).templates C) ∧
      (written.presentationAt n).RowsCompute (Catalogue.restrict n model) := by
  constructor
  · rintro ⟨given, computed⟩ n
    exact ⟨full_at written model given n, (rows_compute_iff written model).mp computed n⟩
  · intro all
    exact ⟨full_of_all written model (fun n => (all n).1), (rows_compute_iff written model).mpr (fun n => (all n).2)⟩

end Written

section Gluing

variable {catalogue : Catalogue Index J} {X Y : Diagram.{max u m,max u m,max u m} J}

/-- Exact compatible actual row records on a common cubical diagram.
    Restriction drops only operations outside the earlier prefix. -/
structure CoherentRows (catalogue : Catalogue Index J) (C : DiagramChain.{max u m,max u m,max u m,max u m} S J) (X : Diagram.{max u m,max u m,max u m} J) where
  atPrefix : ∀ n, catalogue.AtRows C n X
  coherent : ∀ {n k} (le : n ≤ k), Catalogue.restrictAlong le (atPrefix k) = atPrefix n

namespace CoherentRows

def ofUnion (model : catalogue.UnionRows C X) : CoherentRows catalogue C X :=
  ⟨fun n => Catalogue.restrict n model, fun le => Catalogue.restrict_coherent le model⟩

variable (family : CoherentRows catalogue C X)

/-- A row of a union operation is its literal row at the first prefix
    where that operation occurs. Its input and output are unchanged. -/
def glue : catalogue.UnionRows C X where
  Row op := (family.atPrefix (catalogue.birth op)).Row (catalogue.atBirth op)
  input {op} row slot := (family.atPrefix (catalogue.birth op)).input row slot
  output {op} row := (family.atPrefix (catalogue.birth op)).output row

section RecordsAtHead

variable {K : SortCategory.{v,v}} {T : DirectedStages.{v}} {D : DiagramChain.{v,v,v,v} T K}
  {Z : Diagram.{v,v,v} K}

structure AtHead (head : Head K) where
  Row : Type (v)
  input : Row → (slot : head.inputs.scope.Variable) → (Z.carrier (head.inputs.scope.sort slot)).At (head.inputs.scope.cube slot)
  output : Row → (Z.carrier head.sort).At head.cube

def rowData {sig : Signature K}
    (model : DemandInterpretation.{v,v,v,v,v,v,v,v,v} (sig.profile D) Z) (op : sig.Operation) :
    AtHead (Z := Z) (sig.head op) := ⟨model.Row op, model.input, model.output⟩

def ofData {sig : Signature K} (replace : ∀ op : sig.Operation, AtHead (Z := Z) (sig.head op)) :
    DemandInterpretation.{v,v,v,v,v,v,v,v,v} (sig.profile D) Z where
  Row op := (replace op).Row
  input {op} := (replace op).input
  output {op} := (replace op).output

theorem data_ext {sig : Signature K}
    {first next : DemandInterpretation.{v,v,v,v,v,v,v,v,v} (sig.profile D) Z}
    (same : ∀ op, rowData first op = rowData next op) : first = next :=
  congrArg ofData (funext same)

end RecordsAtHead

theorem restrict_glue (n : Index) : Catalogue.restrict n family.glue = family.atPrefix n := by
  apply data_ext
  intro op
  exact (congrArg (fun model => rowData model (catalogue.atBirth (catalogue.intoUnion op)))
    (family.coherent op.1.property)).symm

theorem glue_ofUnion (model : catalogue.UnionRows C X) : (ofUnion model).glue = model := rfl

def glueMap {other : CoherentRows catalogue C Y} {map : DiagramMap X Y}
    (carries : ∀ n, DemandInterpretation.Map (family.atPrefix n) (other.atPrefix n) map) :
    DemandInterpretation.Map family.glue other.glue map where
  row {op} row := (carries (catalogue.birth op)).row row
  input {op} row slot := (carries (catalogue.birth op)).input row slot
  output {op} row := (carries (catalogue.birth op)).output row

theorem maps_iff {other : CoherentRows catalogue C Y} (map : DiagramMap X Y) :
    Nonempty (DemandInterpretation.Map family.glue other.glue map) ↔
      ∀ n, Nonempty (DemandInterpretation.Map (family.atPrefix n) (other.atPrefix n) map) := by
  constructor
  · rintro ⟨found⟩ n
    have restricted := Catalogue.restrictMap n found
    rw [restrict_glue family n, restrict_glue other n] at restricted
    exact ⟨restricted⟩
  · intro all
    exact ⟨family.glueMap (fun n => Classical.choice (all n))⟩

end CoherentRows

theorem Written.glue_models_iff (written : Written catalogue) (family : CoherentRows catalogue C X) :
    (FullTarget family.glue (written.unionDomains.templates C) ∧ written.union.RowsCompute family.glue) ↔
    ∀ n, FullTarget (family.atPrefix n) ((written.prefixDomains n).templates C) ∧
      (written.presentationAt n).RowsCompute (family.atPrefix n) := by
  exact (written.models_iff family.glue).trans
    (forall_congr' fun n => by rw [family.restrict_glue])

end Gluing

end OrderedUnion

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
