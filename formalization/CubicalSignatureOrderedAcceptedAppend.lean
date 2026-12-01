import CubicalSignatureOrderedRawBlocks
import CubicalSignatureAppendOperationReindex

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open ProfileCompiler (Table)
open ProfileCompiler.Independent
open ProfileCompiler.Independent.AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

namespace OrderedAcceptedAppend

open OrderedUnion
open FiniteAppendTower (Stage Step)

/-- The old and enlarged scopes of a single accepted append. -/
inductive Index : Type m
  | original
  | appended

private def Reaches : Index → Index → Prop
  | .appended, .original => False
  | _, _ => True

instance stageOrder : StageOrder Index where
  le := Reaches
  refl index := by cases index <;> exact True.intro
  trans := by
    intro i j k first next
    cases i <;> cases j <;> cases k <;> first | exact True.intro | exact first | exact next
  initial := .original

theorem grows : Index.original ≤ Index.appended := True.intro

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {solver : Assembly.{m}}

set_option hygiene false in
local notation "Block" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq solver

variable {earlier : Block} (step : Step earlier)

def roots : Index.{m} → Type m
  | .original => earlier.signature.Constructor
  | .appended => step.headers.signature.Constructor

def catalogue : Catalogue.{m,m} Index.{m} J where
  Root := roots step
  declare
    | .original, root => earlier.signature.declare root
    | .appended, root => step.headers.signature.declare root

abbrev signatureAt (n : Index) := Catalogue.signatureAt.{m,m} (catalogue step) n

def originalRoot (root : earlier.signature.Constructor) : Catalogue.Visible.{m,m} (catalogue step) Index.original :=
  ⟨⟨Index.original, root⟩, StageOrder.refl Index.original⟩

def originalBack : Catalogue.Visible.{m,m} (catalogue step) Index.original → earlier.signature.Constructor
  | ⟨⟨.original, root⟩, _⟩ => root
  | ⟨⟨.appended, _⟩, impossible⟩ => False.elim impossible

def jointRoot : step.next.signature.Constructor → Catalogue.Visible.{m,m} (catalogue step) Index.appended
  | .inl root => (catalogue step).includeRoot grows (originalRoot step root)
  | .inr root => ⟨⟨Index.appended, root⟩, StageOrder.refl Index.appended⟩

def jointBack : Catalogue.Visible.{m,m} (catalogue step) Index.appended → step.next.signature.Constructor
  | ⟨⟨.original, root⟩, _⟩ => .inl root
  | ⟨⟨.appended, root⟩, _⟩ => .inr root

def originalInverse : OperationReindex.Inverse (signatureAt step .original) (originalRoot step) where
  label := originalBack step
  left _ := rfl
  right
    | ⟨⟨.original, _⟩, _⟩ => rfl
    | ⟨⟨.appended, _⟩, impossible⟩ => False.elim impossible

def jointInverse : OperationReindex.Inverse (signatureAt step .appended) (jointRoot step) where
  label := jointBack step
  left root := by cases root <;> rfl
  right
    | ⟨⟨.original, _⟩, _⟩ => rfl
    | ⟨⟨.appended, _⟩, _⟩ => rfl

theorem original_signature : OperationReindex.indexed (signatureAt step .original) (originalRoot step) = earlier.signature :=
  rfl

theorem joint_signature : OperationReindex.indexed (signatureAt step .appended) (jointRoot step) = step.next.signature := by
  apply congrArg (Signature.mk step.next.signature.Constructor)
  funext root
  cases root <;> rfl

theorem original_to_joint (root : earlier.signature.Constructor) :
    (catalogue step).includeRoot grows (originalRoot step root) = jointRoot step (.inl root) :=
  rfl

section Retag

variable {L : Type m} {a b : L → Declaration J}

private def retagOperation (same : a = b) (op : (Signature.mk L a).Operation) : (Signature.mk L b).Operation :=
  ⟨op.1, cast (congrArg Declaration.Instance (congrFun same op.1)) op.2⟩

private theorem retag_head (same : a = b) (op : (Signature.mk L a).Operation) :
    (Signature.mk L b).head (retagOperation same op) = (Signature.mk L a).head op := by
  cases same
  rfl

private def retagContext (same : a = b) {arity : Arity J} (ctx : Context (Signature.mk L a) arity) :
    Context (Signature.mk L b) arity := by
  cases same
  exact ctx

private def retagDomains (same : a = b) (domains : Domains (Signature.mk L a)) :
    Domains (Signature.mk L b) := by
  cases same
  exact domains

private def retagEquation (same : a = b) {i d} (equation : Equation (Signature.mk L a) i d) :
    Equation (Signature.mk L b) i d := by
  cases same
  exact equation

private def retagPath (same : a = b) {op d} (path : IdentityConstructor (Signature.mk L a) op d) :
    IdentityConstructor (Signature.mk L b) (retagOperation same op) d := by
  cases same
  exact path

private def retag (same : a = b) (presentation : Presentation (Signature.mk L a)) :
    Presentation (Signature.mk L b) where
  domains := retagDomains same presentation.domains
  IndexLaw := presentation.IndexLaw
  indexEquation name := retagEquation same (presentation.indexEquation name)
  Identity := presentation.Identity
  cell name := retagOperation same (presentation.cell name)
  dimension := presentation.dimension
  identity name := retagPath same (presentation.identity name)

private theorem retag_typed (same : a = b) (presentation : Presentation (Signature.mk L a))
    (typed : ConsequentLaws.Typed (C := C) presentation) : ConsequentLaws.Typed (C := C) (retag same presentation) := by
  cases same
  exact typed

private theorem retag_domain (same : a = b) (p : Presentation (Signature.mk L a)) (op : (Signature.mk L a).Operation) :
    (retag same p).domains.context (retagOperation same op) =
      (congrArg Head.inputs (retag_head same op)).symm ▸ retagContext same (p.domains.context op) := by
  cases same
  rfl

private theorem retagContext_reindex (same : a = b) {M : Type m} (lookup : M → L)
    {arity} (ctx : Context (OperationReindex.indexed (Signature.mk L a) lookup) arity) :
    retagContext same (OperationReindex.context (Signature.mk L a) lookup ctx) =
      OperationReindex.context (Signature.mk L b) lookup
        (retagContext (congrArg (fun declare => declare ∘ lookup) same) ctx) := by
  cases same
  rfl

private theorem retagEquation_reindex (same : a = b) {M : Type m} (lookup : M → L) {i d}
    (eq : Equation (OperationReindex.indexed (Signature.mk L a) lookup) i d) :
    retagEquation same (OperationReindex.equation (Signature.mk L a) lookup eq) =
      OperationReindex.equation (Signature.mk L b) lookup
        (retagEquation (congrArg (fun declare => declare ∘ lookup) same) eq) := by
  cases same
  rfl

private theorem retag_law (same : a = b) (p : Presentation (Signature.mk L a)) {i d} (law : p.Law i d) :
    ∃ renamed : (retag same p).Law i d, (retag same p).equation renamed = retagEquation same (p.equation law) := by
  cases same
  exact ⟨law, rfl⟩

private def retagRows (same : a = b) {Y : Diagram.{m,m,m} J}
    (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Signature.mk L a).profile C) Y) :
    DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Signature.mk L b).profile C) Y := by
  cases same
  exact rows

private theorem retagRows_reindex (same : a = b) {M : Type m} (lookup : M → L)
    {Y : Diagram.{m,m,m} J}
    (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Signature.mk L a).profile C) Y) :
    OperationReindex.records (Signature.mk L b) lookup (retagRows same rows) =
      retagRows (congrArg (fun declare => declare ∘ lookup) same)
        (OperationReindex.records (Signature.mk L a) lookup rows) := by
  cases same
  rfl

private theorem retag_model (same : a = b) (p : Presentation (Signature.mk L a)) {Y : Diagram.{m,m,m} J}
    (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Signature.mk L a).profile C) Y)
    (full : FullTarget rows (p.domains.templates C)) (computes : p.RowsCompute rows) :
    FullTarget (retagRows same rows) ((retag same p).domains.templates C) ∧
      (retag same p).RowsCompute (retagRows same rows) := by
  cases same
  exact ⟨full, computes⟩

end Retag

set_option hygiene false in
local notation "Joined" => step.next.signature
set_option hygiene false in
local notation "Original" => earlier.signature
set_option hygiene false in
local notation "Old" => signatureAt step Index.original
set_option hygiene false in
local notation "Top" => signatureAt step Index.appended
set_option hygiene false in
local notation "TopView" => OperationReindex.indexed Top (jointRoot step)

private theorem jointDeclarations : (Joined).declare = (TopView).declare :=
  funext fun root => by cases root <;> rfl

/-- The actual compiled joined presentation with its declaration
    function read through the ordered root table. Law addresses are unchanged. -/
def joinedView : Presentation TopView :=
  retag (jointDeclarations step) step.next.written

/-- The declaration retag of the actually accepted presentation is
transport along the full signature equality. -/
theorem joinedView_eq_cast :
    joinedView step = cast (congrArg Presentation (joint_signature step).symm) step.next.written := by
  have exactCast {L : Type m} {a b : L → Declaration J} (same : a = b)
      (presentation : Presentation (Signature.mk L a)) :
      retag same presentation =
        cast (congrArg Presentation (congrArg (Signature.mk L) same)) presentation := by
    cases same
    rfl
  exact exactCast (jointDeclarations step) step.next.written

theorem joinedView_typed : ConsequentLaws.Typed (C := C) (joinedView step) :=
  retag_typed (jointDeclarations step) step.next.written step.next.compiled.result.certificate.typed

private theorem joinedView_old_domain (op : (Original).Operation) :
    (joinedView step).domains.context (OperationReindex.operation TopView Sum.inl op) =
      OperationReindex.context TopView Sum.inl (earlier.written.domains.context op) := by
  let oldOp := OperationReindex.operation Joined Sum.inl op
  have agree := retag_domain (jointDeclarations step) step.next.written oldOp
  change (joinedView step).domains.context (OperationReindex.operation TopView Sum.inl op) =
    retagContext (jointDeclarations step) (step.next.written.domains.context oldOp) at agree
  exact agree.trans ((congrArg (retagContext (jointDeclarations step))
    (step.original_domain_reindexed op)).trans
    (retagContext_reindex (jointDeclarations step) Sum.inl (earlier.written.domains.context op)))

private theorem index_type (stage : Block) (i : J.Obj) (d : Nat) :
    stage.written.IndexLaw i d = stage.body.IndexLaw i d := by
  obtain ⟨_, _, _, _, exactBody⟩ := stage.body.lower_exact stage.compiled.headers sortEq solver stage.compiled.bodyRead
  exact congrArg (fun source => source.IndexLaw i d) exactBody

private theorem cell_type (stage : Block) : stage.written.Identity = stage.body.Identity := by
  obtain ⟨_, _, _, _, exactBody⟩ := stage.body.lower_exact stage.compiled.headers sortEq solver stage.compiled.bodyRead
  exact congrArg (fun source => source.Identity) exactBody

def newIndex {i d} (name : step.addition.IndexLaw i d) : (joinedView step).IndexLaw i d :=
  (index_type step.next i d).symm ▸
    (Sum.inr name : (Body.append earlier.table step.table earlier.body step.addition).IndexLaw i d)

def newCell (name : step.addition.Identity) : (joinedView step).Identity :=
  (cell_type step.next).symm ▸
    (Sum.inr name : (Body.append earlier.table step.table earlier.body step.addition).Identity)

private def liftPath (base : Signature J) {Label : Type m} (lookup : Label → base.Constructor)
    {op : (OperationReindex.indexed base lookup).Operation} {d : Nat}
    (path : IdentityConstructor (OperationReindex.indexed base lookup) op d) :
    IdentityConstructor base (OperationReindex.operation base lookup op) d :=
  ⟨path.dimension, fun side => OperationReindex.code base lookup (path.endpoint side)⟩

/-- Keep the old clauses at their original introduction and the exact
    new clauses from the actual combined scope at the appended prefix.
    The new contexts and right-hand sides can refer to old roots. -/
def written : Written.{m,m} (catalogue step) where
  domains
    | ⟨⟨Index.original, root⟩, ordinary⟩ =>
      OperationReindex.context Old (originalRoot step) (earlier.written.domains.context ⟨root, ordinary⟩)
    | ⟨⟨Index.appended, root⟩, ordinary⟩ =>
      OperationReindex.context Top (jointRoot step) ((joinedView step).domains.context ⟨Sum.inr root, ordinary⟩)
  introduced
    | .original => {
      IndexLaw := earlier.written.IndexLaw
      index name := OperationReindex.equation Old (originalRoot step) (earlier.written.indexEquation name)
      Cell := earlier.written.Identity
      cell name := OperationReindex.operation Old (originalRoot step) (earlier.written.cell name)
      dimension := earlier.written.dimension
      path name := liftPath Old (originalRoot step) (earlier.written.identity name)
    }
    | .appended => {
      IndexLaw := step.addition.IndexLaw
      index name := OperationReindex.equation Top (jointRoot step) ((joinedView step).indexEquation (newIndex step name))
      Cell := step.addition.Identity
      cell name := OperationReindex.operation Top (jointRoot step) ((joinedView step).cell (newCell step name))
      dimension name := (joinedView step).dimension (newCell step name)
      path name := liftPath Top (jointRoot step) ((joinedView step).identity (newCell step name))
    }

theorem original_domain (op : (Original).Operation) :
    ((written step).prefixDomains Index.original).context (OperationReindex.operation Old (originalRoot step) op) =
      OperationReindex.context Old (originalRoot step) (earlier.written.domains.context op) := by
  change OperationReindex.context Old id _ = _
  exact OperationReindex.context_id _ _

/-- The cumulative domains are exactly those of the actual joined source,
    after relabeling its selected constructors. -/
theorem appended_domain (op : (TopView).Operation) :
    ((written step).prefixDomains Index.appended).context (OperationReindex.operation Top (jointRoot step) op) =
      OperationReindex.context Top (jointRoot step) ((joinedView step).domains.context op) := by
  rcases op with ⟨root | root, ordinary⟩
  · let source : (Original).Operation := ⟨root, ordinary⟩
    let ctx := earlier.written.domains.context source
    have before := (written step).domains_along grows (OperationReindex.operation Old (originalRoot step) source)
    let rename := OperationReindex.context Top ((catalogue step).includeRoot grows) (arity := ((Original).head source).inputs)
    let expand := OperationReindex.context Top (jointRoot step) (arity := ((Original).head source).inputs)
    exact before.trans ((congrArg rename (original_domain step source)).trans
      ((OperationReindex.context_compose Top ((catalogue step).includeRoot grows) (originalRoot step) ctx).trans
        ((OperationReindex.context_compose Top (jointRoot step) Sum.inl ctx).symm.trans
          (congrArg expand (joinedView_old_domain step source).symm))))
  · change OperationReindex.context Top id _ = _
    exact OperationReindex.context_id _ _

private theorem oldTyped :
    ConsequentLaws.Typed (C := C) ((written step).introducedAt Index.original) := by
  intro i d law
  cases law with
  | index name =>
    let source : earlier.written.Law i d := .index name
    exact OperationReindex.licensed_equation Old (originalRoot step) earlier.written.domains
      ((written step).prefixDomains Index.original) (original_domain step)
      (earlier.written.equation source) (earlier.compiled.result.certificate.typed source)
  | endpoint name side =>
    let source := @Presentation.Law.endpoint J Original earlier.written name side
    exact OperationReindex.licensed_equation Old (originalRoot step) earlier.written.domains
      ((written step).prefixDomains Index.original) (original_domain step)
      (earlier.written.equation source) (earlier.compiled.result.certificate.typed source)

private theorem addedTyped :
    ConsequentLaws.Typed (C := C) ((written step).introducedAt Index.appended) := by
  intro i d law
  cases law with
  | index name =>
    let source : (joinedView step).Law i d := .index (newIndex step name)
    exact OperationReindex.licensed_equation Top (jointRoot step) (joinedView step).domains
      ((written step).prefixDomains Index.appended) (appended_domain step)
      ((joinedView step).equation source) (joinedView_typed step source)
  | endpoint name side =>
    let source := @Presentation.Law.endpoint J TopView (joinedView step) (newCell step name) side
    exact OperationReindex.licensed_equation Top (jointRoot step) (joinedView step).domains
      ((written step).prefixDomains Index.appended) (appended_domain step)
      ((joinedView step).equation source) (joinedView_typed step source)

/-- Every cumulative prefix is typed using only the actual old and joined
    compiler certificates. -/
theorem typed (n : Index) : ConsequentLaws.Typed (C := C) ((written step).presentationAt n) := by
  have atBirth : ∀ due, ConsequentLaws.Typed (C := C) ((written step).introducedAt due) := by
    intro due
    cases due with
    | original => exact oldTyped step
    | appended => exact addedTyped step
  exact fun {i d} law => (written step).typed_from_introduced atBirth n (i := i) (d := d) law

private theorem equation_id (signature : Signature J) {i d} (law : Equation signature i d) :
    OperationReindex.equation signature id law = law := by
  rcases law with ⟨⟨root, slot⟩, face, project, code⟩
  exact congrArg (Equation.mk ⟨root, slot⟩ face project) (OperationReindex.code_id signature code)

/-- Select the occurrence of an introduced clause in the later
    cumulative presentation, remembering a cell's selected side. -/
def cumulativeLaw {n k : Index.{m}} (le : n ≤ k) {i d}
    (law : ((written step).introducedAt n).Law i d) : ((written step).presentationAt k).Law i d := by
  cases law with
  | index name => exact .index ⟨⟨n, le⟩, name⟩
  | endpoint name side =>
    exact @Presentation.Law.endpoint J (signatureAt step k) ((written step).presentationAt k) ⟨⟨n, le⟩, name⟩ side

theorem cumulative_law_exact {n k : Index.{m}} (le : n ≤ k) {i d}
    (law : ((written step).introducedAt n).Law i d) :
    ((written step).presentationAt k).equation (cumulativeLaw step le law) =
      OperationReindex.equation (signatureAt step k) ((catalogue step).includeRoot le)
        (((written step).introducedAt n).equation law) := by
  cases law <;> rfl

/-- The newly introduced index law is exactly the right-addressed
    equation selected by actual accepted whole-body lowering. -/
theorem new_index_exact {i d} (name : step.addition.IndexLaw i d) :
    let introduced : ((written step).introducedAt Index.appended).Law i d := .index name
    ((written step).presentationAt Index.appended).equation (cumulativeLaw step (StageOrder.refl _) introduced) =
      OperationReindex.equation Top (jointRoot step) ((joinedView step).indexEquation (newIndex step name)) := by
  dsimp only
  let address : ((written step).introducedAt Index.appended).Law i d := .index name
  exact (cumulative_law_exact step (StageOrder.refl _) address).trans (equation_id _ _)

/-- Either side of a new cell replays its actual accepted endpoint,
    with its face, sort projection and entire dependent slot code. -/
theorem new_endpoint_exact (name : step.addition.Identity) (side : Bool) :
    let source := @Presentation.Law.endpoint J TopView (joinedView step) (newCell step name) side
    let introduced := @Presentation.Law.endpoint J Top ((written step).introducedAt Index.appended) name side
    ((written step).presentationAt Index.appended).equation (cumulativeLaw step (StageOrder.refl _) introduced) =
      OperationReindex.equation Top (jointRoot step) ((joinedView step).equation source) := by
  dsimp only
  exact (cumulative_law_exact step (StageOrder.refl _)
    (@Presentation.Law.endpoint J Top ((written step).introducedAt Index.appended) name side)).trans (equation_id _ _)

/-- A joined-scope application of an old constructor keeps its earlier
    root and every argument when read in the appended ordered prefix. -/
theorem old_call_exact {scope : DemandScope.{m,m,m} J} (op : (Original).Operation)
    (args : ∀ slot : ((Original).head op).inputs.scope.Variable,
      Code TopView scope (((Original).head op).inputs.scope.sort slot) (((Original).head op).inputs.scope.cube slot)) :
    OperationReindex.code Top (jointRoot step) (Code.apply (OperationReindex.operation TopView Sum.inl op) args) =
      Code.apply ((catalogue step).includeOperation grows (OperationReindex.operation Old (originalRoot step) op))
        (fun slot => OperationReindex.code Top (jointRoot step) (args slot)) :=
  rfl

/-- Actual original index and endpoint addresses in the enlarged prefix. -/
def originalLaw {i d} (law : earlier.written.Law i d) : ((written step).introducedAt Index.original).Law i d := by
  cases law with
  | index name => exact .index name
  | endpoint name side => exact @Presentation.Law.endpoint J Old ((written step).introducedAt Index.original) name side

theorem original_law_exact {i d} (law : earlier.written.Law i d) :
    ((written step).presentationAt Index.appended).equation (cumulativeLaw step grows (originalLaw step law)) =
      OperationReindex.equation Top (jointRoot step) (OperationReindex.equation TopView Sum.inl
        (earlier.written.equation law)) := by
  have introducedExact : ((written step).introducedAt Index.original).equation (originalLaw step law) =
      OperationReindex.equation Old (originalRoot step) (earlier.written.equation law) := by
    cases law <;> rfl
  let oldIntoTop := OperationReindex.equation Top ((catalogue step).includeRoot grows) (i := i) (d := d)
  exact (cumulative_law_exact step grows (originalLaw step law)).trans
    ((congrArg oldIntoTop introducedExact).trans
      ((OperationReindex.equation_compose Top ((catalogue step).includeRoot grows) (originalRoot step)
        (earlier.written.equation law)).trans
        (OperationReindex.equation_compose Top (jointRoot step) Sum.inl (earlier.written.equation law)).symm))

theorem original_law_reads_joined {i d} (law : earlier.written.Law i d) :
    ∃ actual : (joinedView step).Law i d,
      ((written step).presentationAt Index.appended).equation (cumulativeLaw step grows (originalLaw step law)) =
        OperationReindex.equation Top (jointRoot step) ((joinedView step).equation actual) := by
  obtain ⟨retained, exactRetained⟩ := step.original_equation_reindexed law
  obtain ⟨renamed, exactRenamed⟩ := retag_law (jointDeclarations step) step.next.written retained
  have expanded : (joinedView step).equation renamed =
      OperationReindex.equation TopView Sum.inl (earlier.written.equation law) :=
    exactRenamed.trans ((congrArg (retagEquation (jointDeclarations step)) exactRetained).trans
      (retagEquation_reindex (jointDeclarations step) Sum.inl (earlier.written.equation law)))
  exact ⟨renamed, (original_law_exact step law).trans
    (congrArg (OperationReindex.equation Top (jointRoot step)) expanded.symm)⟩

/-- Every clause reconstructed in the ordered cumulative presentation
    computes in any full interpretation of the accepted joined clauses. -/
theorem joined_computations_to_ordered {Y : Diagram.{m,m,m} J}
    (target : Catalogue.AtRows.{m,m} (catalogue step) C Index.appended Y)
    (holds : (joinedView step).RowsCompute (OperationReindex.records Top (jointRoot step) target)) :
    ((written step).presentationAt Index.appended).RowsCompute target := by
  intro i d law
  cases law with
  | index address =>
    rcases address with ⟨⟨birth, le⟩, name⟩
    cases birth with
    | original =>
      let original : earlier.written.Law i d := .index name
      obtain ⟨actual, same⟩ := original_law_reads_joined step original
      exact Eq.mpr (congrArg (PresentationEquivalence.Observation.Computes target) same)
        ((OperationReindex.equation_iff Top (jointRoot step) target ((joinedView step).equation actual)).mp (holds actual))
    | appended =>
      let actual : (joinedView step).Law i d := .index (newIndex step name)
      exact Eq.mpr (congrArg (PresentationEquivalence.Observation.Computes target) (new_index_exact step name))
        ((OperationReindex.equation_iff Top (jointRoot step) target ((joinedView step).equation actual)).mp (holds actual))
  | endpoint address side =>
    rcases address with ⟨⟨birth, le⟩, name⟩
    cases birth with
    | original =>
      let original := @Presentation.Law.endpoint J Original earlier.written name side
      obtain ⟨actual, same⟩ := original_law_reads_joined step original
      exact Eq.mpr (congrArg (PresentationEquivalence.Observation.Computes target) same)
        ((OperationReindex.equation_iff Top (jointRoot step) target ((joinedView step).equation actual)).mp (holds actual))
    | appended =>
      let actual := @Presentation.Law.endpoint J TopView (joinedView step) (newCell step name) side
      exact Eq.mpr (congrArg (PresentationEquivalence.Observation.Computes target) (new_endpoint_exact step name side))
        ((OperationReindex.equation_iff Top (jointRoot step) target ((joinedView step).equation actual)).mp (holds actual))

private def domainsOnly {sig : Signature J} (domains : Domains sig) : Presentation sig where
  domains := domains
  IndexLaw _ _ := PEmpty
  indexEquation impossible := impossible.elim
  Identity := PEmpty
  cell impossible := impossible.elim
  dimension impossible := impossible.elim
  identity impossible := impossible.elim

theorem appended_full_iff {Y : Diagram.{m,m,m} J}
    (target : Catalogue.AtRows.{m,m} (catalogue step) C Index.appended Y) :
    FullTarget (OperationReindex.records Top (jointRoot step) target) ((joinedView step).domains.templates C) ↔
      FullTarget target (((written step).prefixDomains Index.appended).templates C) := by
  let source := domainsOnly (joinedView step).domains
  let output := domainsOnly ((written step).prefixDomains Index.appended)
  have aligned : OperationReindex.Alignment Top (jointRoot step) source output := by
    refine ⟨appended_domain step, ?_, ?_⟩
    all_goals
      intro _ _ law
      cases law with
      | index impossible => exact impossible.elim
      | endpoint impossible _ => exact impossible.elim
  exact aligned.full_iff Top (jointRoot step) target ((jointInverse step).onto Top (jointRoot step))

private def visibleAtTop (root : (catalogue step).signature.Constructor) : (Top).Constructor :=
  ⟨root, by cases root.1 <;> exact True.intro⟩

/-- Read an actual accepted joined model on the union's root addresses. -/
def joinedRows {Y : Diagram.{m,m,m} J} (target : step.next.Rows Y) :
    Catalogue.UnionRows.{m,m} (catalogue step) C Y :=
  OperationReindex.records Top (visibleAtTop step)
    (OperationReindex.restore Top (jointRoot step) (jointInverse step) (retagRows (jointDeclarations step) target))

theorem joinedRows_at_top {Y : Diagram.{m,m,m} J} (target : step.next.Rows Y) :
    OperationReindex.records Top (jointRoot step) (Catalogue.restrict Index.appended (joinedRows step target)) =
      retagRows (jointDeclarations step) target := by
  exact OperationReindex.records_restore Top (jointRoot step) (jointInverse step) (retagRows (jointDeclarations step) target)

/-- After reading the top prefix back at the accepted joined
addresses, only transport along the actual signature equality remains. -/
theorem joinedRows_at_top_eq_cast {Y : Diagram.{m,m,m} J} (target : step.next.Rows Y) :
    OperationReindex.records Top (jointRoot step) (Catalogue.restrict Index.appended (joinedRows step target)) =
      cast (congrArg (fun sig : Signature J => DemandInterpretation (sig.profile C) Y)
        (joint_signature step).symm) target := by
  have exactCast {L : Type m} {a b : L → Declaration J} (same : a = b)
      (rows : DemandInterpretation ((Signature.mk L a).profile C) Y) :
      retagRows same rows = cast
        (congrArg (fun sig : Signature J => DemandInterpretation (sig.profile C) Y)
          (congrArg (Signature.mk L) same)) rows := by
    cases same
    rfl
  exact (joinedRows_at_top step target).trans (exactCast (jointDeclarations step) target)

theorem joinedRows_at_original {Y : Diagram.{m,m,m} J} (target : step.next.Rows Y) :
    OperationReindex.records Old (originalRoot step) (Catalogue.restrict Index.original (joinedRows step target)) =
      step.reduct target := by
  let oldView := OperationReindex.records (C := C) (X := Y) TopView (Sum.inl : earlier.Root → earlier.Root ⊕ step.Root)
  have lift := congrArg oldView (joinedRows_at_top step target)
  exact lift.trans (retagRows_reindex (jointDeclarations step) Sum.inl target)

/-- Every actual full model of the accepted joined presentation gives
    a full model of the ordered union on the same carrier. -/
theorem joined_model_to_union {Y : Diagram.{m,m,m} J}
    (target : step.next.Rows Y) (model : step.next.Full target) :
    FullTarget (joinedRows step target) ((written step).unionDomains.templates C) ∧
      (written step).union.RowsCompute (joinedRows step target) := by
  let upper := Catalogue.restrict Index.appended (joinedRows step target)
  have compiled := retag_model (jointDeclarations step) step.next.written target model.1 model.2
  have upperFull : FullTarget upper (((written step).prefixDomains Index.appended).templates C) :=
    (appended_full_iff step upper).mp ((joinedRows_at_top step target).symm ▸ compiled.1)
  have upperLaws : ((written step).presentationAt Index.appended).RowsCompute upper :=
    joined_computations_to_ordered step upper ((joinedRows_at_top step target).symm ▸ compiled.2)
  apply ((written step).models_iff (joinedRows step target)).mpr
  intro n
  cases n with
  | original => exact ⟨(written step).full_along grows upper upperFull, (written step).rows_along grows upper upperLaws⟩
  | appended => exact ⟨upperFull, upperLaws⟩

variable {X : Diagram.{m,m,m} J}

/-- The original compiler's assigned rows become the seed by the inverse
    address map. No rows at the new root addresses are supplied. -/
def seed (assigned : earlier.Rows X) :
    Catalogue.AtRows.{m,m} (catalogue step) C Index.original X :=
  OperationReindex.restore Old (originalRoot step) (originalInverse step) assigned

theorem seed_exact (assigned : earlier.Rows X) :
    OperationReindex.records Old (originalRoot step) (seed step assigned) = assigned :=
  OperationReindex.records_restore Old (originalRoot step) (originalInverse step) assigned

section Semantics

variable (assigned : earlier.Rows X)

noncomputable abbrev prefixFamily :=
  PrefixFamilies.canonical.{m,m} (written step) (seed step assigned) (typed step)

theorem prefix_family_initial (target : PrefixFamilies.Family.{m,m} (written step) (seed step assigned)) :
    ∃ map : PrefixFamilies.Family.Hom (prefixFamily step assigned) target, ∀ other, other = map :=
  PrefixFamilies.hom_unique (written step) (seed step assigned) (typed step) target

noncomputable abbrev unionModel :=
  PrefixFamilies.canonicalUnion.{m,m} (written step) (seed step assigned) (typed step)

theorem union_initial : (unionModel step assigned).Initial :=
  PrefixFamilies.canonicalUnion_initial (written step) (seed step assigned) (typed step)

def oneStep : FiniteSequential.Chain (Index.original : Index.{m}) Index.appended :=
  .snoc (.nil Index.original) grows

noncomputable abbrev successiveUnion :=
  PrefixFamilies.FiniteChain.model.{m,m} (written step) (seed step assigned) (typed step) oneStep

/-- The relative comparison is over precisely the rows from the
    original compiler source, even when the seed is partial. -/
theorem successive_initial : (successiveUnion step assigned).Initial :=
  FiniteSequential.Chain.union_initial (written step) ⟨X, seed step assigned⟩ (typed step) oneStep

theorem compare_union :
    let successive := successiveUnion step assigned
    let direct := unionModel step assigned
    ∃ forward : FiniteSequential.UnionModel.Map successive direct,
    ∃ backward : FiniteSequential.UnionModel.Map direct successive,
      (forward.comp backward).map = (FiniteSequential.UnionModel.Map.identity successive).map ∧
      (backward.comp forward).map = (FiniteSequential.UnionModel.Map.identity direct).map ∧
      (∀ other : FiniteSequential.UnionModel.Map successive direct, other.map = forward.map) ∧
      (∀ other : FiniteSequential.UnionModel.Map direct successive, other.map = backward.map) := by
  let fromSuccessive := successive_initial step assigned
  let fromDirect := union_initial step assigned
  obtain ⟨first, second⟩ := fromSuccessive.mapTo_inverse fromDirect
  exact ⟨fromSuccessive.mapTo _, fromDirect.mapTo _, first, second,
    fun other => fromSuccessive.unique_maps other _, fun other => fromDirect.unique_maps other _⟩

variable {Y : Diagram.{m,m,m} J}

/-- A full joined model with a strict interpretation of the original
    raw rows restricts to the precise relative union target. -/
def targetFromJoined (target : step.next.Rows Y) (full : step.next.Full target) (base : DiagramMap X Y)
    (carries : DemandInterpretation.Map assigned (step.reduct target) base) :
    FiniteSequential.UnionModel (written step) ⟨X, seed step assigned⟩ where
  carrier := Y
  rows := joinedRows step target
  full := (joined_model_to_union step target full).1
  computes := (joined_model_to_union step target full).2
  unit := base
  unitRows := by
    let readSource := OperationReindex.records Old (originalRoot step) (seed step assigned)
    let readTarget := OperationReindex.records Old (originalRoot step) (Catalogue.restrict Index.original (joinedRows step target))
    have sourceExact : readSource = assigned := seed_exact step assigned
    have targetExact : readTarget = step.reduct target := joinedRows_at_original step target
    have readMap : DemandInterpretation.Map readSource readTarget base :=
      Eq.mpr (congrArg (fun original => DemandInterpretation.Map original readTarget base) sourceExact)
        (Eq.mpr (congrArg (fun read => DemandInterpretation.Map assigned read base) targetExact) carries)
    exact OperationReindex.reflectRowMap Old (originalRoot step) (originalInverse step) readMap

theorem initial_into_joined (target : step.next.Rows Y) (full : step.next.Full target) (base : DiagramMap X Y)
    (carries : DemandInterpretation.Map assigned (step.reduct target) base) :
    ∃ lift : DiagramMap (unionModel step assigned).carrier Y,
      Nonempty (DemandInterpretation.Map (unionModel step assigned).rows (joinedRows step target) lift) ∧
      composeMap (unionModel step assigned).unit lift = base ∧
      ∀ other, DemandInterpretation.Map (unionModel step assigned).rows (joinedRows step target) other →
        composeMap (unionModel step assigned).unit other = base → other = lift :=
  union_initial step assigned (targetFromJoined step assigned target full base carries)

end Semantics

namespace Pointwise

variable {stage : Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical}
  (request : PointwiseAppend.Request stage) (reads : request.NewReadings) (guards : request.Demands reads)

noncomputable abbrev accepted := request.step reads guards

/-- Compile the written additions and construct the typed ordered
    model family in the same accepted branch. -/
theorem replay_and_initiality (assigned : stage.Rows X)
    (target : PrefixFamilies.Family.{m,m} (written (accepted request reads guards))
      (seed (accepted request reads guards) assigned)) :
    ProfileCompiler.Independent.check request.written sortEq Assembly.classical request.joinedPolicy =
        some (accepted request reads guards).next.compiled ∧
      ∃ map : PrefixFamilies.Family.Hom (prefixFamily (accepted request reads guards) assigned) target,
        ∀ other, other = map :=
  ⟨request.step_replays reads guards, prefix_family_initial (accepted request reads guards) assigned target⟩

end Pointwise

end OrderedAcceptedAppend

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
