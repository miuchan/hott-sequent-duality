import CubicalSignaturePrintedPrefixLimits
import CubicalSignatureOrderedAppend

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains.PrintedPrefixLimits.PrintedUnion

open LedgerIteration Signature
open OrdinalRawCompiler (Position)
open AppendConstruction
open FiniteRawScope

universe m

section Generic

variable {K : SortCategory.{m,m}} {Sk : DirectedStages.{m}}
  {chain : DiagramChain.{m,m,m,m} Sk K}
  {book : OrderedUnion.Catalogue.{m,0} Nat K} (source : OrderedUnion.Written.{m,0} book)

private def localRules (n : Nat) : Presentation (book.signatureAt n) where
  domains := source.prefixDomains n
  IndexLaw := (source.introduced n).IndexLaw
  indexEquation := (source.introduced n).index
  Identity := (source.introduced n).Cell
  cell := (source.introduced n).cell
  dimension := (source.introduced n).dimension
  identity := (source.introduced n).path

private theorem computes_by_occurrence {Y : Diagram.{m,m,m} K}
    (model : book.UnionRows chain Y) :
    source.union.RowsCompute model ↔
      ∀ n, (localRules source n).RowsCompute (OrderedUnion.Catalogue.restrict n model) := by
  constructor
  · intro computes n i d law
    cases law with
    | index name =>
      exact (OperationReindex.equation_iff book.signature (fun root : book.Visible n => root.val) model
        ((localRules source n).equation (.index name))).mpr (computes (.index ⟨n,name⟩))
    | endpoint name side =>
      let old := Presentation.Law.endpoint (written := localRules source n) name side
      let wide := Presentation.Law.endpoint (written := source.union) ⟨n,name⟩ side
      exact (OperationReindex.equation_iff book.signature (fun root : book.Visible n => root.val) model
        ((localRules source n).equation old)).mpr (computes wide)
  · intro computes i d law
    cases law with
    | index name =>
      exact (OperationReindex.equation_iff book.signature (fun root : book.Visible name.1 => root.val) model
        ((localRules source name.1).equation (.index name.2))).mp (computes name.1 (.index name.2))
    | endpoint name side =>
      let old := Presentation.Law.endpoint (written := localRules source name.1) name.2 side
      exact (OperationReindex.equation_iff book.signature (fun root : book.Visible name.1 => root.val) model
        ((localRules source name.1).equation old)).mp (computes name.1 old)

private theorem typed_by_occurrence (localRead : ∀ n, ConsequentLaws.Typed (C := chain) (localRules source n)) :
    ∀ n, ConsequentLaws.Typed (C := chain) (source.presentationAt n) := by
  intro n i d law
  cases law with
  | index address =>
    let earlier := localRules source address.1.val
    let original : earlier.Law i d := .index address.2
    exact OperationReindex.licensed_equation (book.signatureAt n) (book.includeRoot address.1.property)
      earlier.domains (source.prefixDomains n) (source.domains_along address.1.property)
      (earlier.equation original) (localRead address.1.val original)
  | endpoint address side =>
    let earlier := localRules source address.1.val
    let original := Presentation.Law.endpoint (written := earlier) address.2 side
    exact OperationReindex.licensed_equation (book.signatureAt n) (book.includeRoot address.1.property)
      earlier.domains (source.prefixDomains n) (source.domains_along address.1.property)
      (earlier.equation original) (localRead address.1.val original)

end Generic


variable {Label Var Token Initial Fresh : Type m} {S : DirectedStages.{m}}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Initial] [DecidableEq Fresh]
  (raw : NumericSortCompiler.Table Label) (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws)
  (C : DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws))
  (start : State (Var := Var) (Token := Token) raw bounded laws C Initial)
  (blocks : ∀ n, Block Label Var Token Initial Fresh n)
  (accepted : ∀ n, (execute raw bounded laws C start blocks n).isSome)

set_option hygiene false in
local notation "J" => (raw.restore bounded).category laws
set_option hygiene false in
local notation "P(" n ")" => Prefix (Fresh := Fresh) raw bounded laws C start n
set_option hygiene false in
local notation "Run(" n ")" => execute raw bounded laws C start blocks n

include accepted in
private theorem succeeds_next (n : Nat) (prior : P(n)) (found : Run(n) = some prior) :
    (prior.executeNext raw bounded laws C start (blocks n)).isSome := by
  obtain ⟨actual, read, success⟩ := (successor_iff raw bounded laws C start blocks n).mp (accepted (n+1))
  have same := Option.some.inj (read.symm.trans found)
  cases same
  exact success

private def nextFor (n : Nat) (prior : P(n)) (found : Run(n) = some prior) :
    prior.Next raw bounded laws C start (blocks n) :=
  (prior.executeNext raw bounded laws C start (blocks n)).get
    (succeeds_next raw bounded laws C start blocks accepted n prior found)

/-- Read the same actual compiler prefixes by structural recursion
    on their successful executions. Their nested root shape remains
    definitionally available at the successor. -/
def realized : ∀ n, {state : P(n) // Run(n) = some state}
  | 0 => ⟨⟨start, .stop, rfl⟩, rfl⟩
  | n+1 =>
    let old := realized n
    let next := nextFor raw bounded laws C start blocks accepted n old.val old.property
    ⟨old.val.extend raw bounded laws C start (blocks n) next,
      execute_successor raw bounded laws C start blocks n old.val old.property next
        (Option.some_get (succeeds_next raw bounded laws C start blocks accepted n old.val old.property)).symm⟩

theorem realized_exact (n : Nat) :
    (realized raw bounded laws C start blocks accepted n).val =
      acceptedAt raw bounded laws C start blocks accepted n :=
  Option.some.inj ((realized raw bounded laws C start blocks accepted n).property.symm.trans
    (prefix_replay raw bounded laws C start blocks accepted n))

set_option hygiene false in
local notation "Seen(" n ")" => (realized raw bounded laws C start blocks accepted n).val
set_option hygiene false in
local notation "Stage(" n ")" => stageAt (Initial := Initial) (Fresh := Fresh) raw bounded laws C (Seen(n)).state

abbrev RootAt (n : Nat) := (Stage(n)).signature.Constructor

set_option hygiene false in
local notation "Root(" n ")" => RootAt raw bounded laws C start blocks accepted n

/-- Exactly the roots declared in each block, excluding the inherited
    roots stored in each successful compiler prefix. -/
def Born : Nat → Type m
  | 0 => Root(0)
  | n+1 => Position.{m} (blocks n).size

set_option hygiene false in
local notation "Birth" => Born raw bounded laws C start blocks accepted

def atBirth : ∀ birth, Birth birth → Root(birth)
  | 0, root => root
  | _+1, root => .inr root

def catalogue : OrderedUnion.Catalogue.{m,0} Nat J where
  Root := Birth
  declare n root := (Stage(n)).signature.declare (atBirth raw bounded laws C start blocks accepted n root)

set_option hygiene false in
local notation "Catalogue" => catalogue raw bounded laws C start blocks accepted

theorem old_declaration (n : Nat) (root : Root(n)) :
    (Stage(n+1)).signature.declare (Sum.inl root) = (Stage(n)).signature.declare root := by
  letI := namesEq (Initial := Initial) (Fresh := Fresh) n
  let prior := realized raw bounded laws C start blocks accepted n
  let next := nextFor raw bounded laws C start blocks accepted n prior.val prior.property
  change next.compiled.headers.signature.declare (.inl root) = _
  exact congrArg (fun declaration => declaration.telescope.lower)
    (RelativeCompilation.Accepted.old_header next.compiled root)

/-- Put an actual root in its unique earlier or fresh piece. -/
def visibleRoot : ∀ n, Root(n) → (Catalogue).Visible n
  | 0, root => ⟨⟨0,root⟩, Nat.le_refl _⟩
  | n+1, .inl root => (Catalogue).includeRoot (Nat.le_succ n) (visibleRoot n root)
  | n+1, .inr root => ⟨⟨n+1,root⟩, Nat.le_refl _⟩

theorem declare_visible : ∀ n (root : Root(n)),
    (Catalogue).signature.declare (visibleRoot raw bounded laws C start blocks accepted n root).val =
      (Stage(n)).signature.declare root
  | 0, _ => rfl
  | n+1, .inl root =>
    (declare_visible n root).trans (old_declaration raw bounded laws C start blocks accepted n root).symm
  | _+1, .inr _ => rfl

/-- Every actual accepted signature is exactly the root reindexing of
    the one canonical union, with original external and argument data. -/
theorem signature_exact (n : Nat) :
    OperationReindex.indexed ((Catalogue).signatureAt n) (visibleRoot raw bounded laws C start blocks accepted n) =
      (Stage(n)).signature := by
  change Signature.mk (Root(n)) _ = Signature.mk (Root(n)) _
  exact congrArg (Signature.mk (Root(n))) (funext (declare_visible raw bounded laws C start blocks accepted n))


def visibleBack : ∀ n, (Catalogue).Visible n → Root(n)
  | 0, ⟨⟨birth,root⟩, early⟩ => cast (congrArg (Birth) (Nat.eq_zero_of_le_zero early)) root
  | n+1, ⟨⟨birth,root⟩, early⟩ =>
    if same : birth = n+1 then
      .inr (cast (congrArg (Birth) same) root)
    else
      .inl (visibleBack n ⟨⟨birth,root⟩, by change birth ≤ n; have bound : birth ≤ n+1 := early; omega⟩)

theorem visibleBack_root : ∀ n (root : Root(n)),
    visibleBack raw bounded laws C start blocks accepted n (visibleRoot raw bounded laws C start blocks accepted n root) = root
  | 0, _ => rfl
  | n+1, .inl old => by
    let before := visibleRoot raw bounded laws C start blocks accepted n old
    have early : before.val.1 ≤ n := before.property
    have different : before.val.1 ≠ n+1 := by omega
    change (if same : before.val.1 = n+1 then Sum.inr (α := Root(n)) (cast (congrArg (Birth) same) before.val.2)
      else Sum.inl (visibleBack raw bounded laws C start blocks accepted n ⟨before.val, by omega⟩)) = _
    rw [dite_eq_right different]
    exact congrArg Sum.inl (visibleBack_root n old)
  | n+1, .inr fresh => by
    simp [visibleBack, visibleRoot]
    rfl

theorem visibleRoot_back : ∀ n (point : (Catalogue).Visible n),
    visibleRoot raw bounded laws C start blocks accepted n (visibleBack raw bounded laws C start blocks accepted n point) = point
  | 0, ⟨⟨birth,root⟩, early⟩ => by
    have atZero := Nat.eq_zero_of_le_zero early
    cases atZero
    rfl
  | n+1, ⟨⟨birth,root⟩, early⟩ => by
    by_cases equal : birth = n+1
    · cases equal
      simp [visibleBack, visibleRoot]
      rfl
    · let before : (Catalogue).Visible n := ⟨⟨birth,root⟩, by
        change birth ≤ n
        have bound : birth ≤ n+1 := early
        omega⟩
      have selected : visibleBack raw bounded laws C start blocks accepted (n+1) ⟨⟨birth,root⟩, early⟩ =
          Sum.inl (visibleBack raw bounded laws C start blocks accepted n before) :=
        dite_eq_right equal
      rw [selected]
      exact congrArg ((Catalogue).includeRoot (Nat.le_succ n)) (visibleRoot_back n before)

def globalRoot (n : Nat) (root : Root(n)) : (Catalogue).signature.Constructor :=
  (visibleRoot raw bounded laws C start blocks accepted n root).val

theorem old_globalRoot (n : Nat) (root : Root(n)) :
    globalRoot raw bounded laws C start blocks accepted (n+1) (Sum.inl root) =
      globalRoot raw bounded laws C start blocks accepted n root := rfl

theorem from_birth (n : Nat) (root : Birth n) :
    globalRoot raw bounded laws C start blocks accepted n (atBirth raw bounded laws C start blocks accepted n root) =
      ⟨n,root⟩ := by
  cases n <;> rfl


set_option hygiene false in
local notation "VisibleAt(" depth ")" => (Catalogue).signatureAt depth
set_option hygiene false in
local notation "RootMap(" depth ")" => visibleRoot raw bounded laws C start blocks accepted depth

def visibleContext (n : Nat) {arity : Arity J} (context : Context (Stage(n)).signature arity) :
    Context (VisibleAt(n)) arity :=
  OperationReindex.context (VisibleAt(n)) (RootMap(n))
    (cast (congrArg (fun signature => Context signature arity)
      (signature_exact raw bounded laws C start blocks accepted n).symm) context)

def visibleEquation (n : Nat) {i d} (equation : Signature.Equation (Stage(n)).signature i d) :
    Signature.Equation (VisibleAt(n)) i d :=
  OperationReindex.equation (VisibleAt(n)) (RootMap(n))
    (cast (congrArg (fun signature => Signature.Equation signature i d)
      (signature_exact raw bounded laws C start blocks accepted n).symm) equation)

def visibleCell (n : Nat) {e : Nat} (cell : (op : (Stage(n)).signature.Operation) × IdentityConstructor (Stage(n)).signature op e) :
    (op : (VisibleAt(n)).Operation) × IdentityConstructor (VisibleAt(n)) op e :=
  OperationReindex.cellData (VisibleAt(n)) (RootMap(n))
    (cast (congrArg (fun sig : Signature J => (op : sig.Operation) × IdentityConstructor sig op e)
      (signature_exact raw bounded laws C start blocks accepted n).symm) cell)

/-- Obtain the actual compiled operation at the birth of this root.
    The external instance is reused literally. -/
def bornOperation (operation : (Catalogue).signature.Operation) :
    (Stage(operation.1.1)).signature.Operation :=
  ⟨atBirth raw bounded laws C start blocks accepted operation.1.1 operation.1.2, operation.2⟩

private def compiledCell (n : Nat) (name : (Stage(n)).written.Identity) :=
  visibleCell raw bounded laws C start blocks accepted n
    ⟨(Stage(n)).written.cell name, (Stage(n)).written.identity name⟩

/-- Read the exact ordinary clause occurrence at a finite prefix.
    Earlier clauses can appear again at a later prefix; this
    presentation retains each occurrence under its prefix address. -/
def rulesAt (n : Nat) : OrderedUnion.Rules (VisibleAt(n)) where
  IndexLaw := (Stage(n)).written.IndexLaw
  index name := visibleEquation raw bounded laws C start blocks accepted n ((Stage(n)).written.indexEquation name)
  Cell := (Stage(n)).written.Identity
  cell name := (compiledCell raw bounded laws C start blocks accepted n name).1
  dimension := (Stage(n)).written.dimension
  path name := (compiledCell raw bounded laws C start blocks accepted n name).2

/-- The canonical union uses each constructor's actual first domain
    and the complete checked observations from all finite reads. -/
def written : OrderedUnion.Written.{m,0} (Catalogue) where
  domains op := visibleContext raw bounded laws C start blocks accepted op.1.1
    ((Stage(op.1.1)).written.domains.context (bornOperation raw bounded laws C start blocks accepted op))
  introduced := rulesAt raw bounded laws C start blocks accepted

set_option hygiene false in
local notation "Whole" => written raw bounded laws C start blocks accepted

theorem union_index_exact (n : Nat) {i d} (name : (Stage(n)).written.IndexLaw i d) :
    (Whole).union.indexEquation ⟨n,name⟩ =
      OperationReindex.equation (Catalogue).signature (fun root : (Catalogue).Visible n => root.val)
        (visibleEquation raw bounded laws C start blocks accepted n ((Stage(n)).written.indexEquation name)) :=
  rfl

theorem union_cell_exact (n : Nat) (name : (Stage(n)).written.Identity) :
    (⟨(Whole).union.cell ⟨n,name⟩, (Whole).union.identity ⟨n,name⟩⟩ :
      (op : (Catalogue).signature.Operation) × IdentityConstructor (Catalogue).signature op
        ((Stage(n)).written.dimension name)) =
      OperationReindex.cellData (Catalogue).signature (fun root : (Catalogue).Visible n => root.val)
        (compiledCell raw bounded laws C start blocks accepted n name) :=
  rfl

/-- Every global indexed or signed equation comes from a finite
    prefix, with its literal ordered-union observation. -/
theorem union_finite_support {i d} (rule : (Whole).union.Law i d) :
    ∃ n, ∃ earlier : ((Whole).presentationAt n).Law i d,
      (Whole).union.equation rule =
        OperationReindex.equation (Catalogue).signature (fun root : (Catalogue).Visible n => root.val)
          ((Whole).presentationAt n |>.equation earlier) :=
  (Whole).law_from_prefix rule


/-- Observe the clauses from this one actual checked compilation in
    its visible signature, with the canonical union's domain policy. -/
abbrev observedAt (n : Nat) : Presentation (VisibleAt(n)) :=
  localRules (Whole) n

set_option hygiene false in
local notation "Observed(" depth ")" => observedAt raw bounded laws C start blocks accepted depth

section Rows

open ConstructorCharts ScheduledTarget

variable {X Y : Diagram.{m,m,m} J}

/-- Repeated prefix occurrences impose exactly the same condition
    as computing every actual reindexed finite observation. -/
theorem rows_compute_iff (rows : (Catalogue).UnionRows C Y) :
    (Whole).union.RowsCompute rows ↔
      ∀ n, (Observed(n)).RowsCompute (OrderedUnion.Catalogue.restrict n rows) :=
  computes_by_occurrence (Whole) rows

/-- The remaining compatibility test is local to the actual observed
    laws, with the domains assigned by their first appearances. -/
def BirthTyping : Prop :=
  ∀ n, ConsequentLaws.Typed (C := C) (Observed(n))

theorem cumulative_typing (typed : BirthTyping raw bounded laws C start blocks accepted) :
    ∀ n, ConsequentLaws.Typed (C := C) ((Whole).presentationAt n) :=
  typed_by_occurrence (Whole) typed

variable (seed : (Catalogue).AtRows C 0 X)

theorem canonical_compiles (typed : BirthTyping raw bounded laws C start blocks accepted) :
    ∀ n, (Observed(n)).RowsCompute
      (OrderedUnion.Catalogue.restrict n (OrderedUnion.rows (Whole) seed)) :=
  (rows_compute_iff raw bounded laws C start blocks accepted _).mp
    (OrderedUnion.computes (Whole) seed (cumulative_typing raw bounded laws C start blocks accepted typed))

/-- Strict relative initiality of the actual union, under exactly the
    stated local compatibility of its born domains with the laws. -/
theorem free_initial (typed : BirthTyping raw bounded laws C start blocks accepted)
    (target : (Catalogue).UnionRows C Y)
    (full : FullTarget target ((Whole).unionDomains.templates C))
    (allLaws : ∀ n, (Observed(n)).RowsCompute (OrderedUnion.Catalogue.restrict n target))
    (base : DiagramMap X Y)
    (original : DemandInterpretation.Map seed (OrderedUnion.Catalogue.restrict 0 target) base) :
    ∃ lift : DiagramMap (OrderedUnion.Free (Whole) seed) Y,
      Nonempty (DemandInterpretation.Map (OrderedUnion.rows (Whole) seed) target lift) ∧
      composeMap (OrderedUnion.unit (Whole) seed) lift = base ∧
      ∀ other, DemandInterpretation.Map (OrderedUnion.rows (Whole) seed) target other →
        composeMap (OrderedUnion.unit (Whole) seed) other = base → other = lift :=
  OrderedUnion.initial (Whole) seed (cumulative_typing raw bounded laws C start blocks accepted typed)
    target full ((rows_compute_iff raw bounded laws C start blocks accepted target).mpr allLaws) base original

end Rows

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains.PrintedPrefixLimits.PrintedUnion
