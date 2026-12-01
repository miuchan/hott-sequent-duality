import CubicalSignatureOperationReindexTyping
import CubicalSignatureOrderedPrefixFamilies
import CubicalSignaturePointwiseAppend

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open Signature LedgerIteration ConstructorCharts
open ProfileCompiler (Table)
open ProfileCompiler.Independent
open ProfileCompiler.Independent.AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

namespace OrderedUnion.Written

variable {Index : Type m} [StageOrder Index] {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {C : DiagramChain.{m,m,m,m} S J} {catalogue : Catalogue.{m,m} Index J} (written : Written.{m,m} catalogue)

/-- Keep the laws introduced at this prefix in their local signature,
    with the actual cumulative dependent domains. -/
def introducedAt (n : Index) : Presentation (Catalogue.signatureAt.{m,m} catalogue n) where
  domains := written.prefixDomains n
  IndexLaw := (written.introduced n).IndexLaw
  indexEquation := (written.introduced n).index
  Identity := (written.introduced n).Cell
  cell := (written.introduced n).cell
  dimension := (written.introduced n).dimension
  identity := (written.introduced n).path

/-- Exact dependent-domain translation preserves typing for all earlier
    declared index equations and both boundaries of every earlier cell. -/
theorem typed_from_introduced
    (typedAtBirth : ∀ n, ConsequentLaws.Typed (C := C) (written.introducedAt n)) :
    ∀ n, ConsequentLaws.Typed (C := C) (written.presentationAt n) := by
  intro n i d law
  cases law with
  | index address =>
    let earlier := written.introducedAt address.1.val
    let old : earlier.Law i d := .index address.2
    exact OperationReindex.licensed_equation (Catalogue.signatureAt.{m,m} catalogue n) (catalogue.includeRoot address.1.property)
      earlier.domains (written.prefixDomains n) (written.domains_along address.1.property) (earlier.equation old)
      (typedAtBirth address.1.val old)
  | endpoint address side =>
    let birth := address.1.val
    let earlier := written.introducedAt birth
    let old := @Presentation.Law.endpoint J (Catalogue.signatureAt.{m,m} catalogue birth) earlier address.2 side
    have checked := typedAtBirth birth old
    exact OperationReindex.licensed_equation (Catalogue.signatureAt.{m,m} catalogue n)
      (catalogue.includeRoot address.1.property) earlier.domains (written.prefixDomains n)
      (written.domains_along address.1.property) (earlier.equation old) checked

end OrderedUnion.Written

namespace OrderedRawBlocks

variable {Index : Type m} [order : OrderedUnion.StageOrder Index] {J : SortCategory.{m,m}}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {solver : Assembly.{m}}

open OrderedUnion
open FiniteAppendTower (Stage)

set_option hygiene false in
local notation "Block" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq solver

variable (blocks : Index → Block)

/-- The ordered catalogue uses each compiler's actual declarations.
    Each block has an independent namespace and arbitrary small slots. -/
def catalogue : OrderedUnion.Catalogue.{m,m} Index J where
  Root n := (blocks n).signature.Constructor
  declare n root := (blocks n).signature.declare root

def atBirthRoot (n : Index) (root : (blocks n).signature.Constructor) : Catalogue.Visible.{m,m} (catalogue blocks) n :=
  ⟨⟨n, root⟩, StageOrder.refl n⟩

theorem local_signature (n : Index) :
    OperationReindex.indexed (Catalogue.signatureAt.{m,m} (catalogue blocks) n) (atBirthRoot blocks n) = (blocks n).signature :=
  rfl

/-- Prefix inclusion is built from the actual decoded domains and rule
    clauses of the accepted compiler certificates. -/
def written : Written.{m,m} (catalogue blocks) where
  domains := fun ⟨⟨n, root⟩, argument⟩ =>
    OperationReindex.context (Catalogue.signatureAt.{m,m} (catalogue blocks) n) (atBirthRoot blocks n)
      ((blocks n).written.domains.context ⟨root, argument⟩)
  introduced n := {
    IndexLaw := (blocks n).written.IndexLaw
    index := fun law => OperationReindex.equation (Catalogue.signatureAt.{m,m} (catalogue blocks) n) (atBirthRoot blocks n)
      ((blocks n).written.indexEquation law)
    Cell := (blocks n).written.Identity
    cell := fun law => OperationReindex.operation (Catalogue.signatureAt.{m,m} (catalogue blocks) n)
      (atBirthRoot blocks n) ((blocks n).written.cell law)
    dimension := (blocks n).written.dimension
    path := fun law => ⟨((blocks n).written.identity law).dimension,
      fun side => OperationReindex.code (Catalogue.signatureAt.{m,m} (catalogue blocks) n) (atBirthRoot blocks n)
        (((blocks n).written.identity law).endpoint side)⟩
  }

theorem domain_at_birth (n : Index) (op : (blocks n).signature.Operation) :
    ((written blocks).prefixDomains n).context
      (OperationReindex.operation (Catalogue.signatureAt.{m,m} (catalogue blocks) n) (atBirthRoot blocks n) op) =
    OperationReindex.context (Catalogue.signatureAt.{m,m} (catalogue blocks) n) (atBirthRoot blocks n)
      ((blocks n).written.domains.context op) := by
  change OperationReindex.context (Catalogue.signatureAt.{m,m} (catalogue blocks) n) id _ = _
  exact OperationReindex.context_id _ _

theorem introduced_typed (n : Index) : ConsequentLaws.Typed (C := C) ((written blocks).introducedAt n) := by
  intro i d law
  cases law with
  | index name =>
    let old : (blocks n).written.Law i d := .index name
    have accepted := (blocks n).compiled.result.certificate.typed old
    exact OperationReindex.licensed_equation (Catalogue.signatureAt.{m,m} (catalogue blocks) n) (atBirthRoot blocks n)
      (blocks n).written.domains ((written blocks).prefixDomains n) (domain_at_birth blocks n)
      ((blocks n).written.equation old) accepted
  | endpoint name side =>
    let old := @Presentation.Law.endpoint J (blocks n).signature (blocks n).written name side
    have accepted := (blocks n).compiled.result.certificate.typed old
    exact OperationReindex.licensed_equation (Catalogue.signatureAt.{m,m} (catalogue blocks) n) (atBirthRoot blocks n)
      (blocks n).written.domains ((written blocks).prefixDomains n) (domain_at_birth blocks n)
      ((blocks n).written.equation old) accepted

/-- Every prefix typing judgment is obtained from the actual accepted
    raw blocks. No candidate cumulative presentation is an input. -/
theorem typed (n : Index) : ConsequentLaws.Typed (C := C) ((written blocks).presentationAt n) :=
  (written blocks).typed_from_introduced (introduced_typed blocks) n

abbrev signatureAt (n : Index) := Catalogue.signatureAt.{m,m} (catalogue blocks) n

theorem domain_in_prefix {birth n : Index} (before : birth ≤ n) (op : (blocks birth).signature.Operation) :
    ((written blocks).prefixDomains n).context ((catalogue blocks).includeOperation before
      (OperationReindex.operation (signatureAt blocks birth) (atBirthRoot blocks birth) op)) =
    OperationReindex.context (signatureAt blocks n) ((catalogue blocks).includeRoot before)
      (OperationReindex.context (signatureAt blocks birth) (atBirthRoot blocks birth)
        ((blocks birth).written.domains.context op)) :=
  ((written blocks).domains_along before _).trans
    (congrArg (OperationReindex.context (signatureAt blocks n) ((catalogue blocks).includeRoot before))
      (domain_at_birth blocks birth op))

/-- Addresses in the actual compiled source select precisely their
    corresponding cumulative law, including both endpoints. -/
def lawAt {birth n : Index} (before : birth ≤ n) {i d} (law : (blocks birth).written.Law i d) :
    ((written blocks).presentationAt n).Law i d := by
  cases law with
  | index name => exact .index ⟨⟨birth, before⟩, name⟩
  | endpoint name side =>
    exact @Presentation.Law.endpoint J (signatureAt blocks n) ((written blocks).presentationAt n)
      ⟨⟨birth, before⟩, name⟩ side

theorem equation_at {birth n : Index} (before : birth ≤ n) {i d} (law : (blocks birth).written.Law i d) :
    ((written blocks).presentationAt n).equation (lawAt blocks before law) =
    OperationReindex.equation (signatureAt blocks n) ((catalogue blocks).includeRoot before)
      (OperationReindex.equation (signatureAt blocks birth) (atBirthRoot blocks birth)
        ((blocks birth).written.equation law)) := by
  cases law <;> rfl

/-- The original accepted raw equation or endpoint still reads to the
    actual right-hand side in the enlarged prefix. The name translation
    retains each selected external instance and every actual slot. -/
theorem original_reads_at {birth n : Index} (before : birth ≤ n) {i d} (law : (blocks birth).written.Law i d) :
    let renamed := OperationReindex.rawTerm (signatureAt blocks n) ((catalogue blocks).includeRoot before)
      (OperationReindex.rawTerm (signatureAt blocks birth) (atBirthRoot blocks birth)
        ((blocks birth).compiled.result.certificate.original law))
    let expanded := OperationReindex.equation (signatureAt blocks n) ((catalogue blocks).includeRoot before)
      (OperationReindex.equation (signatureAt blocks birth) (atBirthRoot blocks birth)
        ((blocks birth).written.equation law))
    renamed.Reads expanded.result :=
  OperationReindex.raw_reads (signatureAt blocks n) ((catalogue blocks).includeRoot before)
    (OperationReindex.raw_reads (signatureAt blocks birth) (atBirthRoot blocks birth)
      ((blocks birth).compiled.result.certificate.reads_original law))

variable {X : Diagram.{m,m,m} J}

/-- Choose literal assigned rows separately for each block visible at an
    initial prefix. Gluing does not introduce any new row or input. -/
def assignedRows (n : Index) (original : ∀ start : {b : Index // b ≤ n}, (blocks start.val).Rows X) :
    Catalogue.AtRows.{m,m} (catalogue blocks) C n X where
  Row op := (original ⟨op.1.val.1, op.1.property⟩).Row ⟨op.1.val.2, op.2⟩
  input row place := (original _).input row place
  output row := (original _).output row

theorem assignedRows_exact {n : Index} (original : ∀ start : {b : Index // b ≤ n}, (blocks start.val).Rows X)
    (start : {b : Index // b ≤ n}) :
    OperationReindex.records (signatureAt blocks n) (fun root => ⟨⟨start.val, root⟩, start.property⟩)
      (assignedRows blocks n original) = original start := by
  cases start
  rfl

section Semantics

variable [SeedCut Index]
  (original : Catalogue.AtRows.{m,m} (catalogue blocks) C (StageOrder.initial : Index) X)

noncomputable abbrev canonical :=
  PrefixFamilies.canonical.{m,m} (written blocks) original (typed blocks)

theorem initial_prefix_family (target : PrefixFamilies.Family (written blocks) original) :
    ∃ map : PrefixFamilies.Family.Hom (canonical blocks original) target, ∀ other, other = map :=
  PrefixFamilies.hom_unique (written blocks) original (typed blocks) target

theorem compiled_prefix_computes {birth n : Index} (before : birth ≤ n) {i d}
    (law : (blocks birth).written.Law i d) :
    PresentationEquivalence.Observation.Computes ((canonical blocks original).model n).rows
      (((written blocks).presentationAt n).equation (lawAt blocks before law)) :=
  (canonical blocks original).computes n (lawAt blocks before law)

variable {last : Index} (chain : FiniteSequential.Chain (StageOrder.initial : Index) last)

noncomputable abbrev finiteUnion :=
  PrefixFamilies.FiniteChain.model.{m,m} (written blocks) original (typed blocks) chain

omit [SeedCut Index] in
theorem finite_union_initial : (finiteUnion blocks original chain).Initial :=
  FiniteSequential.Chain.union_initial (written blocks) ⟨X, original⟩ (typed blocks) chain

end Semantics

namespace Pointwise

/-- Independent written blocks with pointwise name/scope readings and
    their declared local guard conditions. -/
structure Source where
  Root : Type m
  Label : Type m
  table : Table SortLabel VarLabel Token Root Label
  body : Body (J := J) table
  policy : ∀ header : Table.Checked sorts table,
    DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C
  reads : PointwiseCompiler.Evidence body policy

variable (source : Source (Token := Token) (VarLabel := VarLabel) (C := C) (sorts := sorts))

noncomputable def compile : Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical :=
  PointwiseAppend.initial source.body source.policy source.reads

theorem replays :
    ProfileCompiler.Independent.check source.body sortEq Assembly.classical source.policy = some (compile (sortEq := sortEq) source).compiled :=
  PointwiseAppend.initial_replays source.body source.policy source.reads

variable (sources : Index → Source (Token := Token) (VarLabel := VarLabel) (C := C) (sorts := sorts))

noncomputable abbrev accept (n : Index) := compile (sortEq := sortEq) (sources n)

set_option hygiene false in
local notation "Accepted" => accept (sortEq := sortEq) sources

variable [SeedCut Index]

set_option hygiene false in
local notation "Initial" => (StageOrder.initial : Index)

variable (seed : ∀ start : {b : Index // b ≤ Initial}, (Accepted start.val).Rows X)

set_option hygiene false in
local notation "SeedRows" => assignedRows Accepted Initial seed

/-- The prefix family is obtained from the actual raw compiler outputs
    and the actual initial block assignments. -/
noncomputable abbrev initialFamily := canonical Accepted SeedRows

theorem initial_family (target : PrefixFamilies.Family (written Accepted) SeedRows) :
    ∃ map : PrefixFamilies.Family.Hom (initialFamily (sortEq := sortEq) sources seed) target, ∀ other, other = map :=
  initial_prefix_family Accepted SeedRows target

/-- Every law of the independently written raw input is computed in each
    prefix where its block is visible, with its exact compiled observation. -/
theorem computes_original {birth n : Index} (before : birth ≤ n) {i d}
    (law : (Accepted birth).written.Law i d) :
    PresentationEquivalence.Observation.Computes
      ((initialFamily (sortEq := sortEq) sources seed).model n).rows
      (((written Accepted).presentationAt n).equation (lawAt Accepted before law)) :=
  compiled_prefix_computes Accepted SeedRows before law

/-- Any finite execution starting from those raw inputs gives the
    canonical strict cocone over the completed prefixes. -/
theorem finite_cocone {last : Index} (chain : FiniteSequential.Chain Initial last)
    (target : FiniteSequential.UnionModel (written Accepted) ⟨X, SeedRows⟩)
    (cocone : PrefixFamilies.Family.Hom (initialFamily (sortEq := sortEq) sources seed)
      (PrefixFamilies.constantTarget (written Accepted) SeedRows target)) :
    ∃ lift : PrefixFamilies.UnionHom (written Accepted) SeedRows (finiteUnion Accepted SeedRows chain) target,
      (PrefixFamilies.FiniteChain.prefixCocone (written Accepted) SeedRows (typed Accepted) chain).comp
        (PrefixFamilies.restrictHom (written Accepted) SeedRows lift) = cocone ∧
      ∀ other : PrefixFamilies.UnionHom (written Accepted) SeedRows (finiteUnion Accepted SeedRows chain) target,
        other = lift :=
  PrefixFamilies.FiniteChain.prefixCocone_initial (written Accepted) SeedRows (typed Accepted) chain target cocone

end Pointwise

end OrderedRawBlocks

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
