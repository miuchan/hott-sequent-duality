import CubicalSignaturePrintedUnion

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains.PrintedPrefixLimits.PrintedUnionTyping

open Signature LedgerIteration
open AppendConstruction FiniteRawScope

universe m

section Reindex

variable {K : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {C : DiagramChain.{m,m,m,m} S K} {target : Signature K} {A : Type m}
  {declarations : A → Declaration K} (into : A → target.Constructor)

set_option hygiene false in
local notation "Old" => Signature.mk A declarations

/-- Exact equality of every context in the named fragment, with the
    actual source signatures identified by their typed declarations. -/
def DomainFlow (source : Presentation (Old)) (newDomains : Signature.Domains target) : Prop :=
  ∃ same : OperationReindex.indexed target into = (Old),
    ∀ op : (OperationReindex.indexed target into).Operation,
      newDomains.context (OperationReindex.operation target into op) =
        OperationReindex.context target into
          ((cast (congrArg Presentation same.symm) source).domains.context op)

private def moveEquation (same : OperationReindex.indexed target into = (Old)) {i d}
    (source : Signature.Equation (Old) i d) : Signature.Equation target i d :=
  OperationReindex.equation target into (cast (congrArg (fun sig => Signature.Equation sig i d) same.symm) source)

private def moveCell (same : OperationReindex.indexed target into = (Old)) {d}
    (source : (op : (Old).Operation) × IdentityConstructor (Old) op d) :
    (op : target.Operation) × IdentityConstructor target op d :=
  OperationReindex.cellData target into
    (cast (congrArg (fun sig : Signature K => (op : sig.Operation) × IdentityConstructor sig op d) same.symm) source)

/-- Rename the actual indexed and cell laws to a common signature.
    The selected domain table is kept explicit for the typing proof. -/
def observed (same : OperationReindex.indexed target into = (Old))
    (source : Presentation (Old)) (newDomains : Signature.Domains target) : Presentation target where
  domains := newDomains
  IndexLaw := source.IndexLaw
  indexEquation name := moveEquation into same (source.indexEquation name)
  Identity := source.Identity
  cell name := (moveCell into same ⟨source.cell name, source.identity name⟩).1
  dimension := source.dimension
  identity name := (moveCell into same ⟨source.cell name, source.identity name⟩).2

theorem observed_typed (same : OperationReindex.indexed target into = (Old))
    (source : Presentation (Old)) (newDomains : Signature.Domains target)
    (typed : ConsequentLaws.Typed (C := C) source) (flows : DomainFlow into source newDomains) :
    ConsequentLaws.Typed (C := C) (observed into same source newDomains) := by
  rcases flows with ⟨agree, flows⟩
  have names : (fun label : A => target.declare (into label)) = declarations := by
    change Signature.mk A (fun label => target.declare (into label)) = Signature.mk A declarations at same
    injection same
  subst declarations
  have aligned : ∀ op : (OperationReindex.indexed target into).Operation,
      newDomains.context (OperationReindex.operation target into op) =
        OperationReindex.context target into (source.domains.context op) := flows
  intro i d law
  cases law with
  | index name =>
    exact OperationReindex.licensed_equation target into source.domains newDomains aligned
      (source.indexEquation name) (typed (.index name))
  | endpoint name side =>
    let earlier := Presentation.Law.endpoint (written := source) name side
    exact OperationReindex.licensed_equation target into source.domains newDomains aligned
      (source.equation earlier) (typed earlier)


private theorem declare_eq (same : OperationReindex.indexed target into = (Old)) :
    (fun label => target.declare (into label)) = declarations := by
  change Signature.mk A (fun label => target.declare (into label)) = Signature.mk A declarations at same
  injection same

def movedContext (same : OperationReindex.indexed target into = (Old)) {arity}
    (ctx : Context (Old) arity) : Context target arity :=
  OperationReindex.context target into
    (cast (congrArg (fun sig => Context sig arity) same.symm) ctx)

def movedOperation (same : OperationReindex.indexed target into = (Old))
    (op : (Old).Operation) : target.Operation :=
  OperationReindex.operation target into (cast (congrArg Signature.Operation same.symm) op)

theorem flow_at (same : OperationReindex.indexed target into = (Old))
    {source : Presentation (Old)} {newDomains : Signature.Domains target}
    (flow : DomainFlow into source newDomains) (op : (Old).Operation) :
    HEq (newDomains.context (movedOperation into same op)) (movedContext into same (source.domains.context op)) := by
  rcases flow with ⟨agree, flow⟩
  have sameDecl := declare_eq into same
  subst declarations
  exact heq_of_eq (flow op)

theorem flow_of_at (same : OperationReindex.indexed target into = (Old))
    {source : Presentation (Old)} {newDomains : Signature.Domains target}
    (atOp : ∀ op : (Old).Operation,
      HEq (newDomains.context (movedOperation into same op)) (movedContext into same (source.domains.context op))) :
    DomainFlow into source newDomains := by
  refine ⟨same, ?_⟩
  have sameDecl := declare_eq into same
  subst declarations
  exact fun op => eq_of_heq (atOp op)


theorem movedOperation_pair (same : OperationReindex.indexed target into = (Old))
    (root : A) (instanceName : (declarations root).Instance) :
    movedOperation into same ⟨root,instanceName⟩ =
      ⟨into root, cast (congrArg Declaration.Instance (congrFun (declare_eq into same) root).symm) instanceName⟩ := by
  have aligned := declare_eq into same
  subst declarations
  rfl

theorem movedOperation_head (same : OperationReindex.indexed target into = (Old)) (op : (Old).Operation) :
    target.head (movedOperation into same op) = (Old).head op := by
  have aligned := declare_eq into same
  subst declarations
  rfl

theorem movedOperation_hits (same : OperationReindex.indexed target into = (Old))
    (root : A) (instanceName : (target.declare (into root)).Instance) :
    ∃ before : (Old).Operation, movedOperation into same before = ⟨into root,instanceName⟩ := by
  have aligned := declare_eq into same
  subst declarations
  exact ⟨⟨root,instanceName⟩,rfl⟩

end Reindex

section Composition

variable {K : SortCategory.{m,m}} {A B : Type m} {target : Signature K}
  {oldDecl : A → Declaration K} {midDecl : B → Declaration K}
  (outer : B → target.Constructor) (inner : A → B)
  (outEq : OperationReindex.indexed target outer = Signature.mk B midDecl)
  (inEq : OperationReindex.indexed (Signature.mk B midDecl) inner = Signature.mk A oldDecl)
  (bothEq : OperationReindex.indexed target (outer ∘ inner) = Signature.mk A oldDecl)

theorem movedContext_compose {arity} (ctx : Context (Signature.mk A oldDecl) arity) :
    movedContext outer outEq (movedContext inner inEq ctx) =
      movedContext (outer ∘ inner) bothEq ctx := by
  have same := declare_eq outer outEq
  subst midDecl
  exact OperationReindex.context_compose target outer inner _

theorem movedOperation_compose (op : (Signature.mk A oldDecl).Operation) :
    movedOperation outer outEq (movedOperation inner inEq op) =
      movedOperation (outer ∘ inner) bothEq op := by
  have same := declare_eq outer outEq
  subst midDecl
  rfl

end Composition

section Rename

variable {K : SortCategory.{m,m}} {A : Type m} {target : Signature K}
  {decl : A → Declaration K} {first next : A → target.Constructor}

theorem movedContext_congr (identical : first = next)
    (selected : OperationReindex.indexed target first = Signature.mk A decl)
    (alternate : OperationReindex.indexed target next = Signature.mk A decl)
    {arity} (ctx : Context (Signature.mk A decl) arity) :
    movedContext first selected ctx = movedContext next alternate ctx := by
  cases identical
  rfl

theorem movedOperation_congr (identical : first = next)
    (selected : OperationReindex.indexed target first = Signature.mk A decl)
    (alternate : OperationReindex.indexed target next = Signature.mk A decl)
    (op : (Signature.mk A decl).Operation) :
    movedOperation first selected op = movedOperation next alternate op := by
  cases identical
  rfl

theorem movedContext_dep {first next : Arity K}
    (into : A → target.Constructor) (same : OperationReindex.indexed target into = Signature.mk A decl)
    {ctx : Context (Signature.mk A decl) first} {other : Context (Signature.mk A decl) next}
    (profiles : first = next) (equal : HEq ctx other) :
    HEq (movedContext into same ctx) (movedContext into same other) := by
  cases profiles
  exact heq_of_eq (congrArg (movedContext into same) (eq_of_heq equal))

end Rename


section CheckedAppend

open DeclarativeRaw.Named (Names)

variable {K : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {C : DiagramChain.{m,m,m,m} S K} {Label Var Token : Type m}
  {sorts : Names Label K.Obj} {decideSort : DecidableEq K.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := Var) (Token := Token) C sorts decideSort}
  {New NewLabel : Type m} {new : ProfileCompiler.Table Label Var Token New NewLabel}
  {added : Additions (J := K) earlier.table new}

/-- The actual finite accepted package retains every old compiled
    domain. No separately chosen semantic step or header is assumed. -/
theorem finite_domain_flow (compiled : RelativeCompilation.Accepted (earlier := earlier) added) :
    DomainFlow (Sum.inl : earlier.signature.Constructor → (RelativeCompilation.Accepted.stage compiled).signature.Constructor)
      earlier.written (RelativeCompilation.Accepted.stage compiled).written.domains := by
  let step := RelativeCompilation.Accepted.step compiled
  have view : DomainFlow (Sum.inl : earlier.signature.Constructor → step.next.signature.Constructor)
      earlier.written step.next.written.domains :=
    ⟨rfl, step.retained_context⟩
  let family (reading : RelativeCompilation.Accepted (earlier := earlier) added) : Prop :=
    DomainFlow (Sum.inl : earlier.signature.Constructor → (RelativeCompilation.Accepted.stage reading).signature.Constructor)
      earlier.written (RelativeCompilation.Accepted.stage reading).written.domains
  exact Eq.mp (congrArg family (RelativeCompilation.Accepted.step_compiled compiled)) view

end CheckedAppend



section EmptyGuards

variable {K : SortCategory.{m,m}} {T : DirectedStages.{m}} {chain : DiagramChain.{m,m,m,m} T K}
  {sig : Signature K} (domains : Signature.Domains sig)
  (empty : ∀ op : sig.Operation, (domains.context op).Guard → False)
  {scope : DemandScope.{m,m,m} K} (proofs : DemandTest (sig.profile chain) scope → Prop)

include empty in
private theorem unguarded_code {i d} (code : Code sig scope i d) :
    code.Licensed domains chain proofs := by
  induction code with
  | var name => exact .var name
  | restrict face _ ih => exact .restrict face ih
  | project arrow _ ih => exact .project arrow ih
  | apply op args ih =>
    exact .apply op args ih (fun guard => (empty op guard).elim)

end EmptyGuards

section GuardRead

variable {K : SortCategory.{m,m}} {A : Type m} {target : Signature K}
  {decl : A → Declaration K} (into : A → target.Constructor)

private def originalGuard (same : OperationReindex.indexed target into = Signature.mk A decl)
    {arity} (ctx : Context (Signature.mk A decl) arity)
    (guard : (movedContext into same ctx).Guard) : ctx.Guard := by
  have names := declare_eq into same
  subst decl
  exact OperationReindex.oldGuard target into ctx guard

end GuardRead

section Published

open PrintedUnion (RootAt Born atBirth catalogue realized signature_exact visibleRoot visibleContext written observedAt BirthTyping)
open OrdinalRawCompiler (Position)

variable {Label Var Token Initial Fresh : Type m} {S : DirectedStages.{m}}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Initial] [DecidableEq Fresh]
  (raw : NumericSortCompiler.Table Label) (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws)
  (C : DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws))
  (start : State (Var := Var) (Token := Token) raw bounded laws C Initial)
  (blocks : ∀ n, Block Label Var Token Initial Fresh n)
  (accepted : ∀ n, (execute raw bounded laws C start blocks n).isSome)

set_option hygiene false in
local notation "Stage(" n ")" => stageAt (Initial := Initial) (Fresh := Fresh) raw bounded laws C
  (realized raw bounded laws C start blocks accepted n).val.state
set_option hygiene false in
local notation "Book" => catalogue raw bounded laws C start blocks accepted
set_option hygiene false in
local notation "Visible(" n ")" => (Book).signatureAt n
set_option hygiene false in
local notation "Names(" n ")" => visibleRoot raw bounded laws C start blocks accepted n
set_option hygiene false in
local notation "Equal(" n ")" => signature_exact raw bounded laws C start blocks accepted n
set_option hygiene false in
local notation "Earlier(" n ")" => (Sum.inl : (Stage(n)).signature.Constructor → (Stage(n+1)).signature.Constructor)

/-- The actual successor of the printed recursion inherits its
    source context through the genuine accepted relative certificate. -/
theorem successor_flow (n : Nat) :
    DomainFlow (Earlier(n)) (Stage(n)).written (Stage(n+1)).written.domains := by
  letI := namesEq (Initial := Initial) (Fresh := Fresh) n
  letI := namesEq (Initial := Initial) (Fresh := Fresh) (n+1)
  exact finite_domain_flow (earlier := (Stage(n)))
    (realized raw bounded laws C start blocks accepted (n+1)).val.state.compiled

set_option hygiene false in
local notation "Grow(" n ")" => (Book).includeRoot (Nat.le_succ n)

private theorem successor_map (n : Nat) : (Names(n+1)) ∘ (Earlier(n)) = (Grow(n)) ∘ (Names(n)) :=
  rfl

theorem successor_visibleOperation (n : Nat)
    (same : OperationReindex.indexed (Stage(n+1)).signature (Earlier(n)) = (Stage(n)).signature)
    (op : (Stage(n)).signature.Operation) :
    movedOperation (Names(n+1)) (Equal(n+1)) (movedOperation (Earlier(n)) same op) =
      (Book).includeOperation (Nat.le_succ n) (movedOperation (Names(n)) (Equal(n)) op) := by
  have a : OperationReindex.indexed (Visible(n+1)) ((Names(n+1)) ∘ (Earlier(n))) = (Stage(n)).signature :=
    Equal(n)
  have b : OperationReindex.indexed (Visible(n+1)) ((Grow(n)) ∘ (Names(n))) = (Stage(n)).signature :=
    Equal(n)
  have left := movedOperation_compose (target := (Visible(n+1)))
    (oldDecl := (Stage(n)).signature.declare) (midDecl := (Stage(n+1)).signature.declare)
    (Names(n+1)) (Earlier(n)) (Equal(n+1)) same a op
  have right := movedOperation_compose (target := (Visible(n+1)))
    (oldDecl := (Stage(n)).signature.declare) (midDecl := (Visible(n)).declare)
    (Grow(n)) (Names(n)) (rfl :
    OperationReindex.indexed (Visible(n+1)) (Grow(n)) = Visible(n)) (Equal(n)) b op
  exact left.trans ((movedOperation_congr (successor_map raw bounded laws C start blocks accepted n) a b op).trans right.symm)

theorem successor_visibleContext (n : Nat)
    (same : OperationReindex.indexed (Stage(n+1)).signature (Earlier(n)) = (Stage(n)).signature)
    {arity} (context : Context (Stage(n)).signature arity) :
    movedContext (Names(n+1)) (Equal(n+1)) (movedContext (Earlier(n)) same context) =
      OperationReindex.context (Visible(n+1)) (Grow(n)) (movedContext (Names(n)) (Equal(n)) context) := by
  have a : OperationReindex.indexed (Visible(n+1)) ((Names(n+1)) ∘ (Earlier(n))) = (Stage(n)).signature :=
    Equal(n)
  have b : OperationReindex.indexed (Visible(n+1)) ((Grow(n)) ∘ (Names(n))) = (Stage(n)).signature :=
    Equal(n)
  have left := movedContext_compose (target := (Visible(n+1)))
    (oldDecl := (Stage(n)).signature.declare) (midDecl := (Stage(n+1)).signature.declare)
    (Names(n+1)) (Earlier(n)) (Equal(n+1)) same a context
  have right := movedContext_compose (target := (Visible(n+1)))
    (oldDecl := (Stage(n)).signature.declare) (midDecl := (Visible(n)).declare)
    (Grow(n)) (Names(n)) (rfl :
    OperationReindex.indexed (Visible(n+1)) (Grow(n)) = Visible(n)) (Equal(n)) b context
  exact left.trans ((movedContext_congr (successor_map raw bounded laws C start blocks accepted n) a b context).trans right.symm)


set_option hygiene false in
local notation "Whole" => written raw bounded laws C start blocks accepted
set_option hygiene false in
local notation "Birth" => Born raw bounded laws C start blocks accepted
set_option hygiene false in
local notation "BornOp" => PrintedUnion.bornOperation raw bounded laws C start blocks accepted

set_option hygiene false in
local notation "ShowCtx(" n ")" => movedContext (target := (Visible(n)))
  (declarations := (Stage(n)).signature.declare) (Names(n)) (Equal(n))
set_option hygiene false in
local notation "ShowOp(" n ")" => movedOperation (target := (Visible(n)))
  (declarations := (Stage(n)).signature.declare) (Names(n)) (Equal(n))

theorem visible_birth_operation (op : (Book).signature.Operation) :
    ShowOp(op.1.1) (BornOp op) = (Book).atBirth op := by
  rcases op with ⟨⟨depth, position⟩, instanceName⟩
  have move := movedOperation_pair (target := Visible(depth)) (declarations := (Stage(depth)).signature.declare)
    (Names(depth)) (Equal(depth)) (atBirth raw bounded laws C start blocks accepted depth position) instanceName
  exact move.trans (by cases depth <;> rfl)

theorem born_domain (op : (Book).signature.Operation) :
    ((Whole).prefixDomains op.1.1).context ((Book).atBirth op) =
      ShowCtx(op.1.1) ((Stage(op.1.1)).written.domains.context (BornOp op)) := by
  let ctx := ShowCtx(op.1.1) ((Stage(op.1.1)).written.domains.context (BornOp op))
  have names : (Book).includeRoot (Nat.le_refl op.1.1) = id :=
    funext fun root => Subtype.ext rfl
  change OperationReindex.context (Visible(op.1.1)) ((Book).includeRoot (Nat.le_refl op.1.1)) ctx = ctx
  have read := movedContext_congr (target := Visible(op.1.1)) (decl := (Visible(op.1.1)).declare)
    names rfl rfl ctx
  exact read.trans (OperationReindex.context_id (Visible(op.1.1)) ctx)

theorem born_domains_align (op : (Book).signature.Operation) :
    HEq (((Whole).prefixDomains op.1.1).context (ShowOp(op.1.1) (BornOp op)))
      (ShowCtx(op.1.1) ((Stage(op.1.1)).written.domains.context (BornOp op))) := by
  rw [visible_birth_operation]
  exact heq_of_eq (born_domain raw bounded laws C start blocks accepted op)


/-- The only remaining comparison needed to transport general actual
    compiled law typing is equality of the born and actual contexts. -/
theorem birth_typing_of_domains
    (align : ∀ n (op : (Stage(n)).signature.Operation),
      HEq (((Whole).prefixDomains n).context (ShowOp(n) op))
        (ShowCtx(n) ((Stage(n)).written.domains.context op))) :
    BirthTyping raw bounded laws C start blocks accepted := by
  intro n i d law
  let source := (Stage(n)).written
  let target := (Whole).prefixDomains n
  have exact := flow_of_at (target := Visible(n)) (declarations := (Stage(n)).signature.declare) (Names(n)) (Equal(n))
    (source := source) (newDomains := target) (align n)
  exact observed_typed (target := Visible(n)) (declarations := (Stage(n)).signature.declare)
    (Names(n)) (Equal(n)) source target (Stage(n)).certificate.typed exact (i := i) (d := d) law

/-- When every actually introduced constructor domain has no guard,
    complete law typing of the union follows without any side
    condition about subsequent compiler scopes. -/
theorem birth_typing_unguarded
    (empty : ∀ point : (Book).signature.Operation,
      ((Stage(point.1.1)).written.domains.context (BornOp point)).Guard → False) :
    BirthTyping raw bounded laws C start blocks accepted := by
  intro n i d law
  let presentation := PrintedUnion.observedAt raw bounded laws C start blocks accepted n
  have visibleEmpty : ∀ op : (Visible(n)).Operation, (presentation.domains.context op).Guard → False := by
    intro op guard
    let root := (Book).intoUnion op
    let depth := root.1.1
    let ctx := (Stage(depth)).written.domains.context (BornOp root)
    let moved := ShowCtx(depth) ctx
    change (OperationReindex.context (Visible(n)) ((Book).includeRoot op.1.property) moved).Guard at guard
    exact empty root (originalGuard (target := Visible(depth)) (decl := (Stage(depth)).signature.declare)
      (Names(depth)) (Equal(depth)) ctx
      (OperationReindex.oldGuard (Visible(n)) ((Book).includeRoot op.1.property) moved guard))
  exact unguarded_code (chain := C) presentation.domains visibleEmpty _ (presentation.equation law).result

private theorem dependent_context {K : SortCategory.{m,m}} {sig : Signature K}
    (domains : Signature.Domains sig) {first next : sig.Operation} (same : first = next) :
    HEq (domains.context first) (domains.context next) := by
  cases same
  rfl

private def Aligned (n : Nat) (op : (Stage(n)).signature.Operation) : Prop :=
  HEq (((Whole).prefixDomains n).context (ShowOp(n) op))
    (ShowCtx(n) ((Stage(n)).written.domains.context op))

set_option hygiene false in
local notation "Matches(" depth ")" => Aligned raw bounded laws C start blocks accepted depth

set_option maxHeartbeats 3000000 in
private theorem inherited_alignment (n : Nat)
    (same : OperationReindex.indexed (Stage(n+1)).signature (Earlier(n)) = (Stage(n)).signature)
    (before : (Stage(n)).signature.Operation)
    (retained : DomainFlow (Earlier(n)) (Stage(n)).written (Stage(n+1)).written.domains)
    (priorAlignment : Matches(n) before) :
    Matches(n+1) (movedOperation (target := (Stage(n+1)).signature)
      (declarations := (Stage(n)).signature.declare) (Earlier(n)) same before) := by
  let oldCtx := (Stage(n)).written.domains.context before
  let inheritedOperation := movedOperation (target := (Stage(n+1)).signature)
    (declarations := (Stage(n)).signature.declare) (Earlier(n)) same before
  let afterCtx := (Stage(n+1)).written.domains.context inheritedOperation
  let carriedCtx := movedContext (target := (Stage(n+1)).signature)
    (declarations := (Stage(n)).signature.declare) (Earlier(n)) same oldCtx
  let beforeVisible := ShowOp(n) before
  let assembled := ((Whole).prefixDomains n).context beforeVisible
  let oldObserved := ShowCtx(n) oldCtx
  have renamed := successor_visibleOperation raw bounded laws C start blocks accepted n same before
  have sameContext := dependent_context (sig := Visible(n+1)) ((Whole).prefixDomains (n+1)) renamed
  have atNext := (sameContext).trans
    (heq_of_eq ((Whole).domains_along (Nat.le_succ n) (ShowOp(n) before)))
  have earlierArity := congrArg Head.inputs (movedOperation_head
    (target := (Visible(n))) (declarations := (Stage(n)).signature.declare) (Names(n)) (Equal(n)) before)
  have liftEarlier := movedContext_dep (target := (Visible(n+1))) (decl := (Visible(n)).declare) (Grow(n))
    (rfl : OperationReindex.indexed (Visible(n+1)) (Grow(n)) = Visible(n))
    (ctx := assembled) (other := oldObserved) earlierArity priorAlignment
  have prior := flow_at (target := (Stage(n+1)).signature) (declarations := (Stage(n)).signature.declare)
    (Earlier(n)) same retained before
  have nextArity := congrArg Head.inputs (movedOperation_head
    (target := (Stage(n+1)).signature) (declarations := (Stage(n)).signature.declare) (Earlier(n)) same before)
  have liftNext := movedContext_dep (target := (Visible(n+1))) (decl := (Stage(n+1)).signature.declare)
    (Names(n+1)) (Equal(n+1)) (ctx := afterCtx) (other := carriedCtx) nextArity prior
  have commutes := successor_visibleContext raw bounded laws C start blocks accepted n same oldCtx
  have toNext := (heq_of_eq commutes.symm).trans liftNext.symm
  have aligned := liftEarlier.trans toNext
  have proved := atNext.trans aligned
  exact proved

set_option maxHeartbeats 1600000 in
/-- The union's birth-assembled domains agree with every actual
    finite compiler scope, including inherited guarded fields. -/
theorem domains_align (n : Nat) (op : (Stage(n)).signature.Operation) :
    HEq (((Whole).prefixDomains n).context (ShowOp(n) op))
      (ShowCtx(n) ((Stage(n)).written.domains.context op)) := by
  change Matches(n) op
  induction n with
  | zero =>
    rcases op with ⟨root, choice⟩
    exact born_domains_align raw bounded laws C start blocks accepted ⟨⟨0,root⟩,choice⟩
  | succ n ih =>
    rcases op with ⟨root | root, choice⟩
    · have old := successor_flow raw bounded laws C start blocks accepted n
      obtain ⟨same, retained⟩ := old
      obtain ⟨before, embedded⟩ := movedOperation_hits
        (target := (Stage(n+1)).signature) (declarations := (Stage(n)).signature.declare)
        (Earlier(n)) same root choice
      have exactAt := inherited_alignment raw bounded laws C start blocks accepted n same before ⟨same,retained⟩ (ih before)
      have remapped := Eq.mp (congrArg (Matches(n+1)) embedded) exactAt
      exact remapped
    · exact born_domains_align raw bounded laws C start blocks accepted ⟨⟨n+1,root⟩,choice⟩

/-- Successful finite compiler prefixes automatically license all
    their actual indexed and signed laws in the born-domain union. -/
theorem birth_typed : BirthTyping raw bounded laws C start blocks accepted :=
  birth_typing_of_domains raw bounded laws C start blocks accepted
    (domains_align raw bounded laws C start blocks accepted)

section Models

open ConstructorCharts ScheduledTarget

variable {X Y : Diagram.{m,m,m} ((raw.restore bounded).category laws)}
  (seed : (Book).AtRows C 0 X)

/-- The canonical relative union model computes every reindexed actual
    finite-prefix observation, using only finite compiler acceptance. -/
theorem canonical_compiles :
    ∀ n, (observedAt raw bounded laws C start blocks accepted n).RowsCompute
      (OrderedUnion.Catalogue.restrict n (OrderedUnion.rows (Whole) seed)) :=
  PrintedUnion.canonical_compiles raw bounded laws C start blocks accepted seed
    (birth_typed raw bounded laws C start blocks accepted)

/-- The union's canonical carrier and rows have the strict relative
    universal property, with no separate law-typing premise. -/
theorem free_initial
    (target : (Book).UnionRows C Y)
    (full : FullTarget target ((Whole).unionDomains.templates C))
    (allLaws : ∀ n, (observedAt raw bounded laws C start blocks accepted n).RowsCompute
      (OrderedUnion.Catalogue.restrict n target))
    (base : DiagramMap X Y)
    (original : DemandInterpretation.Map seed (OrderedUnion.Catalogue.restrict 0 target) base) :
    ∃ lift : DiagramMap (OrderedUnion.Free (Whole) seed) Y,
      Nonempty (DemandInterpretation.Map (OrderedUnion.rows (Whole) seed) target lift) ∧
      composeMap (OrderedUnion.unit (Whole) seed) lift = base ∧
      ∀ other, DemandInterpretation.Map (OrderedUnion.rows (Whole) seed) target other →
        composeMap (OrderedUnion.unit (Whole) seed) other = base → other = lift :=
  PrintedUnion.free_initial raw bounded laws C start blocks accepted seed
    (birth_typed raw bounded laws C start blocks accepted) target full allLaws base original

end Models

end Published

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains.PrintedPrefixLimits.PrintedUnionTyping
