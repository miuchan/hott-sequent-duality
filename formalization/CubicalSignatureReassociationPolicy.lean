import CubicalSignatureScopedReassociation

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

open DeclarativeRaw (Assembly PrefixPlan)
open DeclarativeRaw
open DeclarativeRaw.Named (Names)
open OperationReindex.DisjointAppend (typedOperation)
open ScopedReassociation
open GuardTransitivity.Local (PrefixSupport Vertex vocabulary mentioned)
open DemandComparison (Packed pack)
open BoundSides (CubeSub)

universe m

namespace ReassociationPolicy

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token A B D AL BL DL : Type m}
  (a : Table SortLabel VarLabel Token A AL) (b : Table SortLabel VarLabel Token B BL) (d : Table SortLabel VarLabel Token D DL)
  {sorts : Names SortLabel J.Obj} (checkedA : Table.Checked sorts a) (checkedB : Table.Checked sorts b)
  (checkedD : Table.Checked sorts d)

set_option hygiene false in
local notation "Left" => Table.append (Table.append a b) d
set_option hygiene false in
local notation "Right" => Table.append a (Table.append b d)
set_option hygiene false in
local notation "LHeader" => Table.appendChecked (Table.append a b) d sorts
  (Table.appendChecked a b sorts checkedA checkedB) checkedD
set_option hygiene false in
local notation "RHeader" => Table.appendChecked a (Table.append b d) sorts
  checkedA (Table.appendChecked b d sorts checkedB checkedD)
set_option hygiene false in
local notation "LeftOp" => typedOperation a b d checkedA checkedB checkedD
set_option hygiene false in
local notation "RightOp" => rightOperation a b d checkedA checkedB checkedD
set_option hygiene false in
local notation "LP" => (LHeader).signature.profile C
set_option hygiene false in
local notation "RP" => (RHeader).signature.profile C
set_option hygiene false in
local notation "Term" => ScopedReassociation.term a b d checkedA checkedB checkedD C
set_option hygiene false in
local notation "Test" => ScopedReassociation.test a b d checkedA checkedB checkedD C
set_option hygiene false in
local notation "Code" => ScopedReassociation.code a b d checkedA checkedB checkedD
set_option hygiene false in
local notation "Context" => ScopedReassociation.context a b d checkedA checkedB checkedD

section Inverse

variable {scope : DemandScope.{m,m,m} J}

/-- Read back the finite vocabulary through the inverse constructor relabeling. -/
def backTerm (C : DiagramChain.{m,m,m,m} S J) :
    ∀ {i e}, DemandTerm RP scope i e → DemandTerm LP scope i e
  | _, _, .var name => .var name
  | _, _, .restrict face child => .restrict face (backTerm C child)
  | _, _, .project arrow child => .project arrow (backTerm C child)
  | _, _, .call op arguments => match (op : (RHeader).signature.Operation) with
    | ⟨.inl root, choice⟩ =>
      DemandTerm.call (R := LP) (scope := scope) ⟨.inl (.inl root), choice⟩ (fun place => backTerm C (arguments place))
    | ⟨.inr (.inl root), choice⟩ =>
      DemandTerm.call (R := LP) (scope := scope) ⟨.inl (.inr root), choice⟩ (fun place => backTerm C (arguments place))
    | ⟨.inr (.inr root), choice⟩ =>
      DemandTerm.call (R := LP) (scope := scope) ⟨.inr root, choice⟩ (fun place => backTerm C (arguments place))

set_option hygiene false in
local notation "BackTerm" => backTerm a b d checkedA checkedB checkedD C

@[simp] theorem back_term {i e} (value : DemandTerm LP scope i e) : BackTerm (Term value) = value := by
  induction value with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | call op _ ih =>
    rcases op with ⟨(root | root) | root, choice⟩
    all_goals exact congrArg (DemandTerm.call (R := LP) ⟨_, choice⟩) (funext ih)

@[simp] theorem term_back {i e} (value : DemandTerm RP scope i e) : Term (BackTerm value) = value := by
  induction value with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | call op _ ih =>
    rcases op with ⟨root | root | root, choice⟩
    all_goals exact congrArg (DemandTerm.call (R := RP) ⟨_, choice⟩) (funext ih)

def backTest (C : DiagramChain.{m,m,m,m} S J) : DemandTest RP scope → DemandTest LP scope
  | .defined value => .defined (BackTerm value)
  | .equal lhs rhs => .equal (BackTerm lhs) (BackTerm rhs)

set_option hygiene false in
local notation "BackTest" => backTest a b d checkedA checkedB checkedD C

@[simp] theorem back_test (query : DemandTest LP scope) : BackTest (Test query) = query := by
  cases query <;> simp only [ScopedReassociation.test, backTest, back_term]

@[simp] theorem test_back (query : DemandTest RP scope) : Test (BackTest query) = query := by
  cases query <;> simp only [ScopedReassociation.test, backTest, term_back]

def backCode : ∀ {i e}, Signature.Code (RHeader).signature scope i e → Signature.Code (LHeader).signature scope i e
  | _, _, .var name => .var name
  | _, _, .restrict face child => .restrict face (backCode child)
  | _, _, .project arrow child => .project arrow (backCode child)
  | _, _, .apply ⟨Sum.inl root, choice⟩ children =>
    Signature.Code.apply (sig := (LHeader).signature) (scope := scope)
      ⟨Sum.inl (Sum.inl root), choice⟩ (fun place => backCode (children place))
  | _, _, .apply ⟨Sum.inr (Sum.inl root), choice⟩ children =>
    Signature.Code.apply (sig := (LHeader).signature) (scope := scope)
      ⟨Sum.inl (Sum.inr root), choice⟩ (fun place => backCode (children place))
  | _, _, .apply ⟨Sum.inr (Sum.inr root), choice⟩ children =>
    Signature.Code.apply (sig := (LHeader).signature) (scope := scope)
      ⟨Sum.inr root, choice⟩ (fun place => backCode (children place))

set_option hygiene false in
local notation "BackCode" => backCode a b d checkedA checkedB checkedD

@[simp] theorem back_code {i e} (value : Signature.Code (LHeader).signature scope i e) : BackCode (Code value) = value := by
  induction value with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (Signature.Code.restrict face) ih
  | project arrow _ ih => exact congrArg (Signature.Code.project arrow) ih
  | apply op _ ih =>
    rcases op with ⟨(root | root) | root, choice⟩
    all_goals exact congrArg (Signature.Code.apply (sig := (LHeader).signature) ⟨_, choice⟩) (funext ih)

@[simp] theorem code_back {i e} (value : Signature.Code (RHeader).signature scope i e) : Code (BackCode value) = value := by
  induction value with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (Signature.Code.restrict face) ih
  | project arrow _ ih => exact congrArg (Signature.Code.project arrow) ih
  | apply op _ ih =>
    rcases op with ⟨root | root | root, choice⟩
    all_goals exact congrArg (Signature.Code.apply (sig := (RHeader).signature) ⟨_, choice⟩) (funext ih)

end Inverse

def backIndex {prior : Arity J} {sort cube} (value : Signature.IndexAt (RHeader).signature prior.scope sort cube) :
    Signature.IndexAt (LHeader).signature prior.scope sort cube :=
  ⟨value.parent, value.indexCube, value.project, value.restrict, backCode a b d checkedA checkedB checkedD value.expected⟩

def backContext : ∀ {arity}, Signature.Context (RHeader).signature arity → Signature.Context (LHeader).signature arity
  | _, .empty => .empty
  | _, .extend earlier fields => .extend (backContext earlier) fun place =>
      (fields place).map (backIndex a b d checkedA checkedB checkedD)

set_option hygiene false in
local notation "BackContext" => backContext a b d checkedA checkedB checkedD

@[simp] theorem back_context {arity} (value : Signature.Context (LHeader).signature arity) :
    BackContext (Context value) = value := by
  induction value with
  | empty => rfl
  | extend earlier fields ih =>
    refine (congrArg (fun ctx => Signature.Context.extend ctx _) ih).trans ?_
    apply congrArg (Signature.Context.extend earlier)
    funext place
    cases found : fields place with
    | none => simp only [found, Option.map_none]
    | some value => simp only [found, Option.map_some, backIndex, ScopedReassociation.index, back_code]

@[simp] theorem context_back {arity} (value : Signature.Context (RHeader).signature arity) :
    Context (BackContext value) = value := by
  induction value with
  | empty => rfl
  | extend earlier fields ih =>
    refine (congrArg (fun ctx => Signature.Context.extend ctx _) ih).trans ?_
    apply congrArg (Signature.Context.extend earlier)
    funext place
    cases found : fields place with
    | none => simp only [found, Option.map_none]
    | some value => simp only [found, Option.map_some, backIndex, ScopedReassociation.index, code_back]

section FiniteVocabulary

variable {scope : DemandScope.{m,m,m} J}
  {P Q : SupportBoundRowChain.{m,m,m,m,m,m,m} C}
  (translate : ∀ {i e}, DemandTerm P scope i e → DemandTerm Q scope i e)

private def point (datum : Packed P scope) : Packed Q scope := ⟨datum.1, datum.2.1, translate datum.2.2⟩

private def queryOf : DemandTest P scope → DemandTest Q scope
  | .defined body => .defined (translate body)
  | .equal first next => .equal (translate first) (translate next)

private theorem words_map (query : DemandTest P scope) :
    mentioned (queryOf translate query) = (mentioned query).map (point translate) := by
  cases query <;> rfl

private theorem vocabulary_map (basis : List (DemandTest P scope)) (query : DemandTest P scope) :
    vocabulary (basis.map (queryOf translate)) (queryOf translate query) = (vocabulary basis query).map (point translate) := by
  unfold vocabulary
  rw [words_map]
  have words : (basis.map (queryOf translate)).flatMap mentioned = (basis.flatMap mentioned).map (point translate) := by
    induction basis with
    | nil => rfl
    | cons first next ih => simp only [List.map_cons, List.flatMap_cons, List.map_append, words_map, ih]
  rw [words, List.map_append]

variable {basis : List (DemandTest P scope)}

private theorem edge_map {p q : Packed P scope} (known : (p,q) ∈ GuardTransitivity.edges basis) :
    (point translate p, point translate q) ∈ GuardTransitivity.edges (basis.map (queryOf translate)) := by
  obtain ⟨query, present, found⟩ := List.mem_filterMap.mp known
  cases query with
  | defined body => cases found
  | equal lhs rhs =>
    cases found
    exact List.mem_filterMap.mpr ⟨_, List.mem_map.mpr ⟨_, present, rfl⟩, rfl⟩

private theorem path_map {x y : Packed P scope} (path : FiniteGuardPaths.Path (GuardTransitivity.Edge basis) x y) :
    FiniteGuardPaths.Path (GuardTransitivity.Edge (basis.map (queryOf translate))) (point translate x) (point translate y) := by
  induction path with
  | edge witnessed =>
    rcases witnessed with forward | backward
    · exact .edge (Or.inl (edge_map translate forward))
    · exact .edge (Or.inr (edge_map translate backward))
  | trans _ _ before after => exact .trans before after

private theorem known_map {query : DemandTest P scope} (checked : GuardTransitivity.Known basis query) :
    GuardTransitivity.Known (basis.map (queryOf translate)) (queryOf translate query) := by
  cases query with
  | defined body => exact List.mem_map.mpr ⟨_, checked, rfl⟩
  | equal lhs rhs => exact path_map translate checked

end FiniteVocabulary

set_option hygiene false in
local notation "BackTerm" => backTerm a b d checkedA checkedB checkedD C
set_option hygiene false in
local notation "BackTest" => backTest a b d checkedA checkedB checkedD C

section Comparison

variable {scope : DemandScope.{m,m,m} J}
  (basis : List (DemandTest LP scope)) (query : DemandTest LP scope)

set_option hygiene false in
local notation "RightVertex" => Vertex (basis.map Test) (Test query)

private theorem forward_query : queryOf (fun value => Term value) = (Test : DemandTest LP scope → DemandTest RP scope) := by
  funext query
  cases query <;> rfl

private theorem reverse_query : queryOf (fun value => BackTerm value) = (BackTest : DemandTest RP scope → DemandTest LP scope) := by
  funext query
  cases query <;> rfl

theorem known_iff : GuardTransitivity.Known (basis.map Test) (Test query) ↔ GuardTransitivity.Known basis query := by
  constructor
  · intro found
    have reverse := known_map (fun value => BackTerm value) found
    rw [reverse_query] at reverse
    have original : (basis.map Test).map BackTest = basis := by
      rw [List.map_map]
      have round : BackTest ∘ Test = (id : DemandTest LP scope → _) := funext (back_test a b d checkedA checkedB checkedD)
      rw [round, List.map_id]
    rwa [back_test, original] at reverse
  · intro found
    have forward := known_map (fun value => Term value) found
    rwa [forward_query] at forward

private theorem vertex_readback (datum : RightVertex) : point (fun value => BackTerm value) datum.val ∈ vocabulary basis query := by
  have locations := vocabulary_map (fun value => Term value) basis query
  rw [forward_query] at locations
  have selected := Eq.mp (congrArg (fun list => datum.val ∈ list) locations) datum.property
  obtain ⟨earlier, entered, same⟩ := List.mem_map.mp selected
  have recovered : point (fun value => BackTerm value) datum.val = earlier := by
    rw [← same]
    rcases earlier with ⟨i,e,body⟩
    change (⟨i,e,BackTerm (Term body)⟩ : Packed LP scope) = ⟨i,e,body⟩
    rw [back_term]
  exact recovered.symm ▸ entered

private def vertex (datum : RightVertex) : Vertex basis query :=
  ⟨point (fun value => BackTerm value) datum.val, vertex_readback a b d checkedA checkedB checkedD basis query datum⟩

private theorem vertex_inverse (datum : RightVertex) :
    point (fun value => Term value) ((vertex a b d checkedA checkedB checkedD basis query datum).val) = datum.val := by
  rcases datum with ⟨⟨i,e,body⟩, seen⟩
  change (⟨i,e,Term (BackTerm body)⟩ : Packed RP scope) = ⟨i,e,body⟩
  rw [term_back]

/-- Transport the supplied comparison on the actual finite vocabulary.
    The only comparisons performed are the original local decisions. -/
def compare (old : DecidableEq (Vertex basis query)) : DecidableEq RightVertex := fun first next =>
  match old (vertex a b d checkedA checkedB checkedD basis query first)
      (vertex a b d checkedA checkedB checkedD basis query next) with
  | .isTrue agrees => .isTrue (Subtype.ext
    ((vertex_inverse a b d checkedA checkedB checkedD basis query first).symm.trans
      ((congrArg (fun v : Vertex basis query => point (fun value => Term value) v.val) agrees).trans
          (vertex_inverse a b d checkedA checkedB checkedD basis query next))))
  | .isFalse different => .isFalse fun equal => different (congrArg (vertex a b d checkedA checkedB checkedD basis query) equal)

end Comparison

section Supports

variable {arity : Arity J} {original : Signature.Context (LHeader).signature arity}
  (support : PrefixSupport C original)

private def compareQuery (query : DemandTest RP arity.scope) :
    Option (DecidableEq (Vertex (support.basis.map Test) query)) :=
  (support.comparison (BackTest query)).map (fun old =>
    cast (congrArg (fun question => DecidableEq (Vertex (support.basis.map Test) question))
      (test_back a b d checkedA checkedB checkedD query))
      (compare a b d checkedA checkedB checkedD support.basis (BackTest query) old))

/-- Transport the actual written basis and only the original finite
    comparison support, at the inverse of each desired query. -/
def transportSupport : PrefixSupport C (Context original) where
  basis := support.basis.map Test
  written query occurs := by
    obtain ⟨old, written, same⟩ := List.mem_map.mp occurs
    exact Eq.mp (congrArg (DeclarativeRaw.PrefixAssumptions C (Context original)) same)
      (prefix_assumption a b d checkedA checkedB checkedD C original (support.written old written))
  comparison := compareQuery a b d checkedA checkedB checkedD support

theorem comparison_available (query : DemandTest LP arity.scope) :
    ((transportSupport a b d checkedA checkedB checkedD support).comparison (Test query)).isSome =
      (support.comparison query).isSome := by
  change (Option.map _ (support.comparison (BackTest (Test query)))).isSome = _
  exact Option.isSome_map.trans (congrArg (fun read => (support.comparison read).isSome)
    (back_test a b d checkedA checkedB checkedD query))

theorem support_exact (query : DemandTest LP arity.scope) :
    (transportSupport a b d checkedA checkedB checkedD support).CertifiedQuery (Test query) ↔ support.CertifiedQuery query :=
  and_congr (Iff.of_eq (congrArg (fun answer => answer = true)
    (comparison_available a b d checkedA checkedB checkedD support query)))
    (known_iff a b d checkedA checkedB checkedD support.basis query)

end Supports

section Synthesis

variable (policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (LHeader).signature) C)

set_option hygiene false in
local notation "Support" => transportSupport a b d checkedA checkedB checkedD

private def retag {arity : Arity J} (context : Signature.Context (RHeader).signature arity)
    (support : PrefixSupport C (Context (BackContext context))) : PrefixSupport C context :=
  cast (congrArg (PrefixSupport C) (context_back a b d checkedA checkedB checkedD context)) support

/-- An executable comparison policy on the other association is
    obtained by transporting the old actual queries. -/
def synthesize : DeclarativeRaw.Named.Source.GuardPolicy (sig := (RHeader).signature) C where
  earlier context := retag a b d checkedA checkedB checkedD context (Support (policy.earlier (BackContext context)))
  law
    | ⟨.inl root, choice⟩, context => retag a b d checkedA checkedB checkedD context
        (Support (policy.law ⟨.inl (.inl root), choice⟩ (BackContext context)))
    | ⟨.inr (.inl root), choice⟩, context => retag a b d checkedA checkedB checkedD context
        (Support (policy.law ⟨.inl (.inr root), choice⟩ (BackContext context)))
    | ⟨.inr (.inr root), choice⟩, context => retag a b d checkedA checkedB checkedD context
        (Support (policy.law ⟨.inr root, choice⟩ (BackContext context)))

set_option hygiene false in
local notation "Policy" => synthesize a b d checkedA checkedB checkedD policy

private theorem align_transport {Source : Type (m+1)} {Target : Type (m+1)} (pack : Source → Target)
    {Data : Target → Type m} (build : ∀ input, Data (pack input)) {first next : Source}
    (same : first = next) (typeEq : pack first = pack next) :
    cast (congrArg Data typeEq) (build first) = build next := by
  cases same
  rfl

theorem earlier_exact {arity} (context : Signature.Context (LHeader).signature arity) :
    (Policy).earlier (Context context) = Support (policy.earlier context) :=
  align_transport Context (fun input => Support (policy.earlier input))
    (back_context a b d checkedA checkedB checkedD context)
    (context_back a b d checkedA checkedB checkedD (Context context))

theorem law_exact (op : (RHeader).signature.Operation)
    (context : Signature.Context (LHeader).signature ((LHeader).signature.head (LeftOp op)).inputs) :
    let attached := cast (congrArg (Signature.Context (RHeader).signature)
      (congrArg (fun head => head.inputs) (OperationReindex.DisjointAppend.typed_head a b d checkedA checkedB checkedD op)))
      (Context context)
    HEq ((Policy).law op attached) (Support (policy.law (LeftOp op) context)) := by
  rcases op with ⟨root | root | root, choice⟩
  all_goals
    apply heq_of_eq
    exact align_transport Context (fun input => Support (policy.law (LeftOp ⟨_,choice⟩) input))
      (back_context a b d checkedA checkedB checkedD context) (context_back a b d checkedA checkedB checkedD (Context context))

end Synthesis

section GuardConditions

set_option hygiene false in
local notation "Support" => transportSupport a b d checkedA checkedB checkedD
set_option hygiene false in
local notation "Domain" => ScopedReassociation.domains a b d checkedA checkedB checkedD

theorem code_conditions (domains : Signature.Domains (LHeader).signature) {arity}
    {context : Signature.Context (LHeader).signature arity} (before : PrefixSupport C context)
    {i e} (value : Signature.Code (LHeader).signature arity.scope i e)
    (accepted : LocalCode.Conditions domains before value) :
    LocalCode.Conditions (Domain domains) (Support before) (Code value) := by
  apply (LocalCode.licensed_iff (Domain domains) (Support before) (Code value)).mp
  exact licensed a b d checkedA checkedB checkedD C domains
    (fun query => (support_exact a b d checkedA checkedB checkedD before query).mpr)
    ((LocalCode.licensed_iff domains before value).mpr accepted)

variable (policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (LHeader).signature) C)
  (domains : Signature.Domains (LHeader).signature)

set_option hygiene false in
local notation "Policy" => synthesize a b d checkedA checkedB checkedD policy

theorem prefix_conditions {arity} (context : Signature.Context (LHeader).signature arity)
    (accepted : PrefixPlan.Conditions domains (policy.planPrefix context)) :
    PrefixPlan.Conditions (Domain domains) ((Policy).planPrefix (Context context)) := by
  induction context with
  | empty => exact True.intro
  | extend earlier fields ih =>
    refine ⟨ih accepted.1, ?_⟩
    intro tag
    let source : {place // (fields place).isSome} := ⟨tag.val, by simpa only [Option.isSome_map] using tag.property⟩
    let index := (fields source.val).get source.property
    have copied : ((fields tag.val).map (ScopedReassociation.index a b d checkedA checkedB checkedD)).get tag.property =
        ScopedReassociation.index a b d checkedA checkedB checkedD index := Option.get_map
    change LocalCode.Conditions (Domain domains) ((Policy).earlier (Context earlier))
      (((fields tag.val).map (ScopedReassociation.index a b d checkedA checkedB checkedD)).get tag.property).expected
    rw [copied, earlier_exact]
    exact code_conditions a b d checkedA checkedB checkedD domains (policy.earlier earlier) index.expected (accepted.2 source)

private theorem equation_conditions {i e} {law : DeclarativeRaw.Named.Equation VarLabel (LHeader).names i e}
    (before : law.Checked)
    (accepted : LocalCode.Conditions domains (policy.law before.op.val (domains.context before.op.val)) before.body.code) :
    let next := checkedEquation a b d checkedA checkedB checkedD before
    LocalCode.Conditions (Domain domains) ((Policy).law next.op.val ((Domain domains).context next.op.val)) next.body.code := by
  rcases before with ⟨⟨⟨(root | root) | root, choice⟩, resolved⟩, body⟩
  all_goals
    first
    | let op : (LHeader).signature.Operation := ⟨.inl (.inl root), choice⟩
    | let op : (LHeader).signature.Operation := ⟨.inl (.inr root), choice⟩
    | let op : (LHeader).signature.Operation := ⟨.inr root, choice⟩
    let ctx := domains.context op
    change LocalCode.Conditions (Domain domains) ((Policy).law (RightOp op) (Context ctx)) (Code body.code)
    have support := eq_of_heq (law_exact a b d checkedA checkedB checkedD policy (RightOp op) ctx)
    exact Eq.mpr (congrArg (fun entry => LocalCode.Conditions (Domain domains) entry (Code body.code)) support)
      (code_conditions a b d checkedA checkedB checkedD domains (policy.law op ctx) body.code accepted)

private theorem endpoint_conditions {e} {cell : DeclarativeRaw.Named.Cell VarLabel (LHeader).names e}
    (before : cell.Checked) (side : Bool)
    (accepted : LocalCode.Conditions domains (policy.law before.op.val (domains.context before.op.val)) (before.ends side).code) :
    let next := checkedCell a b d checkedA checkedB checkedD before
    LocalCode.Conditions (Domain domains) ((Policy).law next.op.val ((Domain domains).context next.op.val)) (next.ends side).code := by
  rcases before with ⟨⟨⟨(root | root) | root, choice⟩, resolved⟩, body⟩
  all_goals
    first
    | let op : (LHeader).signature.Operation := ⟨.inl (.inl root), choice⟩
    | let op : (LHeader).signature.Operation := ⟨.inl (.inr root), choice⟩
    | let op : (LHeader).signature.Operation := ⟨.inr root, choice⟩
    let ctx := domains.context op
    change LocalCode.Conditions (Domain domains) ((Policy).law (RightOp op) (Context ctx)) (Code (body side).code)
    have support := eq_of_heq (law_exact a b d checkedA checkedB checkedD policy (RightOp op) ctx)
    exact Eq.mpr (congrArg (fun entry => LocalCode.Conditions (Domain domains) entry (Code (body side).code)) support)
      (code_conditions a b d checkedA checkedB checkedD domains (policy.law op ctx) (body side).code accepted)

end GuardConditions

section ExecutableReplay

variable (policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := (LHeader).signature) C)

set_option hygiene false in
local notation "Policy" => synthesize a b d checkedA checkedB checkedD policy
set_option hygiene false in
local notation "Scoped" => transportScope a b d checkedA checkedB checkedD
set_option hygiene false in
local notation "Named" => BodyReassociation.namedSource a b d checkedA checkedB checkedD

/-- The actual earlier and law demands all succeed against the
    generated comparison policy. -/
theorem conditions {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names}
    (accepted : source.Accepted policy) : (((Scoped accepted.named).plan Policy).Conditions) := by
  let next := Scoped accepted.named
  have exactDom := scoped_domains a b d checkedA checkedB checkedD accepted.named
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro op
    change PrefixPlan.Conditions next.domains ((Policy).planPrefix (next.domains.context op))
    rw [exactDom]
    rcases op with ⟨root | root | root, choice⟩
    all_goals
      exact prefix_conditions a b d checkedA checkedB checkedD policy accepted.named.domains _
        (accepted.guards.1 (LeftOp ⟨_, choice⟩))
  · intro address
    let atLaw := next.indices address
    change LocalCode.Conditions next.domains ((Policy).law atLaw.op.val (next.domains.context atLaw.op.val)) atLaw.body.code
    rw [exactDom]
    exact equation_conditions a b d checkedA checkedB checkedD policy accepted.named.domains (accepted.named.indices address)
      (accepted.guards.2.1 address)
  · intro name
    let before := (accepted.named.cells name).op.val
    exact (congrArg (fun head => head.cube) (right_head a b d checkedA checkedB checkedD before)).symm.trans
      (accepted.guards.2.2.1 name)
  · intro address
    let atCell := next.cells address.1
    change LocalCode.Conditions next.domains ((Policy).law atCell.op.val (next.domains.context atCell.op.val))
      (atCell.ends address.2).code
    rw [exactDom]
    exact endpoint_conditions a b d checkedA checkedB checkedD policy accepted.named.domains (accepted.named.cells address.1)
      address.2 (accepted.guards.2.2.2 address)

def transportAccepted {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names}
    (accepted : source.Accepted policy) : (Named source).Accepted Policy :=
  ⟨Scoped accepted.named, conditions a b d checkedA checkedB checkedD policy accepted⟩

theorem named_check_replay {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names}
    (accepted : source.Accepted policy) (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete) :
    (Named source).check sortEq solver Policy = some (transportAccepted a b d checkedA checkedB checkedD policy accepted) :=
  (Named source).check_replay sortEq solver Policy complete (transportAccepted a b d checkedA checkedB checkedD policy accepted)

variable (sortEq : DecidableEq J.Obj) (solver : Assembly.{m}) (complete : solver.Complete)

include solver complete in
private theorem headers_agree (other : Table.Checked sorts (Right)) : (RHeader) = other :=
  Option.some.inj ((Table.check_replay sorts (Right) solver complete (RHeader)).symm.trans
    (Table.check_replay sorts (Right) solver complete other))

/-- Use the synthesized policy at the uniquely checked header table. -/
def compilerPolicy (header : Table.Checked sorts (Right)) :
    DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C :=
  (headers_agree a b d checkedA checkedB checkedD solver complete header) ▸ (Policy)

set_option hygiene false in
local notation "CheckPolicy" => compilerPolicy a b d checkedA checkedB checkedD policy solver complete

noncomputable def compiled (body : Body (J := J) (Left))
    {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names}
    (accepted : source.Accepted policy) (lowered : body.lower (LHeader) sortEq solver = some source) :
    Compiled (BodyReassociation.rightBody a b d body) sortEq solver CheckPolicy :=
  ⟨RHeader, Named source, BodyReassociation.lower_body_replay a b d checkedA checkedB checkedD sortEq solver complete body source lowered,
    transportAccepted a b d checkedA checkedB checkedD policy accepted⟩

/-- The actual independent compiler returns the reassociated package
    with the transported policy and its exact previously read scope. -/
theorem compiler_replay (body : Body (J := J) (Left))
    {source : DeclarativeRaw.Named.Source VarLabel (LHeader).names}
    (accepted : source.Accepted policy) (lowered : body.lower (LHeader) sortEq solver = some source) :
    check (BodyReassociation.rightBody a b d body) sortEq solver CheckPolicy =
      some (compiled a b d checkedA checkedB checkedD policy sortEq solver complete body accepted lowered) :=
  check_replay (BodyReassociation.rightBody a b d body) sortEq solver CheckPolicy complete
    (compiled a b d checkedA checkedB checkedD policy sortEq solver complete body accepted lowered)

end ExecutableReplay

end ReassociationPolicy

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
