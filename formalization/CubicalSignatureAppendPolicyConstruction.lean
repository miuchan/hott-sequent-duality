import CubicalSignatureAppendGuardTransport

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open DeclarativeRaw (Assembly)
open DeclarativeRaw
open DeclarativeRaw.Named (Names)
open Signature
open AppendCommutation
open GuardTransitivity.Local (PrefixSupport)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sortNames : Names SortLabel J.Obj} (before : Table.Checked sortNames old) (after : Table.Checked sortNames new)
  (solver : Assembly.{m})

local notation "Joined" => Table.appendChecked old new sortNames before after
local notation "Inject" => Table.oldTyped old new sortNames before after

namespace PolicyConstruction

section Code

variable {scope : DemandScope.{m,m,m} J}

structure NarrowedCode {i d} (written : Code (Joined).signature scope i d) where
  original : Code before.signature scope i d
  exact : code before after original = written

/-- Read a widened code back into the old signature exactly when all
    its constructor heads are inherited. -/
def narrowCode : ∀ {i d} (written : Code (Joined).signature scope i d),
    Option (NarrowedCode before after written)
  | _, _, .var name => some ⟨.var name, rfl⟩
  | _, _, .restrict face body => (narrowCode body).map fun got =>
    ⟨.restrict face got.original, by
      change Code.restrict face (code before after got.original) = Code.restrict face body
      exact congrArg (Code.restrict (sig := (Joined).signature) face) got.exact⟩
  | _, _, .project arrow body => (narrowCode body).map fun got =>
    ⟨.project arrow got.original, by
      change Code.project arrow (code before after got.original) = Code.project arrow body
      exact congrArg (Code.project (sig := (Joined).signature) arrow) got.exact⟩
  | _, _, .apply ⟨Sum.inl head, tag⟩ arguments =>
    (DeclarativeRaw.Named.Assembly.collect solver (fun i => narrowCode (arguments i))).map fun table =>
      ⟨Code.apply (sig := before.signature) ⟨head, tag⟩ (fun slot => (table slot).original),
        by
          change Code.apply (Inject ⟨head,tag⟩) (fun slot => code before after (table slot).original) =
            Code.apply (Inject ⟨head,tag⟩) arguments
          exact congrArg (Code.apply (Inject ⟨head,tag⟩)) (funext fun slot => (table slot).exact)⟩
  | _, _, .apply ⟨Sum.inr _, _⟩ _ => none

theorem narrowCode_round_trip (complete : solver.Complete) {i d} (original : Code before.signature scope i d) :
    narrowCode before after solver (code before after original) = some ⟨original, rfl⟩ := by
  induction original with
  | var _ => rfl
  | restrict face body ih =>
    change (narrowCode before after solver (code before after body)).map _ = _
    rw [ih]
    rfl
  | project arrow body ih =>
    change (narrowCode before after solver (code before after body)).map _ = _
    rw [ih]
    rfl
  | apply op arguments ih =>
    rcases op with ⟨root,tag⟩
    have table := DeclarativeRaw.Named.Assembly.collect_of_exact solver complete
      (fun slot => (⟨arguments slot, rfl⟩ : NarrowedCode before after (code before after (arguments slot)))) ih
    change (DeclarativeRaw.Named.Assembly.collect solver (fun slot =>
      narrowCode before after solver (code before after (arguments slot)))).map _ = _
    rw [table]
    rfl

end Code

section Context

structure NarrowedIndex {arity : Arity J} {i d}
    (written : IndexAt (Joined).signature arity.scope i d) where
  original : IndexAt before.signature arity.scope i d
  exact : typedIndex before after original = written

def narrowIndex {arity : Arity J} {i d} (written : IndexAt (Joined).signature arity.scope i d) :
    Option (NarrowedIndex before after written) :=
  (narrowCode before after solver written.expected).map fun got =>
    ⟨⟨written.parent, written.indexCube, written.project, written.restrict, got.original⟩,
      congrArg (IndexAt.mk written.parent written.indexCube written.project written.restrict) got.exact⟩

theorem narrowIndex_round_trip (complete : solver.Complete) {arity : Arity J} {i d}
    (original : IndexAt before.signature arity.scope i d) :
    narrowIndex before after solver (typedIndex before after original) = some ⟨original, rfl⟩ := by
  unfold narrowIndex typedIndex
  rw [narrowCode_round_trip before after solver complete original.expected]
  cases original
  rfl

structure NarrowedField {arity : Arity J} {i d}
    (written : Option (IndexAt (Joined).signature arity.scope i d)) where
  original : Option (IndexAt before.signature arity.scope i d)
  exact : original.map (typedIndex before after) = written

def narrowField {arity : Arity J} {i d} :
    (field : Option (IndexAt (Joined).signature arity.scope i d)) → Option (NarrowedField before after field)
  | none => some ⟨none, rfl⟩
  | some index => (narrowIndex before after solver index).map fun got =>
    ⟨some got.original, congrArg some got.exact⟩

theorem narrowField_round_trip (complete : solver.Complete) {arity : Arity J} {i d}
    (original : Option (IndexAt before.signature arity.scope i d)) :
    narrowField before after solver (original.map (typedIndex before after)) = some ⟨original, rfl⟩ := by
  cases original with
  | none => rfl
  | some index =>
    change ((narrowIndex before after solver (typedIndex before after index)).map _) = _
    rw [narrowIndex_round_trip before after solver complete index]
    rfl

structure NarrowedContext {arity : Arity J} (written : Context (Joined).signature arity) where
  original : Context before.signature arity
  exact : typedContext before after original = written

/-- All actual fields are retained when a typed prefix can be read in
    the old constructor namespace. -/
def narrowContext : ∀ {arity : Arity J} (written : Context (Joined).signature arity),
    Option (NarrowedContext before after written)
  | _, .empty => some ⟨.empty, rfl⟩
  | _, .extend earlier fields => do
    let prefixRead ← narrowContext earlier
    let all ← DeclarativeRaw.Named.Assembly.collect solver (fun slot => narrowField before after solver (fields slot))
    pure ⟨.extend prefixRead.original (fun slot => (all slot).original), by
      change (Context.extend (typedContext before after prefixRead.original)
          (fun slot => (all slot).original.map (typedIndex before after))) = .extend earlier fields
      exact (congrArg (fun context => Context.extend context (fun slot => (all slot).original.map (typedIndex before after)))
        prefixRead.exact).trans (congrArg (Context.extend earlier) (funext fun slot => (all slot).exact))⟩

theorem narrowContext_round_trip (complete : solver.Complete) {arity : Arity J} (original : Context before.signature arity) :
    narrowContext before after solver (typedContext before after original) = some ⟨original, rfl⟩ := by
  induction original with
  | empty => rfl
  | extend earlier fields ih =>
    change (narrowContext before after solver (typedContext before after earlier)).bind _ = _
    rw [ih]
    have table := DeclarativeRaw.Named.Assembly.collect_of_exact solver complete
      (fun slot => (⟨fields slot, rfl⟩ : NarrowedField before after ((fields slot).map (typedIndex before after))))
      (fun slot => narrowField_round_trip before after solver complete (fields slot))
    change (DeclarativeRaw.Named.Assembly.collect solver
      (fun slot => narrowField before after solver ((fields slot).map (typedIndex before after)))).bind _ = _
    rw [table]
    rfl

end Context

section Tests

variable {scope : DemandScope.{m,m,m} J}

local notation "BeforeRows" => before.signature.profile C
set_option quotPrecheck false in
local notation "AfterRows" => (Joined).signature.profile C

structure NarrowedTerm {i d} (written : DemandTerm (AfterRows) scope i d) where
  original : DemandTerm (BeforeRows) scope i d
  exact : widenedTerm before after C original = written

private def represent (signature : Signature J) (C : DiagramChain.{m,m,m,m} S J) :
    ∀ {i d}, DemandTerm (signature.profile C) scope i d → Code signature scope i d
  | _, _, .var name => .var name
  | _, _, .restrict face body => .restrict face (represent signature C body)
  | _, _, .project arrow body => .project arrow (represent signature C body)
  | _, _, .call operation args => .apply operation fun slot => represent signature C (args slot)

private theorem represent_read {signature : Signature J} {i d} (term : DemandTerm (signature.profile C) scope i d) :
    (represent signature C term).lower C = term := by
  induction term with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | call op _ ih => exact congrArg (DemandTerm.call (R := signature.profile C) op) (funext ih)

private theorem represent_code {signature : Signature J} {i d} (term : Code signature scope i d) :
    represent signature C (term.lower C) = term := by
  induction term with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (Code.restrict face) ih
  | project arrow _ ih => exact congrArg (Code.project arrow) ih
  | apply op _ ih => exact congrArg (Code.apply op) (funext ih)

private def narrowAlong {i d} (written : DemandTerm (AfterRows) scope i d)
    (encoded : Code (Joined).signature scope i d) (reads : encoded.lower C = written) :
    Option (NarrowedTerm before after written) :=
  (narrowCode before after solver encoded).map fun found =>
    ⟨found.original.lower C, (widened_code_lower before after found.original).symm.trans
      ((congrArg (Code.lower C) found.exact).trans reads)⟩

def narrowTerm {i d} (written : DemandTerm (AfterRows) scope i d) : Option (NarrowedTerm before after written) :=
  narrowAlong before after solver written (represent (Joined).signature C written) (represent_read written)

private theorem narrowAlong_replay (complete : solver.Complete) {i d}
    (original : Code before.signature scope i d) (encoded : Code (Joined).signature scope i d)
    (same : encoded = code before after original)
    (read : encoded.lower C = widenedTerm before after C (original.lower C)) :
    narrowAlong before after solver _ encoded read = some ⟨original.lower C, rfl⟩ := by
  subst encoded
  unfold narrowAlong
  rw [narrowCode_round_trip before after solver complete original]
  rfl

theorem narrowTerm_round_trip (complete : solver.Complete) {i d} (term : DemandTerm (BeforeRows) scope i d) :
    narrowTerm before after solver (widenedTerm before after C term) = some ⟨term, rfl⟩ := by
  let original := represent before.signature C term
  have source : original.lower C = term := represent_read term
  have represented : represent (Joined).signature C (widenedTerm before after C (original.lower C)) =
      code before after original :=
    (congrArg (represent (Joined).signature C) (widened_code_lower before after original).symm).trans (represent_code _)
  have checked := narrowAlong_replay before after solver complete original _ represented
    (represent_read (widenedTerm before after C (original.lower C)))
  exact source ▸ checked

structure NarrowedTest (written : DemandTest (AfterRows) scope) where
  original : DemandTest (BeforeRows) scope
  exact : widenedTest before after C original = written

def narrowTest : (query : DemandTest (AfterRows) scope) → Option (NarrowedTest before after query)
  | .defined body => (narrowTerm before after solver body).map fun got =>
    ⟨.defined got.original, congrArg DemandTest.defined got.exact⟩
  | .equal lhs rhs => do
    let left ← narrowTerm before after solver lhs
    let right ← narrowTerm before after solver rhs
    return ⟨.equal left.original right.original,
      (congrArg (fun term => DemandTest.equal term (widenedTerm before after C right.original)) left.exact).trans
        (congrArg (DemandTest.equal lhs) right.exact)⟩

theorem narrowTest_round_trip (complete : solver.Complete) (query : DemandTest (BeforeRows) scope) :
    narrowTest before after solver (widenedTest before after C query) = some ⟨query, rfl⟩ := by
  cases query with
  | defined term =>
    change (narrowTerm before after solver (widenedTerm before after C term)).map _ = _
    rw [narrowTerm_round_trip before after solver complete term]
    rfl
  | equal lhs rhs =>
    change (narrowTerm before after solver (widenedTerm before after C lhs)).bind _ = _
    rw [narrowTerm_round_trip before after solver complete lhs]
    change (narrowTerm before after solver (widenedTerm before after C rhs)).bind _ = _
    rw [narrowTerm_round_trip before after solver complete rhs]
    rfl

open DemandComparison (Packed pack)
open GuardTransitivity.Local (Vertex vocabulary mentioned)

def widenPoint (C : DiagramChain.{m,m,m,m} S J) (point : Packed (BeforeRows) scope) : Packed (AfterRows) scope :=
  ⟨point.1, point.2.1, widenedTerm before after C point.2.2⟩

structure NarrowedPoint (point : Packed (AfterRows) scope) where
  original : Packed (BeforeRows) scope
  exact : widenPoint before after C original = point

def narrowPoint (point : Packed (AfterRows) scope) : Option (NarrowedPoint before after point) :=
  (narrowTerm before after solver point.2.2).map fun read =>
    ⟨⟨point.1, point.2.1, read.original⟩, congrArg pack read.exact⟩

theorem narrowPoint_round_trip (complete : solver.Complete) (point : Packed (BeforeRows) scope) :
    narrowPoint before after solver (widenPoint before after C point) = some ⟨point, rfl⟩ := by
  rcases point with ⟨i,d,witness⟩
  change (narrowTerm before after solver (widenedTerm before after C witness)).map _ = _
  rw [narrowTerm_round_trip before after solver complete witness]
  rfl

private theorem mentioned_widen (query : DemandTest (BeforeRows) scope) :
    mentioned (widenedTest before after C query) = (mentioned query).map (widenPoint before after C) := by
  cases query <;> rfl

private theorem vocabulary_widen (basis : List (DemandTest (BeforeRows) scope)) (query : DemandTest (BeforeRows) scope) :
    vocabulary (basis.map (widenedTest before after C)) (widenedTest before after C query) =
      (vocabulary basis query).map (widenPoint before after C) := by
  unfold vocabulary
  rw [mentioned_widen]
  have words : (basis.map (widenedTest before after C)).flatMap mentioned =
      (basis.flatMap mentioned).map (widenPoint before after C) := by
    induction basis with
    | nil => rfl
    | cons head tail next =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, mentioned_widen, next]
  rw [words, List.map_append]

variable (complete : solver.Complete)
  (basis : List (DemandTest (before.signature.profile C) scope)) (query : DemandTest (before.signature.profile C) scope)

local notation "NewBasis" => basis.map (widenedTest before after C)
local notation "NewQuery" => widenedTest before after C query

private theorem narrow_for_widened (complete : solver.Complete) {point : Packed (AfterRows) scope}
    (source : Packed (BeforeRows) scope) (same : widenPoint before after C source = point) :
    narrowPoint before after solver point = some ⟨source, same⟩ := by
  cases same
  exact narrowPoint_round_trip before after solver complete source

include complete in
private theorem narrow_vertex_exists (actual : Vertex NewBasis NewQuery) :
    (narrowPoint before after solver actual.val).isSome := by
  have listed : actual.val ∈ (vocabulary basis query).map (widenPoint before after C) :=
    (congrArg (fun vocab => actual.val ∈ vocab) (vocabulary_widen before after basis query)) ▸ actual.property
  obtain ⟨source, _, same⟩ := List.mem_map.mp listed
  exact Option.isSome_of_eq_some (narrow_for_widened before after solver complete source same)

private def originalVertex (actual : Vertex NewBasis NewQuery) : Vertex basis query :=
  let ready := narrow_vertex_exists before after solver complete basis query actual
  let point := (narrowPoint before after solver actual.val).get ready
  ⟨point.original, by
    have listed : actual.val ∈ (vocabulary basis query).map (widenPoint before after C) :=
      (congrArg (fun vocab => actual.val ∈ vocab) (vocabulary_widen before after basis query)) ▸ actual.property
    obtain ⟨source, inList, same⟩ := List.mem_map.mp listed
    have found := narrow_for_widened before after solver complete source same
    have exactPoint := Option.get_of_eq_some ready found
    exact (congrArg NarrowedPoint.original exactPoint).symm ▸ inList⟩

private theorem originalVertex_exact (actual : Vertex NewBasis NewQuery) :
    widenPoint before after C (originalVertex before after solver complete basis query actual).val = actual.val :=
  ((narrowPoint before after solver actual.val).get
    (narrow_vertex_exists before after solver complete basis query actual)).exact

/-- Query comparisons are only transported on the finite actual
    vocabulary, using the inverse typed term reading. -/
def widenComparison (oldComparison : DecidableEq (Vertex basis query)) :
    DecidableEq (Vertex NewBasis NewQuery) :=
  fun first next =>
    match oldComparison (originalVertex before after solver complete basis query first)
        (originalVertex before after solver complete basis query next) with
    | .isTrue equal => .isTrue (Subtype.ext
      ((originalVertex_exact before after solver complete basis query first).symm.trans
        ((congrArg (fun point : Vertex basis query => widenPoint before after C point.val) equal).trans
          (originalVertex_exact before after solver complete basis query next))))
    | .isFalse different =>
      .isFalse fun same => different (congrArg (originalVertex before after solver complete basis query) same)


include complete in
theorem widenPoint_injective {first next : Packed (BeforeRows) scope}
    (same : widenPoint before after C first = widenPoint before after C next) : first = next := by
  let read (widened : Packed (AfterRows) scope) : Option (Packed (BeforeRows) scope) :=
    (narrowPoint before after solver widened).map (fun found => found.original)
  have result (old : Packed (BeforeRows) scope) : read (widenPoint before after C old) = some old :=
    congrArg (fun output => output.map (fun data => data.original)) (narrowPoint_round_trip before after solver complete old)
  exact Option.some.inj ((result first).symm.trans ((congrArg read same).trans (result next)))

include complete in
theorem widenedTest_injective {first next : DemandTest (BeforeRows) scope}
    (same : widenedTest before after C first = widenedTest before after C next) : first = next := by
  let read (widened : DemandTest (AfterRows) scope) : Option (DemandTest (BeforeRows) scope) :=
    (narrowTest before after solver widened).map (fun found => found.original)
  have result (old : DemandTest (BeforeRows) scope) : read (widenedTest before after C old) = some old :=
    congrArg (fun output => output.map (fun data => data.original)) (narrowTest_round_trip before after solver complete old)
  exact Option.some.inj ((result first).symm.trans ((congrArg read same).trans (result next)))

private theorem reflect_edge {first next : Packed (AfterRows) scope}
    (read : (first,next) ∈ GuardTransitivity.edges NewBasis) :
    ∃ x y : Packed (BeforeRows) scope, widenPoint before after C x = first ∧ widenPoint before after C y = next ∧
      (x,y) ∈ GuardTransitivity.edges basis := by
  obtain ⟨written, listed, edge⟩ := List.mem_filterMap.mp read
  obtain ⟨source, premise, same⟩ := List.mem_map.mp listed
  subst written
  cases source with
  | defined term => cases edge
  | equal lhs rhs =>
    have endEq : (widenPoint before after C (pack lhs), widenPoint before after C (pack rhs)) = (first,next) :=
      Option.some.inj edge
    exact ⟨pack lhs, pack rhs, congrArg Prod.fst endEq, congrArg Prod.snd endEq,
      List.mem_filterMap.mpr ⟨_, premise, rfl⟩⟩

include complete in
private theorem reflect_path {first next : Packed (AfterRows) scope}
    (read : FiniteGuardPaths.Path (GuardTransitivity.Edge NewBasis) first next) :
    ∃ x y : Packed (BeforeRows) scope, widenPoint before after C x = first ∧ widenPoint before after C y = next ∧
      FiniteGuardPaths.Path (GuardTransitivity.Edge basis) x y := by
  induction read with
  | edge found =>
    rcases found with forward | backward
    · obtain ⟨x,y,xEq,yEq,legal⟩ := reflect_edge before after basis forward
      exact ⟨x,y,xEq,yEq,.edge (Or.inl legal)⟩
    · obtain ⟨y,x,yEq,xEq,legal⟩ := reflect_edge before after basis backward
      exact ⟨x,y,xEq,yEq,.edge (Or.inr legal)⟩
  | trans _ _ first next =>
    obtain ⟨a,b,source,middle,proof⟩ := first
    obtain ⟨c,d,connection,target,another⟩ := next
    have meet := widenPoint_injective before after solver complete (middle.trans connection.symm)
    subst c
    exact ⟨a,d,source,target,.trans proof another⟩

include complete in
theorem known_reflects :
    GuardTransitivity.Known NewBasis NewQuery → GuardTransitivity.Known basis query := by
  cases query with
  | defined term =>
    intro seen
    obtain ⟨origin, listed, equal⟩ := List.mem_map.mp seen
    have original := widenedTest_injective before after solver complete (next := DemandTest.defined term) equal
    subst origin
    exact listed
  | equal lhs rhs =>
    intro seen
    obtain ⟨a,b,first,next,proof⟩ := reflect_path before after solver complete basis seen
    have aEq := widenPoint_injective before after solver complete (next := pack lhs) first
    have bEq := widenPoint_injective before after solver complete (next := pack rhs) next
    change FiniteGuardPaths.Path (GuardTransitivity.Edge basis) (pack lhs) (pack rhs)
    exact bEq ▸ (aEq ▸ proof)


end Tests

def widenedGuard : ∀ {arity : Arity J} (context : Context before.signature arity),
    context.Guard → (typedContext before after context).Guard
  | _, .empty, impossible => impossible.elim
  | _, .extend earlier fields, tag =>
    match (show Sum earlier.Guard {i // (fields i).isSome} from tag) with
    | .inl prior => Sum.inl (widenedGuard earlier prior)
    | .inr next => Sum.inr ⟨next.val, by simpa only [Option.isSome_map] using next.property⟩

theorem originalGuard_round_trip {arity : Arity J} (context : Context before.signature arity) (tag : context.Guard) :
    originalGuard before after context (widenedGuard before after context tag) = tag := by
  induction context with
  | empty => exact tag.elim
  | extend earlier fields ih =>
    rcases tag with (prior | next)
    · exact congrArg Sum.inl (ih prior)
    · rfl

section Support

variable (complete : solver.Complete)
  {arity : Arity J} {context : Context before.signature arity} (original : PrefixSupport C context)

private def comparisonFromRead (query : DemandTest ((Joined).signature.profile C) arity.scope)
    (candidate : Option (NarrowedTest before after query)) :
    Option (DecidableEq (GuardTransitivity.Local.Vertex
      (original.basis.map (widenedTest before after C)) query)) :=
  match candidate with
  | none => none
  | some read =>
    (original.comparison read.original).map fun compare =>
      read.exact ▸ widenComparison before after solver complete original.basis read.original compare

/-- Compile the old support at the widened context. Each local
    comparison uses the exact old reader on the actual vocabulary. -/
def widenSupport : PrefixSupport C (typedContext before after context) where
  basis := original.basis.map (widenedTest before after C)
  written query listed := by
    obtain ⟨oldQuery, oldListed, equal⟩ := List.mem_map.mp listed
    obtain ⟨tag, read⟩ := original.written oldQuery oldListed
    refine ⟨widenedGuard before after context tag, ?_⟩
    have grows := context_test (C := C) before after context (widenedGuard before after context tag)
    rw [originalGuard_round_trip before after, read] at grows
    exact grows.trans equal
  comparison query :=
    comparisonFromRead before after solver complete original query (narrowTest before after solver query)


theorem widened_comparison_availability (query : DemandTest (before.signature.profile C) arity.scope) :
    ((widenSupport before after solver complete original).comparison (widenedTest before after C query)).isSome =
      (original.comparison query).isSome := by
  have comparison := congrArg (comparisonFromRead before after solver complete original
    (widenedTest before after C query)) (narrowTest_round_trip before after solver complete query)
  exact (congrArg Option.isSome comparison).trans Option.isSome_map

/-- The generated policy carries each formerly certified query without
    a caller-supplied transport proof. -/
theorem widenSupport_preserves :
    PreservesQueries before after original (widenSupport before after solver complete original) := by
  apply preserves_of_basis before after original (widenSupport before after solver complete original)
  · intro query present
    exact List.mem_map.mpr ⟨query, present, rfl⟩
  · intro query supported
    exact (widened_comparison_availability before after solver complete original query).trans supported

/-- At an inherited scope, the generated policy is exact for the
    original certified queries and their widenings. -/
theorem widenSupport_exact (query : DemandTest (before.signature.profile C) arity.scope) :
    (widenSupport before after solver complete original).CertifiedQuery (widenedTest before after C query) ↔
      original.CertifiedQuery query := by
  constructor
  · intro proved
    exact ⟨(widened_comparison_availability before after solver complete original query).symm.trans proved.1,
      known_reflects before after solver complete original.basis query proved.2⟩
  · exact widenSupport_preserves before after solver complete original query

end Support

section Policy

variable (complete : solver.Complete)
  (original : Named.Source.GuardPolicy (sig := before.signature) C)
  (added : Named.Source.GuardPolicy (sig := (Table.appendChecked old new sortNames before after).signature) C)

private def earlierFromRead {arity : Arity J} (context : Context (Joined).signature arity)
    (candidate : Option (NarrowedContext before after context)) : PrefixSupport C context :=
  match candidate with
  | none => added.earlier context
  | some read => read.exact ▸ widenSupport before after solver complete (original.earlier read.original)

private def earlierPolicy {arity : Arity J} (context : Context (Joined).signature arity) : PrefixSupport C context :=
  earlierFromRead before after solver complete original added context (narrowContext before after solver context)

private def oldLawFromRead (op : before.signature.Operation)
    (context : Context (Joined).signature (before.signature.head op).inputs)
    (candidate : Option (NarrowedContext before after context)) : PrefixSupport C context :=
  match candidate with
  | none => added.law (Inject op) context
  | some read => read.exact ▸ widenSupport before after solver complete (original.law op read.original)

private def lawPolicy : (op : (Joined).signature.Operation) →
    (context : Context (Joined).signature ((Joined).signature.head op).inputs) → PrefixSupport C context
  | ⟨Sum.inl root, tag⟩, context =>
    oldLawFromRead before after solver complete original added ⟨root,tag⟩ context (narrowContext before after solver context)
  | ⟨Sum.inr root, tag⟩, context => added.law ⟨Sum.inr root,tag⟩ context

/-- The old policy is retained at prefixes entirely in the old
    language. The new policy handles other prefixes and all full
    constructor-law scopes of newly declared operations. -/
def synthesize : Named.Source.GuardPolicy (sig := (Joined).signature) C where
  earlier := earlierPolicy before after solver complete original added
  law := lawPolicy before after solver complete original added

theorem synthesize_earlier {arity : Arity J} (context : Context before.signature arity) :
    (synthesize before after solver complete original added).earlier (typedContext before after context) =
      widenSupport before after solver complete (original.earlier context) := by
  exact congrArg (earlierFromRead before after solver complete original added (typedContext before after context))
    (narrowContext_round_trip before after solver complete context)

theorem synthesize_old_law (op : before.signature.Operation)
    (context : Context before.signature (before.signature.head op).inputs) :
    (synthesize before after solver complete original added).law (Inject op) (typedContext before after context) =
      widenSupport before after solver complete (original.law op context) := by
  rcases op with ⟨root,tag⟩
  exact congrArg (oldLawFromRead before after solver complete original added ⟨root,tag⟩
    (typedContext before after context)) (narrowContext_round_trip before after solver complete context)

theorem synthesize_new_law (op : after.signature.Operation)
    (context : Context (Joined).signature (after.signature.head op).inputs) :
    (synthesize before after solver complete original added).law
      (AppendConstruction.newTyped before after op) context =
      added.law (AppendConstruction.newTyped before after op) context := by
  rcases op with ⟨root,tag⟩
  rfl

theorem synthesize_new_prefix {arity : Arity J} (context : Context (Joined).signature arity)
    (fresh : narrowContext before after solver context = none) :
    (synthesize before after solver complete original added).earlier context = added.earlier context :=
  congrArg (earlierFromRead before after solver complete original added context) fresh

/-- The policy morphism is a theorem of the construction. -/
theorem synthesized_morphism (domains : Signature.Domains before.signature) :
    PolicyMorphism before after domains original (synthesize before after solver complete original added) where
  atPrefix := by
    intro _ arity context _
    rw [synthesize_earlier]
    exact widenSupport_preserves before after solver complete (original.earlier context)
  law op := by
    rw [synthesize_old_law]
    exact widenSupport_preserves before after solver complete (original.law op (domains.context op))

include complete in
private theorem header_eq (header : Table.Checked sortNames (Table.append old new)) :
    (Joined) = header :=
  Option.some.inj ((Table.check_replay sortNames (Table.append old new) solver complete (Joined)).symm.trans
    (Table.check_replay sortNames (Table.append old new) solver complete header))

/-- The exact header replay makes the constructed policy usable by
    the independent compiler, whose header result is dependent. -/
def compilerPolicy (header : Table.Checked sortNames (Table.append old new)) :
    Named.Source.GuardPolicy (sig := header.signature) C :=
  header_eq before after solver complete header ▸ synthesize before after solver complete original added

theorem compilerPolicy_joined :
    compilerPolicy before after solver complete original added (Joined) =
      synthesize before after solver complete original added := rfl

theorem compilerPolicy_morphism (domains : Signature.Domains before.signature) :
    PolicyMorphism before after domains original (compilerPolicy before after solver complete original added (Joined)) :=
  synthesized_morphism before after solver complete original added domains

end Policy

section FullCompiler

variable {sortEq : DecidableEq J.Obj} {raw : Body (J := J) old}
  (additions : Additions (J := J) old new) (complete : solver.Complete)
  (firstPolicy : ∀ header : Table.Checked sortNames old, Named.Source.GuardPolicy (sig := header.signature) C)
  (accepted : Compiled raw sortEq solver firstPolicy)
  (newSupport : Named.Source.GuardPolicy
    (sig := (Table.appendChecked old new sortNames accepted.headers after).signature) C)

local notation "Generated" => compilerPolicy accepted.headers after solver complete
  (firstPolicy accepted.headers) newSupport
local notation "Appended" => Body.append old new raw additions

/-- The original certificate, new fragment readings and new support
    suffice to run the independent append checker. Its exact remaining
    test is the added obligations in the generated policy. -/
theorem compile_iff_added
    (newReads : (NewRead.check accepted.headers after additions sortEq solver).isSome) :
    ∃ scope : ScopedPackage accepted.headers after additions sortEq solver raw,
      ((Independent.check (Appended) sortEq solver Generated).isSome ↔ AddedGuards scope Generated) ∧
      ∀ _ : AddedGuards scope Generated, ∃ guards,
        Independent.check (Appended) sortEq solver Generated = some (scope.accept Generated guards) :=
  append_from_checked_original after sortEq solver raw additions Generated complete firstPolicy accepted newReads
    (compilerPolicy_morphism accepted.headers after solver complete (firstPolicy accepted.headers) newSupport
      accepted.result.named.domains)

end FullCompiler

end PolicyConstruction
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
