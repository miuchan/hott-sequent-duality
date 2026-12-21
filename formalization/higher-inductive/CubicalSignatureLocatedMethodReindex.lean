import CubicalSignatureOutputLocatedMethodDriver
import CubicalSignatureDeclarationInferenceReindex
import CubicalSignatureOutputOperandTupleReindex

namespace NatCubical.Glue.Sections.SignatureLocatedMethodReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureGeneratedComputations
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ValueRelation)
open SignatureDeclarationInferenceReindex (SiteReplay)
open SignatureLexicalTypeClosure (Value)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureOutputInheritedMethodReader (Printing)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureIntrinsicBoundaries (Symbolic Local)
open SignatureSymbolicClosures (Closure visible)
open SignatureLocatedMethodReader (readAt readCall routedLocation)
open SignatureLocatedBasedMethod (ScopedOperand)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  (printing : Printing current.stage)

set_option hygiene false in
local notation "Registry" => printing.registry current.stage

variable {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {written : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw Registry))}
  (initial : State.{u} Value) (locations : Index → Location current (registry := Registry) written)

set_option hygiene false in
local notation "Place" state:arg position:arg => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current state locations position

variable (requests : ∀ position (located : Place initial position),
  Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (profiles : Profiles current initial locations requests)

set_option hygiene false in
local notation "SitesAt" state:arg reqs:arg prof:arg => sites current state locations reqs prof
set_option hygiene false in
local notation "Sites" => SitesAt initial requests profiles
set_option hygiene false in
local notation "Pair" site:arg parent:arg => generatedPair site parent
set_option hygiene false in
local notation "Expanded" site:arg => withCompanions site
set_option hygiene false in
local notation "Joined" site:arg => Allocated.appendedHeader (Token := Token) (Expanded site) current.stage.compiled.headers
set_option hygiene false in
local notation "Variables" site:arg parent:arg spelling:arg =>
  SignatureAppendedComputationGuards.variables current.stage (Expanded site) (Pair site parent) spelling
set_option hygiene false in
local notation "HeadAt" site:arg child:arg =>
  (Joined site).signature.head (Allocated.appended_reference (Token := Token) (Expanded site) current.stage.compiled.headers (.inl child)).val

variable (parent : BetaSites (Sites)) (spelling : NamesAtBeta (Token := Token) (Expanded (Sites)) (Pair (Sites) parent))
  (entries : List (Option (Closure (Joined (Sites)) (Variables (Sites) parent spelling))))
  {node : Occurrence Registry}
  (position : Position (Pair (Sites) parent).method node.raw)

set_option hygiene false in
local notation "Locals" site:arg pos:arg names:arg stack:arg => visible (Joined site) (Variables site pos names) stack

/-- A child is available exactly when its full declaration address
agrees and every retained input has a typed read in the active stack. -/
theorem readAt_available (child : Index) :
    (readAt current printing initial locations requests profiles parent spelling entries child node position).isSome ↔
      routedLocation current printing initial locations requests profiles parent node position = locations child ∧
      ∀ slot : (HeadAt (Sites) child).inputs.scope.Variable,
        Nonempty (ScopedOperand current printing initial locations requests profiles child
          (Locals (Sites) parent spelling entries) slot) := by
  classical
  unfold readAt
  by_cases route : routedLocation current printing initial locations requests profiles parent node position = locations child
  · rw [dite_eq_left route]
    simp only [Option.isSome_map, true_and, route]
    exact SignatureLocatedBasedMethod.readScopedOperands_iff current printing initial locations requests profiles child _
  · simp [route]

private theorem choose_same {p q : Index → Prop} (same : ∀ i, p i ↔ q i)
    (first : ∃ i, p i) (next : ∃ i, q i) : Classical.choose first = Classical.choose next := by
  have equal := funext fun i => propext (same i)
  cases equal
  rfl

variable (next : State.{u} Value)
  (nextRequests : ∀ position (located : Place next position),
    Request sorts current.carrier VarLabel located.val.1 located.val.2)
  (nextProfiles : Profiles current next locations nextRequests)

set_option hygiene false in
local notation "NewSites" => SitesAt next nextRequests nextProfiles

variable (nextParent : BetaSites (NewSites))
  (nextSpelling : NamesAtBeta (Token := Token) (Expanded (NewSites)) (Pair (NewSites) nextParent))
  (nextEntries : List (Option (Closure (Joined (NewSites)) (Variables (NewSites) nextParent nextSpelling))))
  (nextPosition : Position (Pair (NewSites) nextParent).method node.raw)

private theorem descendant_same_address
    (first later : Location current (registry := Registry) written)
    {center motive method nextCenter nextMotive nextMethod : SignatureCompleteTerms.Raw Registry}
    (firstSource : first.source = .jBeta center motive method)
    (nextSource : later.source = .jBeta nextCenter nextMotive nextMethod)
    (found : Position method node.raw) (reached : Position nextMethod node.raw)
    (same : first = later) (relative : HEq found reached) :
    SignatureLocatedBasedMethod.descendantLocation current first node firstSource found =
      SignatureLocatedBasedMethod.descendantLocation current later node nextSource reached := by
  cases same
  obtain ⟨rfl, rfl, rfl⟩ := Occurrence.jBeta.inj (firstSource.symm.trans nextSource)
  cases eq_of_heq relative
  rfl

theorem parent_method_preserved (same : parent.val = nextParent.val) :
    (Pair (Sites) parent).method = (Pair (NewSites) nextParent).method :=
  (Occurrence.jBeta.inj
    ((SignatureLocatedMethodReader.parent_source current printing initial locations requests profiles parent).symm.trans
      ((congrArg (fun index => (locations index).source) same).trans
        (SignatureLocatedMethodReader.parent_source current printing next locations nextRequests nextProfiles nextParent)))).2.2

/-- The earlier reader's admissibility test depends on the same
written method at the corresponding beta addresses. -/
theorem noFiniteCall_preserved (same : parent.val = nextParent.val) :
    NoFiniteCall (Pair (Sites) parent).method ↔ NoFiniteCall (Pair (NewSites) nextParent).method :=
  (congrArg NoFiniteCall (parent_method_preserved current printing initial locations requests profiles parent
    next nextRequests nextProfiles nextParent same)).to_iff

/-- The routed location preserves the full declaration address and
typed position, including when identical terms occur at other paths. -/
theorem routedLocation_reindex (same : parent.val = nextParent.val) (relative : HEq position nextPosition) :
    routedLocation current printing initial locations requests profiles parent node position =
      routedLocation current printing next locations nextRequests nextProfiles nextParent node nextPosition :=
  descendant_same_address current printing (locations parent.val) (locations nextParent.val) _ _ _ _
    (congrArg locations same) relative

/-- On the actual two located searches, an equal routed address and
corresponding typed input availability preserve every successful index. -/
theorem readAt_reindex
    (route : routedLocation current printing initial locations requests profiles parent node position =
      routedLocation current printing next locations nextRequests nextProfiles nextParent node nextPosition)
    (inputs : ∀ child,
      (∀ slot : (HeadAt (Sites) child).inputs.scope.Variable, Nonempty
        (ScopedOperand current printing initial locations requests profiles child (Locals (Sites) parent spelling entries) slot)) ↔
      (∀ slot : (HeadAt (NewSites) child).inputs.scope.Variable, Nonempty
        (ScopedOperand current printing next locations nextRequests nextProfiles child (Locals (NewSites) nextParent nextSpelling nextEntries) slot)))
    (child : Index) :
    (readAt current printing initial locations requests profiles parent spelling entries child node position).isSome ↔
    (readAt current printing next locations nextRequests nextProfiles nextParent nextSpelling nextEntries child node nextPosition).isSome := by
  rw [readAt_available, readAt_available, route]
  exact and_congr_right fun _ => inputs child

/-- Equal availability of the actual location candidates preserves
both the selected child index and rejection, including when more than
one candidate names the same source address. -/
theorem readCall_reindex
    (each : ∀ child,
      (readAt current printing initial locations requests profiles parent spelling entries child node position).isSome ↔
      (readAt current printing next locations nextRequests nextProfiles nextParent nextSpelling nextEntries child node nextPosition).isSome) :
    (readCall current printing initial locations requests profiles parent spelling node position entries).map Sigma.fst =
      (readCall current printing next locations nextRequests nextProfiles nextParent nextSpelling node nextPosition nextEntries).map Sigma.fst := by
  classical
  unfold readCall
  dsimp only
  by_cases present : ∃ child, (readAt current printing initial locations requests profiles parent spelling entries child node position).isSome
  · let reaches := fun child => (readAt current printing next locations nextRequests nextProfiles nextParent nextSpelling nextEntries child node nextPosition).isSome
    have found : ∃ child, reaches child :=
      ⟨Classical.choose present, (each _).mp (Classical.choose_spec present)⟩
    rw [dite_eq_left present, dite_eq_left found]
    exact congrArg some (choose_same each present found)
  · have missing : ¬ ∃ child,
      (readAt current printing next locations nextRequests nextProfiles nextParent nextSpelling nextEntries child node nextPosition).isSome :=
      fun ⟨child, hit⟩ => present ⟨child, (each child).mpr hit⟩
    rw [dite_eq_right present, dite_eq_right missing]
    rfl

section Origins

variable {agrees : ValueRelation.{u}}
  (compared : ∀ child, SiteReplay current environment external full supplier output agrees initial next
    locations requests nextRequests (profiles child) (nextProfiles child))

def moveSlot {first next : Arity J} (same : first = next) (slot : first.scope.Variable) : next.scope.Variable :=
  cast (congrArg (fun arity : Arity J => arity.scope.Variable) same) slot

private theorem moveSlot_comp {a b c : Arity J} (ab : a = b) (bc : b = c) (slot : a.scope.Variable) :
    moveSlot bc (moveSlot ab slot) = moveSlot (ab.trans bc) slot := by
  cases ab
  cases bc
  rfl

private theorem moveSlot_back {first next : Arity J} (same : first = next) (slot : next.scope.Variable) :
    moveSlot same (moveSlot same.symm slot) = slot := by
  cases same
  rfl

private theorem moveSlot_grade {first next : Arity J} (same : first = next) (slot : first.scope.Variable) :
    (first.scope.sort slot, first.scope.cube slot) =
      (next.scope.sort (moveSlot same slot), next.scope.cube (moveSlot same slot)) := by
  cases same
  rfl

include compared in
theorem childHead_exact (child : Index) : HeadAt (Sites) child = HeadAt (NewSites) child := by
  let proofAt := fun i => (compared i).allocation
  have heads := SignatureOutputSiteAllocationReindex.appended_head_eq (Sites) (NewSites) proofAt
    (Token := Token) current.stage.compiled.headers (.inl child)
  rw (config := { transparency := .default })
    [SignatureOutputSiteAllocationReindex.address_original (Sites) (NewSites) proofAt child] at heads
  exact heads.symm

/-- A joined operation's typed slot is moved with the exact emitted
arity. The retained lexical origin survives the actual request rerun. -/
theorem childSourceIndex_reindex (child : Index) (slot : (HeadAt (Sites) child).inputs.scope.Variable) :
    let same := congrArg Head.inputs (childHead_exact current printing initial locations requests profiles
      next nextRequests nextProfiles compared child)
    SignatureGeneratedBasedMethods.sourceIndex current printing next locations nextRequests nextProfiles child (moveSlot same slot) =
      SignatureGeneratedBasedMethods.sourceIndex current printing initial locations requests profiles child slot := by
  dsimp only
  let selected := compared child
  let adjusted := selected.data.checked
  let firstArity : (HeadAt (Sites) child).inputs = (profiles child).2.site.parameters.inputs :=
    congrArg Head.inputs (Allocated.appended_head_exact (Token := Token) (Expanded (Sites))
      current.stage.compiled.headers (.inl child))
  let newArity : (HeadAt (NewSites) child).inputs = (nextProfiles child).2.site.parameters.inputs :=
    congrArg Head.inputs (Allocated.appended_head_exact (Token := Token) (Expanded (NewSites))
      current.stage.compiled.headers (.inl child))
  let oldSlot := moveSlot firstArity slot
  let newSlot := selected.data.targetSlot oldSlot
  have origin := selected.data.targetSlot_origin oldSlot
  have transport_checked (actual : (nextRequests child (nextProfiles child).1).Checked)
      (checked : adjusted = actual) :
      actual.trace.final.origin (actual.trace.rawSlot
        (moveSlot (congrArg (fun check => check.site.parameters.inputs) checked) newSlot)) =
        (profiles child).2.trace.final.origin ((profiles child).2.trace.rawSlot oldSlot) := by
    cases checked
    exact origin
  change (nextProfiles child).2.trace.final.origin
      ((nextProfiles child).2.trace.rawSlot (moveSlot newArity (moveSlot _ slot))) = _
  rw (config := { transparency := .default }) [moveSlot_comp]
  have exactSlot :
      moveSlot (congrArg (fun check => check.site.parameters.inputs) selected.selected) newSlot =
        moveSlot ((congrArg Head.inputs (childHead_exact current printing initial locations requests profiles
          next nextRequests nextProfiles compared child)).trans newArity) slot := by
    change moveSlot _ (moveSlot selected.data.arity_exact (moveSlot firstArity slot)) = _
    rw (config := { transparency := .default }) [moveSlot_comp, moveSlot_comp]
  exact exactSlot ▸ transport_checked _ selected.selected

/-- A captured stack may be represented in a transported header.
Availability remembers the exact lexical index, sort and cube of
the ordinary symbolic closure visible there. -/
def visibleAt {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
    {header : Table.Checked sorts table} {scope : DemandScope.{m,m,m} J}
    {names : Names VarLabel scope.Variable} (locals : List (Option (Local header names)))
    (index : Nat) (i : J.Obj) (d : Nat) : Prop :=
  ∃ body : Symbolic header names i d, locals[index]? = some (some ⟨i, d, body⟩)

private theorem scopedOperand_iff (child : Index) (slot : (HeadAt (Sites) child).inputs.scope.Variable) :
    Nonempty (ScopedOperand current printing initial locations requests profiles child
      (Locals (Sites) parent spelling entries) slot) ↔
    visibleAt (Locals (Sites) parent spelling entries)
      (SignatureGeneratedBasedMethods.sourceIndex current printing initial locations requests profiles child slot)
      ((HeadAt (Sites) child).inputs.scope.sort slot)
      ((HeadAt (Sites) child).inputs.scope.cube slot) := by
  exact ⟨fun ⟨operand⟩ => ⟨operand.body, operand.found⟩, fun ⟨body, found⟩ => ⟨⟨body, found⟩⟩⟩

include compared in
/-- The exact typed origin alignment reduces the operand check to the
correspondence of visible stack grades. It applies to arbitrary
dependent arities. -/
theorem readAt_reindex_of_visible
    (route : routedLocation current printing initial locations requests profiles parent node position =
      routedLocation current printing next locations nextRequests nextProfiles nextParent node nextPosition)
    (stack : ∀ index i d, visibleAt (Locals (Sites) parent spelling entries) index i d ↔
      visibleAt (Locals (NewSites) nextParent nextSpelling nextEntries) index i d)
    (child : Index) :
    (readAt current printing initial locations requests profiles parent spelling entries child node position).isSome ↔
    (readAt current printing next locations nextRequests nextProfiles nextParent nextSpelling nextEntries child node nextPosition).isSome := by
  apply readAt_reindex current printing initial locations requests profiles parent spelling entries position
    next nextRequests nextProfiles nextParent nextSpelling nextEntries nextPosition route _ child
  intro child
  let arities := congrArg Head.inputs
    (childHead_exact current printing initial locations requests profiles next nextRequests nextProfiles compared child)
  have each (slot : (HeadAt (Sites) child).inputs.scope.Variable) :
      Nonempty (ScopedOperand current printing initial locations requests profiles child
        (Locals (Sites) parent spelling entries) slot) ↔
      Nonempty (ScopedOperand current printing next locations nextRequests nextProfiles child
        (Locals (NewSites) nextParent nextSpelling nextEntries) (moveSlot arities slot)) := by
    rw [scopedOperand_iff, scopedOperand_iff]
    have origin := childSourceIndex_reindex current printing initial locations requests profiles next
      nextRequests nextProfiles compared child slot
    have grade := moveSlot_grade arities slot
    rw [origin]
    have exactGrade := congrArg (fun (grade : J.Obj × Nat) =>
      visibleAt (Locals (NewSites) nextParent nextSpelling nextEntries)
        (SignatureGeneratedBasedMethods.sourceIndex current printing initial locations requests profiles child slot)
        grade.1 grade.2) grade
    exact (stack _ _ _).trans exactGrade.to_iff
  exact ⟨fun old slot => moveSlot_back arities slot ▸ (each (moveSlot arities.symm slot)).mp (old _),
    fun later slot => (each slot).mpr (later _)⟩

include compared in
/-- A full recheck of the located child returns the same selected
index from the two actual inferred profile families. -/
theorem readCall_reindex_of_visible
    (route : routedLocation current printing initial locations requests profiles parent node position =
      routedLocation current printing next locations nextRequests nextProfiles nextParent node nextPosition)
    (stack : ∀ index i d, visibleAt (Locals (Sites) parent spelling entries) index i d ↔
      visibleAt (Locals (NewSites) nextParent nextSpelling nextEntries) index i d) :
    (readCall current printing initial locations requests profiles parent spelling node position entries).map Sigma.fst =
      (readCall current printing next locations nextRequests nextProfiles nextParent nextSpelling node nextPosition nextEntries).map Sigma.fst :=
  readCall_reindex current printing initial locations requests profiles parent spelling entries position
    next nextRequests nextProfiles nextParent nextSpelling nextEntries nextPosition
    (readAt_reindex_of_visible current printing initial locations requests profiles parent spelling entries position
      next nextRequests nextProfiles nextParent nextSpelling nextEntries nextPosition compared route stack)


end Origins

section SameHeader

open SignatureLocatedClosureDispatch (BaseReader LeafReader CallReader FiniteNumberingReader Dispatches Supported
  LocatedFiniteCall compile compile_iff compile_body_reindex)

variable {Root Label : Type m} {table : Table SortLabel VarLabel Token Root Label}
  (header : Table.Checked sorts table) {scope : DemandScope.{m,m,m} J}
  (names : Names VarLabel scope.Variable) {native : InterleavedSignature J}
  (registry : HeadResolution.Registry native) (root : SignatureCompleteTerms.Raw registry)

set_option hygiene false in
local notation "Stack" => List (Option (Closure header names))

variable (firstBase nextBase : BaseReader header names registry root)
  (firstLeaf nextLeaf : LeafReader header names registry root)

/-- Correspondence of the two actual callback reads used by located
dispatch after the header and its retained names have been aligned. -/
structure CallbackReplay : Prop where
  ordinary : ∀ {node} (position : Position root node) (entries : Stack) {closure},
    NoFiniteCall node → firstBase position entries = some closure → nextBase position entries = some closure
  selected : ∀ occurrence (position : Position root occurrence.raw) (entries : Stack) {closure},
    firstLeaf occurrence position entries = some closure → nextLeaf occurrence position entries = some closure

variable {header names registry root firstBase nextBase firstLeaf nextLeaf}
  (replay : CallbackReplay header names registry root firstBase nextBase firstLeaf nextLeaf)
  {calls : CallReader header registry} {numbering : FiniteNumberingReader registry}
  {raw : SignatureCompleteTerms.Raw registry} {position : Position root raw}
  {entries : Stack}

/-- Compare the numbering only where the source dispatch actually
reads a finite constructor at a position in this written method. -/
def NumberingReplay (calls : CallReader header registry)
    (first next : FiniteNumberingReader registry) (root : SignatureCompleteTerms.Raw registry) : Prop :=
  ∀ {head labels count} {written : Fin count → SignatureCompleteTerms.Raw registry}
    {path : Position root (.finiteCall head labels count written)} (found : LocatedFiniteCall calls first path),
    next.read found.selected found.found count = some found.numbering

theorem NumberingReplay.refl (calls : CallReader header registry) (finite : FiniteNumberingReader registry)
    (root : SignatureCompleteTerms.Raw registry) : NumberingReplay calls finite finite root :=
  fun found => found.numbered

variable {nextNumbering : FiniteNumberingReader registry}

include replay in
/-- Replay the actual scoped rules at the same typed header. Each
selected leaf is replayed in its active stack. Calls keep their typed
operands and finite calls keep the exact callback slot numbering. -/
theorem dispatch_replay_numbered (numbered : NumberingReplay calls numbering nextNumbering root)
    {closure : Closure header names}
    (first : Dispatches header names registry root firstBase firstLeaf position entries closure calls numbering) :
    Dispatches header names registry root nextBase nextLeaf position entries closure calls nextNumbering := by
  induction first with
  | localVar found => exact .localVar found
  | unchanged clean found => exact .unchanged clean (replay.ordinary _ _ clean found)
  | based found => exact .based (replay.selected _ _ _ found)
  | letE _ _ binding body => exact .letE (binding numbered) (body numbered)
  | letUnrepresented _ body => exact .letUnrepresented (body numbered)
  | positiveApply _ _ read cut fn arg => exact .positiveApply (fn numbered) (arg numbered) read cut
  | externalApply _ cut fn => exact .externalApply (fn numbered) cut
  | externalLargeApply _ cut fn => exact .externalLargeApply (fn numbered) cut
  | call call terms _ reads children => exact .call call terms (fun slot => children slot numbered) reads
  | finiteCall call terms _ reads children =>
    exact .finiteCall { call with numbered := numbered call } terms (fun slot => children slot numbered) reads
  | refl _ settled child => exact .refl (child numbered) settled

include replay in
theorem dispatch_replay {closure : Closure header names}
    (first : Dispatches header names registry root firstBase firstLeaf position entries closure calls numbering) :
    Dispatches header names registry root nextBase nextLeaf position entries closure calls numbering :=
  dispatch_replay_numbered replay (NumberingReplay.refl calls numbering root) first

/-- The replay carries the same checked ordinary body through readback,
with no premise about equality of the compiler's returned witnesses. -/
def replaySupported_numbered (numbered : NumberingReplay calls numbering nextNumbering root) {i : J.Obj} {d : Nat}
    (first : Supported header names registry root firstBase firstLeaf position entries i d calls numbering) :
    Supported header names registry root nextBase nextLeaf position entries i d calls nextNumbering :=
  ⟨first.closure, dispatch_replay_numbered replay numbered first.derives, first.body, first.readback⟩

def replaySupported {i : J.Obj} {d : Nat}
    (first : Supported header names registry root firstBase firstLeaf position entries i d calls numbering) :
    Supported header names registry root nextBase nextLeaf position entries i d calls numbering :=
  replaySupported_numbered replay (NumberingReplay.refl calls numbering root) first

include replay in
theorem compile_available_reindex
    (back : CallbackReplay header names registry root nextBase firstBase nextLeaf firstLeaf) {i : J.Obj} {d : Nat} :
    (compile header names registry root firstBase firstLeaf position entries i d calls numbering).isSome ↔
    (compile header names registry root nextBase nextLeaf position entries i d calls numbering).isSome := by
  rw [compile_iff header names registry root firstBase firstLeaf position entries i d calls numbering,
    compile_iff header names registry root nextBase nextLeaf position entries i d calls numbering]
  exact ⟨fun ⟨found⟩ => ⟨replaySupported replay found⟩, fun ⟨found⟩ => ⟨replaySupported back found⟩⟩

include replay in
/-- Bidirectional replay of the callbacks preserves the whole predicate
of allowable bodies, so the actual compiler selects the same body. -/
theorem compile_body_reindex_numbered
    (back : CallbackReplay header names registry root nextBase firstBase nextLeaf firstLeaf)
    (numbered : NumberingReplay calls numbering nextNumbering root)
    (backNumbered : NumberingReplay calls nextNumbering numbering root) {i : J.Obj} {d : Nat} :
    (compile header names registry root firstBase firstLeaf position entries i d calls numbering).map
        SignatureLocatedClosureDispatch.SupportedBy.body =
      (compile header names registry root nextBase nextLeaf position entries i d calls nextNumbering).map
        SignatureLocatedClosureDispatch.SupportedBy.body := by
  apply compile_body_reindex header names registry root firstBase firstLeaf position entries i d calls numbering
    nextBase nextLeaf position entries calls nextNumbering
  intro body
  constructor
  · rintro ⟨supported, exactBody⟩
    exact ⟨replaySupported_numbered replay numbered supported, exactBody⟩
  · rintro ⟨supported, exactBody⟩
    exact ⟨replaySupported_numbered back backNumbered supported, exactBody⟩

include replay in
theorem compile_body_reindex_of_callbacks
    (back : CallbackReplay header names registry root nextBase firstBase nextLeaf firstLeaf) {i : J.Obj} {d : Nat} :
    (compile header names registry root firstBase firstLeaf position entries i d calls numbering).map
        SignatureLocatedClosureDispatch.SupportedBy.body =
      (compile header names registry root nextBase nextLeaf position entries i d calls numbering).map
        SignatureLocatedClosureDispatch.SupportedBy.body :=
  compile_body_reindex_numbered replay back (NumberingReplay.refl calls numbering root)
    (NumberingReplay.refl calls numbering root)

section Selected

variable {occurrence : Occurrence registry} {atNode : Position root occurrence.raw}
  {settled : Local header names}

private theorem occurrence_of_raw {original next : Occurrence registry}
    (same : original.raw = next.raw) : original = next :=
  Option.some.inj ((Occurrence.read_raw original).symm.trans
    ((congrArg Occurrence.read same).trans (Occurrence.read_raw next)))

/-- At a J or beta node whose old symbolic reader declines, the
accepted located body has to use the child chosen at this exact path. -/
theorem dispatch_based_exact
    (declined : firstBase atNode entries = none)
    (selected : firstLeaf occurrence atNode entries = some settled)
    {closure : Closure header names}
    (found : Dispatches header names registry root firstBase firstLeaf atNode entries closure calls numbering) :
    closure = .direct settled.2.2 := by
  have detect {node : SignatureCompleteTerms.Raw registry} {path : Position root node}
      {value : Closure header names}
      (reading : Dispatches header names registry root firstBase firstLeaf path entries value calls numbering)
      (shape : node = occurrence.raw) (same : HEq path atNode) : value = .direct settled.2.2 := by
    cases reading with
    | unchanged _ fallback =>
      cases shape
      cases eq_of_heq same
      have impossible := declined.symm.trans fallback
      cases impossible
    | @based _ _ other _ _ looked =>
      cases occurrence_of_raw shape
      cases eq_of_heq same
      cases Option.some.inj (looked.symm.trans selected)
      rfl
    | localVar | letE | letUnrepresented | positiveApply | externalApply | externalLargeApply | call | finiteCall | refl =>
      cases occurrence <;> cases shape
  exact detect found rfl HEq.rfl

private theorem packed_body_heq {i j : J.Obj} {d e : Nat}
    {left : Symbolic header names i d} {right : Symbolic header names j e}
    (same : (⟨i, d, left⟩ : Local header names) = ⟨j, e, right⟩) : HEq left right := by
  have exactSort := congrArg Sigma.fst same
  cases exactSort
  exact (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj same).2)).2

theorem supported_based_body_exact {i : J.Obj} {d : Nat}
    (declined : firstBase atNode entries = none)
    (selected : firstLeaf occurrence atNode entries = some settled)
    (returned : Supported header names registry root firstBase firstLeaf atNode entries i d calls numbering) :
    HEq returned.body settled.2.2 := by
  have closure := dispatch_based_exact declined selected returned.derives
  have normal := returned.readback
  rw [closure] at normal
  have body := Option.some.inj normal
  exact packed_body_heq body.symm

end Selected

end SameHeader

end
end NatCubical.Glue.Sections.SignatureLocatedMethodReindex
