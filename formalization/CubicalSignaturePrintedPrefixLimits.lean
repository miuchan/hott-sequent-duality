import CubicalSignaturePrintedDependentChains

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains.PrintedPrefixLimits

open LedgerIteration
open AppendConstruction
open FiniteRawScope
open NumericWrittenBody.SparseWrittenDomains (TextModule)

universe m

/-- At successor depth there is exactly one more qualifier. No
    clause syntax or future namespace depends on a proof of acceptance. -/
def NamesAt (Initial Fresh : Type m) : Nat → Type m
  | 0 => Initial
  | n+1 => NamesAt Initial Fresh n ⊕ Fresh

def namesEq {Initial Fresh : Type m} [DecidableEq Initial] [DecidableEq Fresh] :
    ∀ n, DecidableEq (NamesAt Initial Fresh n)
  | 0 => inferInstanceAs (DecidableEq Initial)
  | n+1 =>
    letI : DecidableEq (NamesAt Initial Fresh n) := namesEq (Initial := Initial) (Fresh := Fresh) n
    inferInstanceAs (DecidableEq (NamesAt Initial Fresh n ⊕ Fresh))

structure Block (Label Var Token Initial Fresh : Type m) (n : Nat) where
  size : Nat
  header : Header Label Var Token Fresh size
  body : TextModule (Label := Label) (Var := Var) (Token := Token) (Root := NamesAt Initial Fresh (n+1))

section Compiler

variable {Label Var Token Initial Fresh : Type m} {S : DirectedStages.{m}}
  [DecidableEq Label] [DecidableEq Var] [DecidableEq Token] [DecidableEq Initial] [DecidableEq Fresh]
  (raw : NumericSortCompiler.Table Label) (bounded : raw.InBounds) (laws : (raw.restore bounded).Laws)
  (C : DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws))
  (start : State (Var := Var) (Token := Token) raw bounded laws C Initial)
  (blocks : ∀ n, Block Label Var Token Initial Fresh n)

abbrev At (n : Nat) :=
  letI := namesEq (Initial := Initial) (Fresh := Fresh) n
  State (Var := Var) (Token := Token) raw bounded laws C (NamesAt Initial Fresh n)

def stageAt {n : Nat} (state : At (Initial := Initial) (Fresh := Fresh) (Var := Var) (Token := Token) raw bounded laws C n) :=
  letI := namesEq (Initial := Initial) (Fresh := Fresh) n
  state.stage raw bounded laws C

set_option hygiene false in
local notation "StateAt" => At (Initial := Initial) (Fresh := Fresh) (Var := Var) (Token := Token) raw bounded laws C
set_option hygiene false in
local notation "StageAt" => stageAt (Initial := Initial) (Fresh := Fresh) raw bounded laws C

omit [DecidableEq Var] [DecidableEq Token] in
private theorem concat_length
    {a b c : AdaptiveSequential.Stage (VarLabel := Var) (Token := Token) C
      (raw.restore bounded).sortReader (raw.restore bounded).sortEquality}
    (earlier : RelativeCompilation.History a b) (next : RelativeCompilation.History b c) :
    (earlier.concat next).length = earlier.length + next.length := by
  induction earlier with
  | stop => exact (Nat.zero_add _).symm
  | prepend fresh accepted tail ih =>
    change (tail.concat next).length + 1 = (tail.length + 1) + next.length
    rw [ih next]
    omega

/-- A prefix certificate includes the actual source history, and its
    checked length is the number of written blocks traversed. -/
structure Prefix (n : Nat) where
  state : StateAt n
  history : RelativeCompilation.History (start.stage raw bounded laws C) (StageAt state)
  depth : history.length = n

namespace Prefix

variable {n : Nat} (prior : Prefix (Fresh := Fresh) raw bounded laws C start n)
  (block : Block Label Var Token Initial Fresh n)

abbrev Next :=
  letI := namesEq (Initial := Initial) (Fresh := Fresh) n
  State.AcceptedNext raw bounded laws C prior.state block.header block.body

def executeNext : Option (prior.Next raw bounded laws C start block) :=
  letI := namesEq (Initial := Initial) (Fresh := Fresh) n
  prior.state.executeNext raw bounded laws C block.header block.body

def nextHistory (accepted : prior.Next raw bounded laws C start block) :=
  letI := namesEq (Initial := Initial) (Fresh := Fresh) n
  RelativeCompilation.History.prepend
    (prior.state.addedLayouts raw bounded laws C block.header accepted.parsed) accepted.compiled
    RelativeCompilation.History.stop

def extend (accepted : prior.Next raw bounded laws C start block) :
    Prefix (Fresh := Fresh) raw bounded laws C start (n+1) :=
  letI := namesEq (Initial := Initial) (Fresh := Fresh) n
  let next := prior.state.advance raw bounded laws C block.header accepted.parsed accepted.compiled
  ⟨next, prior.history.concat (prior.nextHistory raw bounded laws C start block accepted), by
    exact (concat_length raw bounded laws C prior.history _).trans (congrArg (· + 1) prior.depth)⟩

end Prefix

/-- Execute any finite prefix of the same independently written
    countable source, stopping at the first failure. -/
def execute : ∀ n, Option (Prefix (Fresh := Fresh) raw bounded laws C start n)
  | 0 => some ⟨start, .stop, rfl⟩
  | n+1 => do
    let prior ← execute n
    let accepted ← prior.executeNext raw bounded laws C start (blocks n)
    return prior.extend raw bounded laws C start (blocks n) accepted

theorem execute_successor (n : Nat)
    (prior : Prefix (Fresh := Fresh) raw bounded laws C start n)
    (readPrior : execute raw bounded laws C start blocks n = some prior)
    (accepted : prior.Next raw bounded laws C start (blocks n))
    (readNext : prior.executeNext raw bounded laws C start (blocks n) = some accepted) :
    execute raw bounded laws C start blocks (n+1) =
      some (prior.extend raw bounded laws C start (blocks n) accepted) := by
  rw [execute, readPrior]
  change (prior.executeNext raw bounded laws C start (blocks n)).bind _ = _
  rw [readNext]
  rfl

theorem successor_iff (n : Nat) :
    (execute raw bounded laws C start blocks (n+1)).isSome ↔
      ∃ prior : Prefix (Fresh := Fresh) raw bounded laws C start n,
        execute raw bounded laws C start blocks n = some prior ∧
        (prior.executeNext raw bounded laws C start (blocks n)).isSome := by
  constructor
  · intro accepts
    have found := (Option.some_get accepts).symm
    change ((execute raw bounded laws C start blocks n).bind fun prior =>
      (prior.executeNext raw bounded laws C start (blocks n)).bind (fun accepted =>
        some (prior.extend raw bounded laws C start (blocks n) accepted))) = _ at found
    obtain ⟨prior, checked, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨accepted, read, _⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨prior, checked, Option.isSome_of_eq_some read⟩
  · rintro ⟨prior, checked, accepts⟩
    exact Option.isSome_of_eq_some (execute_successor raw bounded laws C start blocks n prior checked
      ((prior.executeNext raw bounded laws C start (blocks n)).get accepts) (Option.some_get accepts).symm)

theorem earlier_success {n k : Nat} (ordered : n ≤ k)
    (accepted : (execute raw bounded laws C start blocks k).isSome) :
    (execute raw bounded laws C start blocks n).isSome := by
  induction ordered with
  | refl => exact accepted
  | @step depth _ ih =>
    obtain ⟨_, selected, _⟩ := (successor_iff raw bounded laws C start blocks depth).mp accepted
    exact ih (Option.isSome_of_eq_some selected)

set_option hygiene false in
local notation "Pfx" => Prefix (Fresh := Fresh) raw bounded laws C start

/-- A suffix is witnessed by the literal compiler history that
    precedes it, rather than by a new typed containment premise. -/
structure Extension {n k : Nat} (first : Pfx n) (next : Pfx k) where
  extra : RelativeCompilation.History (StageAt first.state) (StageAt next.state)
  exactPrefix : first.history.concat extra = next.history

namespace Extension

variable {i j k : Nat} {first : Pfx i} {middle : Pfx j} {last : Pfx k}

omit [DecidableEq Var] [DecidableEq Token] in
private theorem concat_stop
    {a b : AdaptiveSequential.Stage (VarLabel := Var) (Token := Token) C
      (raw.restore bounded).sortReader (raw.restore bounded).sortEquality}
    (before : RelativeCompilation.History a b) :
    before.concat RelativeCompilation.History.stop = before := by
  induction before with
  | stop => rfl
  | prepend fresh accepted rest ih =>
    exact congrArg (RelativeCompilation.History.prepend fresh accepted) ih

def identity (current : Pfx i) : Extension raw bounded laws C start current current :=
  ⟨.stop, concat_stop raw bounded laws C current.history⟩

def comp (one : Extension raw bounded laws C start first middle)
    (next : Extension raw bounded laws C start middle last) :
    Extension raw bounded laws C start first last :=
  ⟨one.extra.concat next.extra, (RelativeCompilation.History.concat_assoc first.history one.extra next.extra).symm.trans
    ((congrArg (fun earlier => earlier.concat next.extra) one.exactPrefix).trans next.exactPrefix)⟩

theorem length (part : Extension raw bounded laws C start first last) :
    i + part.extra.length = k :=
  (congrArg (· + part.extra.length) first.depth).symm.trans
    ((concat_length raw bounded laws C first.history part.extra).symm.trans
      ((congrArg RelativeCompilation.History.length part.exactPrefix).trans last.depth))

end Extension

variable (all : ∀ n, (execute raw bounded laws C start blocks n).isSome)

/-- Read the uniquely produced actual finite prefix. -/
def acceptedAt (n : Nat) : Pfx n :=
  (execute raw bounded laws C start blocks n).get (all n)

theorem prefix_replay (n : Nat) :
    execute raw bounded laws C start blocks n = some (acceptedAt raw bounded laws C start blocks all n) :=
  (Option.some_get (all n)).symm

set_option hygiene false in
local notation "AtPrefix" => acceptedAt raw bounded laws C start blocks all

private theorem local_read (n : Nat) :
    ((AtPrefix n).executeNext raw bounded laws C start (blocks n)).isSome := by
  obtain ⟨prior, read, good⟩ := (successor_iff raw bounded laws C start blocks n).mp (all (n+1))
  have same := Option.some.inj (read.symm.trans (prefix_replay raw bounded laws C start blocks all n))
  cases same
  exact good

def nextResult (n : Nat) : (AtPrefix n).Next raw bounded laws C start (blocks n) :=
  ((AtPrefix n).executeNext raw bounded laws C start (blocks n)).get (local_read raw bounded laws C start blocks all n)

theorem prefix_successor (n : Nat) :
    AtPrefix (n+1) = (AtPrefix n).extend raw bounded laws C start (blocks n) (nextResult raw bounded laws C start blocks all n) :=
  Option.some.inj ((prefix_replay raw bounded laws C start blocks all (n+1)).symm.trans
    (execute_successor raw bounded laws C start blocks n (AtPrefix n)
      (prefix_replay raw bounded laws C start blocks all n)
      (nextResult raw bounded laws C start blocks all n)
      (Option.some_get (local_read raw bounded laws C start blocks all n)).symm))

def one (n : Nat) : Extension raw bounded laws C start (AtPrefix n) (AtPrefix (n+1)) :=
  cast (congrArg (Extension raw bounded laws C start (AtPrefix n))
    (prefix_successor raw bounded laws C start blocks all n).symm)
    ⟨(AtPrefix n).nextHistory raw bounded laws C start (blocks n) (nextResult raw bounded laws C start blocks all n), rfl⟩

def fromDistance (n : Nat) : (gap : Nat) → Extension raw bounded laws C start (AtPrefix n) (AtPrefix (n+gap))
  | 0 => Extension.identity raw bounded laws C start (AtPrefix n)
  | gap+1 =>
    (fromDistance n gap).comp raw bounded laws C start (one raw bounded laws C start blocks all (n+gap))

/-- Every tail between two accepted prefixes is itself an exact
    ordinary checked append history. No extra scope witness is used. -/
def between (n k : Nat) (ordered : n ≤ k) :
    Extension raw bounded laws C start (AtPrefix n) (AtPrefix k) :=
  cast (congrArg (fun last => Extension raw bounded laws C start (AtPrefix n) (AtPrefix last))
    (show n + (k-n) = k by omega)) (fromDistance raw bounded laws C start blocks all n (k-n))

theorem between_replays (n k : Nat) (ordered : n ≤ k) :
    (AtPrefix n).history.concat (between raw bounded laws C start blocks all n k ordered).extra = (AtPrefix k).history :=
  (between raw bounded laws C start blocks all n k ordered).exactPrefix

omit [DecidableEq Var] [DecidableEq Token] in
private theorem cancel_shared_prefix
    {a b c : AdaptiveSequential.Stage (VarLabel := Var) (Token := Token) C
      (raw.restore bounded).sortReader (raw.restore bounded).sortEquality}
    (shared : RelativeCompilation.History a b) {first next : RelativeCompilation.History b c}
    (same : shared.concat first = shared.concat next) : first = next := by
  induction shared with
  | stop => exact same
  | prepend fresh accepted tail ih =>
    apply ih
    injection same

/-- Independent retrieval at a later depth and composition through
    any intervening accepted depth give the same actual history. -/
theorem between_compose {i j k : Nat} (first : i ≤ j) (next : j ≤ k) :
    (between raw bounded laws C start blocks all i k (Nat.le_trans first next)).extra =
      (between raw bounded laws C start blocks all i j first).extra.concat
        (between raw bounded laws C start blocks all j k next).extra := by
  let direct := between raw bounded laws C start blocks all i k (Nat.le_trans first next)
  let sequential := (between raw bounded laws C start blocks all i j first).comp raw bounded laws C start
    (between raw bounded laws C start blocks all j k next)
  exact cancel_shared_prefix raw bounded laws C (AtPrefix i).history
    (direct.exactPrefix.trans sequential.exactPrefix.symm)

set_option hygiene false in
local notation "AcceptedStage(" depth ")" => StageAt ((AtPrefix depth).state)

/-- A law of an actual accepted prefix. Its address retains its own
    sort and cube degree; the law may be indexed or a signed endpoint. -/
structure LawReading where
  stage : Nat
  sort : ((raw.restore bounded).category laws).Obj
  degree : Nat
  law : (AcceptedStage(stage)).written.Law sort degree

set_option hygiene false in
local notation "Reading" => LawReading raw bounded laws C start blocks all

def support : List (Reading) → Nat
  | [] => 0
  | reading :: remaining => max reading.stage (support remaining)

theorem stage_le_support {queries : List (Reading)} {reading : Reading} (member : reading ∈ queries) :
    reading.stage ≤ support raw bounded laws C start blocks all queries := by
  induction queries with
  | nil => cases member
  | cons first tail ih =>
    rcases List.mem_cons.mp member with rfl | inTail
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih inTail) (Nat.le_max_right _ _)

/-- Every finite group of proposed actual law observations has a
    common accepted prefix. At that prefix and every later prefix
    both the indexed observations and signed equations are read back
    with their exact transported typed codes. -/
theorem finite_law_support (queries : List (Reading)) (atStage : Nat)
    (large : support raw bounded laws C start blocks all queries ≤ atStage) :
    ∀ reading : Reading, ∀ member : reading ∈ queries,
      ∃ found : (AcceptedStage(atStage)).written.Law reading.sort reading.degree,
        (AcceptedStage(atStage)).written.equation found =
          (between raw bounded laws C start blocks all reading.stage atStage
            (Nat.le_trans (stage_le_support raw bounded laws C start blocks all member) large)).extra.semantic.widenEquation
            ((AcceptedStage(reading.stage)).written.equation reading.law) := by
  intro reading member
  let chosen := between raw bounded laws C start blocks all reading.stage atStage
    (Nat.le_trans (stage_le_support raw bounded laws C start blocks all member) large)
  exact chosen.extra.inherited_equation reading.law

section Models

open ConstructorCharts ScheduledTarget

variable {X : Diagram.{m,m,m} ((raw.restore bounded).category laws)}
  (seed : (start.stage raw bounded laws C).Rows X)

noncomputable def freeAt (depth : Nat) : RelativeCompilation.History.WithUnit X (AcceptedStage(depth)) :=
  (AtPrefix depth).history.successiveWithUnit seed

/-- Successive completion along the actual suffix gives the same
    model and composes the exact map from the original seed. -/
theorem free_factorization {n k : Nat} (ordered : n ≤ k) :
    freeAt raw bounded laws C start blocks all seed k =
      let first := freeAt raw bounded laws C start blocks all seed n
      let last := (between raw bounded laws C start blocks all n k ordered).extra.successiveWithUnit first.model.rows
      ⟨last.model, composeMap first.unit last.unit⟩ := by
  let tail := (between raw bounded laws C start blocks all n k ordered).extra
  exact (congrArg (fun history => history.successiveWithUnit seed)
    (between_replays raw bounded laws C start blocks all n k ordered).symm).trans
    (RelativeCompilation.History.concat_successiveWithUnit seed (AtPrefix n).history tail)

theorem free_full (seedFull : (start.stage raw bounded laws C).Full seed) (depth : Nat) :
    (AcceptedStage(depth)).Full (freeAt raw bounded laws C start blocks all seed depth).model.rows :=
  (AtPrefix depth).history.semantic.successive_full seed (fun _ => seedFull)

theorem free_full_positive (depth : Nat) (positive : 0 < depth) :
    (AcceptedStage(depth)).Full (freeAt raw bounded laws C start blocks all seed depth).model.rows := by
  apply (AtPrefix depth).history.semantic.successive_full seed
  intro empty
  have impossible := ((AtPrefix depth).history.semantic_length.trans (AtPrefix depth).depth).symm.trans empty
  omega

/-- Each accepted depth has the strict free universal property over
    the original seed, for targets in its actual checked presentation. -/
theorem free_initial (depth : Nat) {Y : Diagram.{m,m,m} ((raw.restore bounded).category laws)}
    (target : (AcceptedStage(depth)).Rows Y) (full : (AcceptedStage(depth)).Full target)
    (map : DiagramMap X Y)
    (assigned : DemandInterpretation.Map seed ((AtPrefix depth).history.semantic.reduct target) map) :
    let source := freeAt raw bounded laws C start blocks all seed depth
    ∃ result : DiagramMap source.model.carrier Y,
      Nonempty (DemandInterpretation.Map source.model.rows target result) ∧
      composeMap source.unit result = map ∧
      ∀ other, DemandInterpretation.Map source.model.rows target other →
        composeMap source.unit other = map → other = result :=
  (AtPrefix depth).history.semantic.successive_initial seed target full map assigned

theorem free_comparison (depth : Nat) (positive : 0 < depth) :
    Nonempty (AdaptiveSequential.Chain.Comparison seed (AtPrefix depth).history.semantic) :=
  (AtPrefix depth).history.free_comparison_nonempty seed ((AtPrefix depth).depth.symm ▸ positive)

end Models

end Compiler

namespace Example

open ConstructorCharts NumericWrittenBody

private def sorting : NumericSortCompiler.Table String where
  count := 1
  labels _ := "one"
  homCount _ _ := 1
  identity _ := 0
  compose _ _ _ _ _ := 0

private def unitDiagram (J : SortCategory.{0,0}) : Diagram.{0,0,0} J where
  carrier _ := {
    At _ := Unit
    restrict value _ := value
    identity _ := rfl
    compose _ _ _ := rfl
    congruent := by intros; rfl }
  arrow _ := ⟨fun value => value, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def chain (bounded : sorting.InBounds) (laws : (sorting.restore bounded).Laws) :
    DiagramChain DirectedStages.natural ((sorting.restore bounded).category laws) where
  stage _ := unitDiagram _
  advance _ := ⟨fun _ => ⟨fun value => value, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  identity _ := rfl
  compose _ _ _ := rfl

private def base : Header String String String String 1 where
  labels _ := "base"
  declarations _ := .result (.literal "one" 0)

private def node : Header String String String String 2 where
  labels root := if root.down.val = 0 then "node" else "path"
  declarations root := .result (.literal "one" root.down.val)

private def initial : TextModule (Label := String) (Var := String) (Token := String) (Root := String) where
  overrides := []
  indexCount := 0
  indexed position := position.down.elim0
  cellCount := 0
  cells position := position.down.elim0

private def previous : ∀ depth, Bool → NamesAt String String depth
  | 0, error => if error then "missing" else "base"
  | _+1, error => .inr (if error then "missing" else "node")

private def call {A : Type} (name : A) : Text String String String A :=
  .call (name, []) 0 fun position => position.down.elim0

private def stream (fault : Option Nat) (depth : Nat) : Block String String String String String depth :=
  let older := previous depth (fault == some depth)
  ⟨2, node, {
    overrides := []
    indexCount := 1
    indexed _ := ⟨(.inr "node", []), ⟨⟨"one", "one", 0⟩, 0, 0, Fin.elim0⟩, [], call (.inl older)⟩
    cellCount := 1
    cells _ := ⟨(.inr "path", []), 0, [], fun side =>
      call (if side then .inr "node" else .inl older)⟩ }⟩

/-- Exercise the actual countable written stream at a chosen finite
    depth. The optional fault is attached to a written depth, not a
    compiler result. -/
def checkedDepth (fault : Option Nat) (depth : Nat) : Option Nat :=
  match initial.compile base sorting chain with
  | none => none
  | some accepted =>
    (execute sorting accepted.bounded accepted.law (chain accepted.bounded accepted.law)
      (fromSparse base sorting chain accepted) (stream fault) depth).map fun result => result.history.length

#guard checkedDepth none 4 == some 4
#guard checkedDepth (some 2) 2 == some 2
#guard (checkedDepth (some 2) 3).isNone
#guard (checkedDepth (some 2) 4).isNone

end Example

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedDependentChains.PrintedPrefixLimits
