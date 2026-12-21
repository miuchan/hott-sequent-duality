import CubicalSignatureMethodReaderGate

namespace NatCubical.Glue.Sections.SignatureMethodFamilyReplay

universe v w a c d

noncomputable section

/-- A local reply is transported only for the witness actually selected
    by the old option reader. The symbolic body is compared at its own type. -/
structure ReadReplay {A : Type v} {B : Type w} {P Q : Type a}
    (source : Option A) (target : Option B) (oldBody : A → P) (newBody : B → Q) where
  move : ∀ selected, source = some selected → B
  selected : ∀ old (found : source = some old), target = some (move old found)
  symbolic : ∀ old (found : source = some old), HEq (oldBody old) (newBody (move old found))
  missing : source = none → target = none

namespace ReadReplay

variable {A : Type v} {B : Type w} {P Q : Type a}
  {source : Option A} {target : Option B} {oldBody : A → P} {newBody : B → Q}

private def bothNone (p : A → P) (q : B → Q) : ReadReplay none none p q where
  move _ impossible := nomatch impossible
  selected _ impossible := nomatch impossible
  symbolic _ impossible := nomatch impossible
  missing _ := rfl

private def bothSome {p : A → P} {q : B → Q} (first : A) (next : B)
    (body : HEq (p first) (q next)) : ReadReplay (some first) (some next) p q where
  move _ _ := next
  selected _ _ := rfl
  symbolic _ accepted := Option.some.inj accepted ▸ body
  missing impossible := nomatch impossible

/-- Compare the actual selected witnesses using equality of the two
projected option results at their identified result types. -/
def ofProjected (types : P = Q) (found : HEq (source.map oldBody) (target.map newBody)) :
    ReadReplay source target oldBody newBody := by
  cases types
  have exact := eq_of_heq found
  have selected (old : A) (prior : source = some old) :
      ∃ moved : B, target = some moved ∧ newBody moved = oldBody old := by
    have checked : target.map newBody = some (oldBody old) := by rw [← exact, prior]; rfl
    exact Option.map_eq_some_iff.mp checked
  refine ⟨fun old read => Classical.choose (selected old read),
    fun old read => (Classical.choose_spec (selected old read)).1,
    fun old read => heq_of_eq (Classical.choose_spec (selected old read)).2.symm, ?_⟩
  intro absent
  cases newRead : target with
  | none => rfl
  | some moved =>
    rw [absent, newRead] at exact
    cases exact

theorem isSome_iff (replay : ReadReplay source target oldBody newBody) :
    source.isSome ↔ target.isSome := by
  cases found : source with
  | none => rw [replay.missing found]; rfl
  | some witness => rw [replay.selected witness found]; rfl

theorem none_iff (replay : ReadReplay source target oldBody newBody) : source = none ↔ target = none := by
  constructor
  · exact replay.missing
  · intro denied
    cases found : source with
    | none => rfl
    | some witness =>
      have impossible := (replay.selected witness found).symm.trans denied
      cases impossible

def onlyWhenOf (allowedOld allowedNew : Prop) [Decidable allowedOld] [Decidable allowedNew]
    (agree : allowedOld ↔ allowedNew) (replay : allowedOld → ReadReplay source target oldBody newBody) :
    ReadReplay (if allowedOld then source else none) (if allowedNew then target else none) oldBody newBody := by
  by_cases allowed : allowedOld
  · rw [ite_eq_left allowed, ite_eq_left (agree.mp allowed)]
    exact replay allowed
  · rw [ite_eq_right allowed, ite_eq_right (fun found => allowed (agree.mpr found))]
    exact bothNone oldBody newBody

def onlyWhen (replay : ReadReplay source target oldBody newBody)
    (allowedOld allowedNew : Prop) [Decidable allowedOld] [Decidable allowedNew]
    (agree : allowedOld ↔ allowedNew) :
    ReadReplay (if allowedOld then source else none) (if allowedNew then target else none) oldBody newBody :=
  onlyWhenOf allowedOld allowedNew agree (fun _ => replay)

def prefer {C : Type c} (first : Option A) (next : Option C) : Option (A ⊕ C) :=
  match first with
  | some found => some (.inl found)
  | none => next.map Sum.inr

variable {C : Type c} {D : Type d} {fallback : Option C} {afterFallback : Option D}
  {fallbackBody : C → P} {afterFallbackBody : D → Q}

/-- Replay the first successful reader. A fallback witness is used only
    after the first source reader and its target replay have both failed. -/
def orElseOfMissing (first : ReadReplay source target oldBody newBody)
    (next : source = none → ReadReplay fallback afterFallback fallbackBody afterFallbackBody) :
    ReadReplay (prefer source fallback) (prefer target afterFallback)
      (Sum.elim oldBody fallbackBody) (Sum.elim newBody afterFallbackBody) := by
  cases left : source with
  | some selected =>
    have found := first.selected selected left
    rw [found, prefer, prefer]
    exact bothSome (p := Sum.elim oldBody fallbackBody) (q := Sum.elim newBody afterFallbackBody)
      (Sum.inl selected) (Sum.inl (first.move selected left)) (first.symbolic selected left)
  | none =>
    have noFirst := first.missing left
    let replay := next left
    rw [noFirst, prefer, prefer]
    cases right : fallback with
    | some selected =>
      have found := replay.selected selected right
      rw [found, Option.map_some, Option.map_some]
      exact bothSome (p := Sum.elim oldBody fallbackBody) (q := Sum.elim newBody afterFallbackBody)
        (Sum.inr selected) (Sum.inr (replay.move selected right)) (replay.symbolic selected right)
    | none =>
      rw [replay.missing right, Option.map_none, Option.map_none]
      exact bothNone _ _

def orElse (first : ReadReplay source target oldBody newBody)
    (next : ReadReplay fallback afterFallback fallbackBody afterFallbackBody) :
    ReadReplay (prefer source fallback) (prefer target afterFallback)
      (Sum.elim oldBody fallbackBody) (Sum.elim newBody afterFallbackBody) :=
  first.orElseOfMissing (fun _ => next)

def congrBodies (replay : ReadReplay source target oldBody newBody)
    (p : A → P) (q : B → Q) (old : ∀ x, oldBody x = p x)
    (next : ∀ y, newBody y = q y) : ReadReplay source target p q where
  move := replay.move
  selected := replay.selected
  symbolic x found := by
    rw [← old x, ← next (replay.move x found)]
    exact replay.symbolic x found
  missing := replay.missing

end ReadReplay

end

end NatCubical.Glue.Sections.SignatureMethodFamilyReplay

namespace NatCubical.Glue.Sections.SignatureOutputGeneratedGuardDriver.MethodReader

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open LedgerIteration
open DeclarativeRaw.Named (Names)
open SignatureComputationScopes (State)
open SignatureOutputDeclarationAppend (Location)
open SignatureOutputDeclarationAppend.Exact (Located Profiles sites)
open SignatureOutputInferredSites (Request)
open SignatureInferredComputationAssembly (BetaSites)
open SignatureLexicalTypeClosure (Value)
open SignatureMethodFamilyReplay (ReadReplay)

universe m u v w c d

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token OldIndex NewIndex : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token}
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {oldWritten newWritten : List (SignatureLargeFormations.Raw (SignatureCompleteTerms.Raw registry))}
  {oldInitial newInitial : State.{u} Value}
  {oldLocations : OldIndex → Location current (registry := registry) oldWritten}
  {newLocations : NewIndex → Location current (registry := registry) newWritten}

set_option hygiene false in
local notation "OldReached" => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current oldInitial oldLocations

set_option hygiene false in
local notation "NewReached" => Located (environment := environment) (external := external)
  (full := full) (supplier := supplier) (output := output) current newInitial newLocations

variable {oldRequests : ∀ position (located : OldReached position), Request sorts current.carrier VarLabel located.val.1 located.val.2}
  {newRequests : ∀ position (located : NewReached position), Request sorts current.carrier VarLabel located.val.1 located.val.2}
  {oldProfiles : Profiles current oldInitial oldLocations oldRequests}
  {newProfiles : Profiles current newInitial newLocations newRequests}

set_option hygiene false in
local notation "OldBeta" => BetaSites (sites current oldInitial oldLocations oldRequests oldProfiles)

set_option hygiene false in
local notation "NewBeta" => BetaSites (sites current newInitial newLocations newRequests newProfiles)

variable (source : MethodReader.{m,u,v} current oldInitial oldLocations oldRequests oldProfiles)
  (target : MethodReader.{m,u,w} current newInitial newLocations newRequests newProfiles)
  (route : OldBeta → NewBeta)

/-- A kernel supplies local replay at the actual corresponding beta
    sites. Neither family-level option result is a premise. -/
abbrev Replay := ∀ position : OldBeta,
  ReadReplay (source.read position) (target.read (route position)) (source.symbolic position) (target.symbolic (route position))

namespace Replay

variable {source target route}

def onlyWhen (replay : Replay source target route) (oldGate : OldBeta → Prop) (newGate : NewBeta → Prop)
    (gates : ∀ position, oldGate position ↔ newGate (route position)) :
    Replay (source.onlyWhen oldGate) (target.onlyWhen newGate) route := by
  classical
  exact fun position => (replay position).onlyWhen (oldGate position) (newGate (route position)) (gates position)

variable {sourceNext : MethodReader.{m,u,c} current oldInitial oldLocations oldRequests oldProfiles}
  {targetNext : MethodReader.{m,u,d} current newInitial newLocations newRequests newProfiles}

def orElse (first : Replay source target route) (next : Replay sourceNext targetNext route) :
    Replay (source.orElse sourceNext) (target.orElse targetNext) route := by
  intro position
  have oldOption : ReadReplay.prefer (source.read position) (sourceNext.read position) =
      (source.orElse sourceNext).read position := by
    cases selected : source.read position <;> simp [ReadReplay.prefer, MethodReader.orElse, selected]
  have newOption : ReadReplay.prefer (target.read (route position)) (targetNext.read (route position)) =
      (target.orElse targetNext).read (route position) := by
    cases selected : target.read (route position) <;> simp [ReadReplay.prefer, MethodReader.orElse, selected]
  rw [← oldOption, ← newOption]
  refine ((first position).orElse (next position)).congrBodies
    ((source.orElse sourceNext).symbolic position) ((target.orElse targetNext).symbolic (route position)) ?_ ?_
  all_goals intro choice; cases choice <;> rfl

theorem orElse_first (first : Replay source target route) (position : OldBeta)
    {witness : source.Read position} (found : source.read position = some witness) :
    (target.orElse targetNext).read (route position) = some (.inl ((first position).move witness found)) :=
  target.orElse_replay_first targetNext (route position) _ ((first position).selected witness found)

theorem orElse_next (first : Replay source target route) (next : Replay sourceNext targetNext route)
    (position : OldBeta) (absent : source.read position = none)
    {witness : sourceNext.Read position} (found : sourceNext.read position = some witness) :
    (target.orElse targetNext).read (route position) = some (.inr ((next position).move witness found)) :=
  target.orElse_replay_next targetNext (route position) _ ((first position).missing absent) ((next position).selected witness found)

variable (replay : Replay source target route) (onto : Function.Surjective route)

set_option hygiene false in
local notation "OldRead" => readMethods current oldInitial oldLocations oldRequests oldProfiles source

set_option hygiene false in
local notation "NewRead" => readMethods current newInitial newLocations newRequests newProfiles target

private def previous (position : NewBeta) : {site : OldBeta // route site = position} :=
  ⟨Classical.choose (onto position), Classical.choose_spec (onto position)⟩

def moveReadings (chosen : ∀ position, source.Read position) (found : OldRead = some chosen) :
    ∀ position, target.Read position :=
  fun position =>
    let old := previous (route := route) onto position
    old.property ▸ (replay old.val).move (chosen old.val)
      (readMethods_exact current oldInitial oldLocations oldRequests oldProfiles source found old.val)

private theorem transport_read {I : Type m} {W : I → Type w} (read : ∀ i, Option (W i))
    {first next : I} (same : first = next) {value : W first} (found : read first = some value) :
    read next = some (same ▸ value) := by
  cases same
  exact found

/-- Exact per-site reads give the actual successful aggregate, with these
    witnesses at every beta position. -/
theorem readMethods_replay_from_reads (chosen : ∀ position, target.Read position)
    (checked : ∀ position, target.read position = some (chosen position)) : NewRead = some chosen := by
  classical
  unfold readMethods
  rw [dite_eq_left (fun position => Option.isSome_of_eq_some (checked position))]
  exact congrArg some (funext fun position => Option.get_of_eq_some _ (checked position))

theorem readMethods_replays (chosen : ∀ position, source.Read position) (found : OldRead = some chosen) :
    NewRead = some (replay.moveReadings onto chosen found) := by
  apply readMethods_replay_from_reads
  intro position
  let prior := previous (route := route) onto position
  have old := readMethods_exact current oldInitial oldLocations oldRequests oldProfiles source found prior.val
  exact transport_read target.read prior.property ((replay prior.val).selected (chosen prior.val) old)

include replay onto in
theorem readMethods_isSome_iff : (OldRead).isSome ↔ (NewRead).isSome := by
  rw [readMethods_iff current oldInitial oldLocations oldRequests oldProfiles source,
    readMethods_iff current newInitial newLocations newRequests newProfiles target]
  constructor
  · intro ready position
    obtain ⟨prior, rfl⟩ := onto position
    exact (replay prior).isSome_iff.mp (ready prior)
  · exact fun ready position => (replay position).isSome_iff.mpr (ready (route position))

include replay onto in
theorem readMethods_none_iff : OldRead = none ↔ NewRead = none := by
  have sameStatus := replay.readMethods_isSome_iff onto
  cases old : OldRead <;> cases next : NewRead <;> simp_all

/-- The all-sites option returns precisely the transported family of
    selected witnesses, with failure preserved. -/
theorem readMethods_map_exact :
    NewRead = (OldRead).attach.map (fun found => replay.moveReadings onto found.val found.property) := by
  by_cases rejected : OldRead = none
  · rw [Option.attach_eq_none_iff.mpr rejected, Option.map_none]
    exact (replay.readMethods_none_iff onto).mp rejected
  · obtain ⟨chosen, equation⟩ := Option.ne_none_iff_exists.mp rejected
    have old : OldRead = some chosen := equation.symm
    rw [Option.attach_eq_some _ ⟨chosen, old⟩, Option.map_some]
    exact replay.readMethods_replays onto chosen old

/-- The actual target field of the gathered family emits the same
    symbolic method at the corresponding typed beta site. -/
theorem readMethods_symbolic (chosen : ∀ position, source.Read position) (found : OldRead = some chosen)
    (position : OldBeta) :
    HEq (source.symbolic position (chosen position))
      (target.symbolic (route position) (replay.moveReadings onto chosen found (route position))) := by
  have old := readMethods_exact current oldInitial oldLocations oldRequests oldProfiles source found position
  have localReplay := (replay position).selected (chosen position) old
  have family := readMethods_exact current newInitial newLocations newRequests newProfiles target
    (replay.readMethods_replays onto chosen found) (route position)
  have same := Option.some.inj (localReplay.symm.trans family)
  exact same ▸ (replay position).symbolic (chosen position) old

end Replay

end

end NatCubical.Glue.Sections.SignatureOutputGeneratedGuardDriver.MethodReader
