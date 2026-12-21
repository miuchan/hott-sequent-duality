import CubicalSignatureFiniteNamedCompiler
import CubicalSignatureFiniteAppendTower

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open FiniteAppendTower
open FiniteNamedCompiler.IndependentBody (BodyFootprint Lowered lowerBody checkBody referencePolicy)

universe m

namespace FiniteRawAppend

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} (C : DiagramChain.{m,m,m,m} S J)
  {SortLabel VarLabel Token : Type m} (sorts : Names SortLabel J.Obj) (sortEq : DecidableEq J.Obj)

set_option hygiene false in
local notation "StageType" => FiniteAppendTower.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical

/-- An initial independent body and its actual covered, checked profiles.
    The client supplies a raw body, with no whole compilation witness. -/
structure Initial where
  Root : Type m
  Label : Type m
  table : Table SortLabel VarLabel Token Root Label
  header : Table.Checked sorts table
  body : Body (J := J) table
  cover : BodyFootprint header body
  policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C

variable {C sorts sortEq}

namespace Initial

variable (source : Initial (VarLabel := VarLabel) (Token := Token) C sorts)

noncomputable def check : Option StageType :=
  (checkBody source.header sortEq source.body source.cover source.policy).attach.map fun found =>
    ⟨source.Root, source.Label, source.table, source.body, referencePolicy source.header source.policy,
      FiniteNamedCompiler.IndependentBody.compiled source.header sortEq source.body source.cover source.policy found.property⟩

def Clauses (sortEq : DecidableEq J.Obj) : Prop :=
  ∃ read : Lowered source.header source.body,
        lowerBody source.header sortEq source.body source.cover = some read ∧
          ∃ decoded : read.named.Scoped, (decoded.plan source.policy).Conditions

theorem check_iff : (source.check (sortEq := sortEq)).isSome ↔ source.Clauses sortEq := by
  unfold check
  rw [Option.isSome_map, Option.isSome_attach]
  exact FiniteNamedCompiler.IndependentBody.checkBody_iff source.header sortEq source.body source.cover source.policy

noncomputable def fromClauses (reads : source.Clauses sortEq) : StageType :=
  source.check.get (source.check_iff.mpr reads)

theorem fromClauses_checked (reads : source.Clauses sortEq) :
    source.check = some (source.fromClauses reads) :=
  (Option.some_get (source.check_iff.mpr reads)).symm

end Initial

/-- An independent append request includes its own raw clauses and
    finite footprints. Both halves may be referenced in the new clauses. -/
structure Request (earlier : StageType) where
  Root : Type m
  Label : Type m
  table : Table SortLabel VarLabel Token Root Label
  header : Table.Checked sorts table
  addition : Additions (J := J) earlier.table table
  policy : DeclarativeRaw.Named.Source.GuardPolicy
    (sig := (Table.appendChecked earlier.table table sorts earlier.compiled.headers header).signature) C
  overlays : SharedPolicy.SharedSupport earlier.compiled.headers header Assembly.classical Assembly.classical_complete
    (earlier.policy earlier.compiled.headers)
  coverage : SharedPolicy.Coverage
  cover : BodyFootprint (Table.appendChecked earlier.table table sorts earlier.compiled.headers header)
    (Body.append earlier.table table earlier.body addition)

namespace Request

variable {earlier : StageType} (request : Request earlier)

abbrev headerAtAppend := Table.appendChecked earlier.table request.table sorts earlier.compiled.headers request.header
abbrev rawAppend := Body.append earlier.table request.table earlier.body request.addition

noncomputable def policyAtAppend (header : Table.Checked sorts (Table.append earlier.table request.table)) :
    DeclarativeRaw.Named.Source.GuardPolicy (sig := header.signature) C :=
  SharedPolicy.compilerPolicy earlier.compiled.headers request.header Assembly.classical Assembly.classical_complete
    (earlier.policy earlier.compiled.headers) request.policy request.overlays request.coverage header

private theorem policy_reference :
    referencePolicy request.headerAtAppend (request.policyAtAppend request.headerAtAppend) = request.policyAtAppend := by
  funext chosen
  have same : chosen = request.headerAtAppend :=
    Option.some.inj ((Table.check_replay sorts _ Assembly.classical Assembly.classical_complete chosen).symm.trans
      (Table.check_replay sorts _ Assembly.classical Assembly.classical_complete request.headerAtAppend))
  subst chosen
  rfl

/-- Run the finite checker on the actual independently written append;
    success produces a step of the tower, not a required input. -/
noncomputable def check : Option (Step earlier) :=
  (checkBody request.headerAtAppend sortEq request.rawAppend request.cover (request.policyAtAppend request.headerAtAppend)).attach.map fun found =>
    let reference := FiniteNamedCompiler.IndependentBody.compiled request.headerAtAppend sortEq request.rawAppend
      request.cover (request.policyAtAppend request.headerAtAppend) found.property
    let actual : Compiled request.rawAppend sortEq Assembly.classical request.policyAtAppend := request.policy_reference ▸ reference
    let accepted := AcceptedModel.decode earlier.compiled request.header request.addition Assembly.classical_complete request.policy
      request.overlays request.coverage actual
    ⟨request.Root, request.Label, request.table, request.addition, request.header,
      Assembly.classical_complete, request.policy, request.overlays, request.coverage, accepted⟩

theorem check_iff_reference :
    request.check.isSome ↔ (Independent.check request.rawAppend sortEq Assembly.classical request.policyAtAppend).isSome := by
  unfold check
  rw [Option.isSome_map, Option.isSome_attach]
  exact (FiniteNamedCompiler.IndependentBody.reference_acceptance_iff request.headerAtAppend sortEq request.rawAppend
    request.cover (request.policyAtAppend request.headerAtAppend)).trans (Iff.of_eq
      (congrArg (fun policy => (Independent.check request.rawAppend sortEq Assembly.classical policy).isSome = true)
        request.policy_reference))

local notation "Fresh" => NewRead earlier.compiled.headers request.header request.addition sortEq Assembly.classical
local notation "JoinedScope" => ScopedPackage earlier.compiled.headers request.header request.addition sortEq Assembly.classical earlier.body
local notation "NewOperation" => newTyped earlier.compiled.headers request.header

/-- Supply independent declarative scoping only for the new clauses.
    The domain readings come from the actual covered finite traversal. -/
def NewClauses : Prop :=
  (∀ op : request.header.signature.Operation,
    ∃ printed : DeclarativeRaw.Named.Telescope VarLabel request.headerAtAppend.names
        (request.headerAtAppend.signature.head (NewOperation op)).inputs,
      FiniteNamedCompiler.IndependentBody.domainLower request.headerAtAppend sortEq
        (request.cover.profiles (NewOperation op)) (request.headerAtAppend.inputFit (NewOperation op))
        (newDomain earlier.compiled.headers request.header request.addition op) = some printed ∧
      ∃ context, printed.Reads context) ∧
  (∀ address : (i : J.Obj) × (e : Nat) × request.addition.IndexLaw i e,
    ∃ printed : DeclarativeRaw.Named.Equation VarLabel request.headerAtAppend.names address.1 address.2.1,
      (request.addition.index address.2.2).lower request.headerAtAppend sortEq = some printed ∧ printed.WellScoped) ∧
  (∀ name : request.addition.Identity, ((request.addition.identity name).lower request.headerAtAppend).WellScoped)

theorem fresh_iff : Nonempty Fresh ↔ request.NewClauses := by
  constructor
  · rintro ⟨found⟩
    refine ⟨?_, ?_, ?_⟩
    · intro op
      refine ⟨found.domain op, ?_, (found.domainScope op).context, (found.domainScope op).reads⟩
      exact (FiniteNamedCompiler.IndependentBody.domainLower_agrees request.headerAtAppend sortEq Assembly.classical
        Assembly.classical_complete _ _ _).trans (found.domainLower op)
    · intro address
      exact ⟨found.equation address, found.equationLower address,
        (found.equation address).certified_iff.mp ⟨found.equationScope address⟩⟩
    · intro name
      exact ((request.addition.identity name).lower request.headerAtAppend).certified_iff.mp ⟨found.cellScope name⟩
  · rintro ⟨domainReads, lawReads, cellReads⟩
    let printed op := Classical.choose (domainReads op)
    let law address := Classical.choose (lawReads address)
    refine ⟨⟨printed, ?_, ?_, law, ?_, ?_, ?_⟩⟩
    · intro op
      exact (FiniteNamedCompiler.IndependentBody.domainLower_agrees request.headerAtAppend sortEq Assembly.classical
        Assembly.classical_complete _ _ _).symm.trans (Classical.choose_spec (domainReads op)).1
    · intro op
      let found := (Classical.choose_spec (domainReads op)).2
      exact ⟨Classical.choose found, Classical.choose_spec found⟩
    · intro address
      exact (Classical.choose_spec (lawReads address)).1
    · intro address
      exact Classical.choice ((law address).certified_iff.mpr (Classical.choose_spec (lawReads address)).2)
    · intro name
      exact Classical.choice (((request.addition.identity name).lower request.headerAtAppend).certified_iff.mpr (cellReads name))

noncomputable def assemble (read : request.NewClauses) : JoinedScope :=
  Classical.choice (build_scope earlier.compiled.headers request.header request.addition sortEq Assembly.classical
    earlier.body Assembly.classical_complete earlier.compiled.bodyRead earlier.compiled.result.named
    (Classical.choice (request.fresh_iff.mpr read)))

def NewConditions (read : request.NewClauses) : Prop := AddedGuards (request.assemble read) request.policyAtAppend

/-- Once the independent new readings are given, finite acceptance
    tests exactly the new guards in their assembled checked scopes. -/
theorem check_iff_added (read : request.NewClauses) : request.check.isSome ↔ request.NewConditions read :=
  request.check_iff_reference.trans
    (acceptance_iff_added_via_policy earlier.compiled.headers request.header sortEq Assembly.classical earlier.body
      request.addition request.policyAtAppend Assembly.classical_complete earlier.compiled.bodyRead
      (earlier.policy earlier.compiled.headers) earlier.compiled.result (request.assemble read)
      (SharedPolicy.compiler_morphism earlier.compiled.headers request.header Assembly.classical Assembly.classical_complete
        (earlier.policy earlier.compiled.headers) request.policy request.overlays request.coverage
        earlier.compiled.result.named.domains))

/-- This criterion mentions the independent clauses and their new
    demands. The full joint acceptance is produced by the finite check. -/
theorem check_iff_clauses : request.check.isSome ↔ ∃ reads : request.NewClauses, request.NewConditions reads := by
  constructor
  · intro success
    have reference := request.check_iff_reference.mp success
    have fresh := ((whole_append_iff earlier.compiled.headers request.header request.addition sortEq Assembly.classical
      earlier.body request.policyAtAppend Assembly.classical_complete).mp reference).1
    let read := request.fresh_iff.mp ((NewRead.check_iff earlier.compiled.headers request.header request.addition sortEq
      Assembly.classical Assembly.classical_complete).mp fresh)
    exact ⟨read, (request.check_iff_added read).mp success⟩
  · rintro ⟨read, guards⟩
    exact (request.check_iff_added read).mpr guards

noncomputable def fromClauses (read : request.NewClauses) (guards : request.NewConditions read) : Step earlier :=
  request.check.get ((request.check_iff_added read).mpr guards)

theorem fromClauses_checked (read : request.NewClauses) (guards : request.NewConditions read) :
    request.check = some (request.fromClauses read guards) :=
  (Option.some_get ((request.check_iff_added read).mpr guards)).symm

/-- Extend any already built chain using only the new independent
    clause readings and their guard evidence. -/
theorem append_and_compare {original : StageType} (prefixChain : Chain original earlier)
    {X : Diagram.{m,m,m} J} (oldRows : original.Rows X)
    (read : request.NewClauses) (guards : request.NewConditions read) :
    ∃ step, request.check = some step ∧
      Nonempty (Chain.Comparison oldRows (.snoc prefixChain step)) := by
  let step := request.fromClauses read guards
  exact ⟨step, request.fromClauses_checked read guards, Chain.compare_nonempty _ _ (Nat.zero_lt_succ _)⟩

end Request

namespace Script

/-- A block offers a new raw request at a preceding checked signature.
    It may be undefined at signatures outside its selected domain. -/
abbrev Block (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj) (sortEq : DecidableEq J.Obj) :=
  ∀ earlier : StageType, Option (Request earlier)

set_option hygiene false in
local notation "BlockType" => Block (VarLabel := VarLabel) (Token := Token) C sorts sortEq

namespace Block

/-- A written request at a particular checked predecessor defines one
    partial block. It needs no finite cover at unrelated signatures. -/
noncomputable def atStage (earlier : StageType) (written : Request earlier) : BlockType := fun actual =>
  open Classical in
  if same : earlier = actual then some (same ▸ written) else none

theorem atStage_here (earlier : StageType) (written : Request earlier) :
    atStage earlier written earlier = some written := by
  unfold atStage
  rw [dite_eq_left rfl]

end Block

structure Result (original : StageType) where
  final : StageType
  chain : Chain original final

noncomputable def check : (original : StageType) → List BlockType → Option (Result original)
  | original, [] => some ⟨original, .nil⟩
  | original, block :: rest =>
    (block original).bind fun request =>
      request.check.bind fun first =>
        (check first.next rest).map fun result => ⟨result.final, (Chain.snoc Chain.nil first).concat result.chain⟩

/-- The declarative evidence for every following block mentions its own
    new reads and demands at the stage computed from the previous ones. -/
def Clauses : StageType → List BlockType → Prop
  | _, [] => True
  | original, block :: rest =>
    ∃ request : Request original, block original = some request ∧
      ∃ reads : request.NewClauses, ∃ guards : request.NewConditions reads,
        Clauses (request.fromClauses reads guards).next rest

theorem check_iff (original : StageType) (blocks : List BlockType) :
    (check original blocks).isSome ↔ Clauses original blocks := by
  induction blocks generalizing original with
  | nil => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | cons block rest ih =>
    constructor
    · intro success
      obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp success
      obtain ⟨request, written, requested⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨first, firstRun, tailRun⟩ := Option.bind_eq_some_iff.mp requested
      have restPass : (check first.next rest).isSome := by
        simpa only [Option.isSome_map] using Option.isSome_of_eq_some tailRun
      obtain ⟨reads, guards⟩ := request.check_iff_clauses.mp (Option.isSome_of_eq_some firstRun)
      have same : request.fromClauses reads guards = first :=
        Option.some.inj ((request.fromClauses_checked reads guards).symm.trans firstRun)
      exact ⟨request, written, reads, guards,
        Eq.mpr (congrArg (fun stage => Clauses stage.next rest) same) ((ih first.next).mp restPass)⟩
    · rintro ⟨request, written, reads, guards, later⟩
      rw [check, written, Option.bind_some, request.fromClauses_checked reads guards, Option.bind_some, Option.isSome_map]
      exact (ih _).mpr later

theorem result_length (original : StageType) (blocks : List BlockType) (found : Result original)
    (run : check original blocks = some found) : found.chain.length = blocks.length := by
  induction blocks generalizing original with
  | nil => cases Option.some.inj run; rfl
  | cons block rest ih =>
    obtain ⟨request, _, requested⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨first, _, tailRun⟩ := Option.bind_eq_some_iff.mp requested
    obtain ⟨later, laterRun, exactResult⟩ := Option.map_eq_some_iff.mp tailRun
    subst found
    rw [Chain.concat_length, ih first.next later laterRun]
    change 1 + rest.length = rest.length + 1
    exact Nat.add_comm _ _

end Script

set_option hygiene false in
local notation "BlockType" => Script.Block (VarLabel := VarLabel) (Token := Token) C sorts sortEq

structure AcceptedChain (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj) (sortEq : DecidableEq J.Obj) where
  original : StageType
  result : Script.Result original

variable (source : Initial (VarLabel := VarLabel) (Token := Token) C sorts) (blocks : List BlockType)

noncomputable def checkChain : Option (AcceptedChain (VarLabel := VarLabel) (Token := Token) C sorts sortEq) :=
  source.check.bind fun original => (Script.check original blocks).map fun result => ⟨original, result⟩

def ChainClauses : Prop :=
  ∃ start : source.Clauses sortEq, Script.Clauses (source.fromClauses start) blocks

theorem checkChain_iff : (checkChain source blocks).isSome ↔ ChainClauses source blocks := by
  constructor
  · intro accepted
    obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨original, first, rest⟩ := Option.bind_eq_some_iff.mp found
    have readable := source.check_iff.mp (Option.isSome_of_eq_some first)
    have subsequent : (Script.check original blocks).isSome := by
      simpa only [Option.isSome_map] using Option.isSome_of_eq_some rest
    have actual : source.fromClauses readable = original :=
      Option.some.inj ((source.fromClauses_checked readable).symm.trans first)
    exact ⟨readable, Eq.mpr (congrArg (fun earlier => Script.Clauses earlier blocks) actual)
      ((Script.check_iff original blocks).mp subsequent)⟩
  · rintro ⟨initial, subsequent⟩
    unfold checkChain
    rw [source.fromClauses_checked initial, Option.bind_some, Option.isSome_map]
    exact (Script.check_iff _ _).mpr subsequent

theorem checkChain_length (accepted : AcceptedChain (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
    (run : checkChain source blocks = some accepted) : accepted.result.chain.length = blocks.length := by
  obtain ⟨original, _, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨result, acceptedRun, exactAccepted⟩ := Option.map_eq_some_iff.mp rest
  subst accepted
  exact Script.result_length original blocks result acceptedRun

/-- Declarative independent-body and added-clause evidence suffices to
    produce an actual checked chain with the relative free comparison. -/
theorem compile_and_compare (read : ChainClauses source blocks) :
    ∃ accepted, checkChain source blocks = some accepted ∧
      ∀ {X : Diagram.{m,m,m} J} (oldRows : accepted.original.Rows X),
        (blocks.length = 0 → accepted.original.Full oldRows) →
          Nonempty (Chain.Comparison oldRows accepted.result.chain) := by
  obtain ⟨accepted, exactCheck⟩ := Option.isSome_iff_exists.mp ((checkChain_iff source blocks).mpr read)
  refine ⟨accepted, exactCheck, ?_⟩
  intro X rows empty
  exact Chain.compare rows accepted.result.chain (fun noBlocks =>
    empty ((checkChain_length source blocks accepted exactCheck).symm.trans noBlocks))

end FiniteRawAppend

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
