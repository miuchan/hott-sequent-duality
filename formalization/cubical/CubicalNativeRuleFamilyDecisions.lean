import CubicalNativeCombinedResidualExecution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.Integrated.Partial.RuleFamilyDecisions

open ScheduledRussellProducts (Small)
open NativeJudgement.StepSearch (Inspection OptionalQuery)
open PartialPrincipalSearch (Located)
open RecursiveSystemTerms (pack)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

/-- The semantic checks in the original integrated local query. Structural
    cut detection is already decisive. -/
inductive Family where
  | ordinary | rebuilt | identity | boundary | inverse
  | mixedKan | movedNat | mixedPath | mixedGlue
  | rebuiltPath | quotedPath | rebuiltGlue | rebuiltSigma | rebuiltPi
  deriving DecidableEq, Repr

def Family.rules : Family → NativeJudgement.RootRelation
  | .ordinary => strategyRoots
  | .rebuilt => Rebuilt.repairRoots
  | .identity => identityRoots
  | .boundary => boundaryRepairs
  | .inverse => conversions
  | .mixedKan => mixedKanRoots
  | .movedNat => movedNatRoots
  | .mixedPath => mixedPathRoots
  | .mixedGlue => mixedGlueRoots
  | .rebuiltPath => rebuiltPathRoots
  | .quotedPath => quotedPathRoots
  | .rebuiltGlue => rebuiltGlueRoots
  | .rebuiltSigma => rebuiltSigmaRoots
  | .rebuiltPi => rebuiltPiRoots

def Family.eligible (family : Family) (proof : NativeJudgement true scope a) : Bool :=
  match family with
  | .ordinary => principalHead proof
  | .rebuilt => Rebuilt.repairHead proof
  | .identity => Rebuilt.identityHead proof
  | .boundary => boundaryHead proof
  | .inverse => inversePairHead proof
  | .mixedKan => mixedKanHead proof
  | .movedNat => movedNatHead proof
  | .mixedPath | .rebuiltPath | .quotedPath => mixedPathHead proof
  | .mixedGlue | .rebuiltGlue => mixedGlueHead proof
  | .rebuiltSigma => rebuiltSigmaHead proof
  | .rebuiltPi => rebuiltPiHead proof

theorem Family.required (family : Family) {before after : NativeJudgement true scope a}
    (move : family.rules.moves before after) : family.eligible before = true := by
  cases family with
  | ordinary => exact principalHead_required move
  | rebuilt => exact Rebuilt.repairHead_required move
  | identity => exact Rebuilt.identityHead_required move
  | boundary => exact boundaryHead_required move
  | inverse => exact inversePairHead_required move
  | mixedKan => exact mixedKanHead_required move
  | movedNat => exact movedNatHead_required move
  | mixedPath => exact mixedPathHead_required move
  | mixedGlue => exact mixedGlueHead_required move
  | rebuiltPath => exact rebuiltPathHead_required move
  | quotedPath => exact quotedPathHead_required move
  | rebuiltGlue => exact rebuiltGlueHead_required move
  | rebuiltSigma => exact rebuiltSigmaHead_required move
  | rebuiltPi => exact rebuiltPiHead_required move

def Family.check (checks : LocalChecks) (family : Family) : CheckAt family.rules family.eligible :=
  match family with
  | .ordinary => checks.ordinary
  | .rebuilt => checks.rebuilt
  | .identity => checks.identity
  | .boundary => checks.boundary
  | .inverse => checks.inverse
  | .mixedKan => checks.mixedKan
  | .movedNat => checks.movedNat
  | .mixedPath => checks.mixedPath
  | .mixedGlue => checks.mixedGlue
  | .rebuiltPath => checks.rebuiltPath
  | .quotedPath => checks.quotedPath
  | .rebuiltGlue => checks.rebuiltGlue
  | .rebuiltSigma => checks.rebuiltSigma
  | .rebuiltPi => checks.rebuiltPi

/-- A request names a family whose syntactic test fired and whose
    original typed reader did not answer at this exact premise. -/
structure Gap (checks : LocalChecks) (proof : NativeJudgement true scope a) where
  family : Family
  eligible : family.eligible proof = true
  missing : (family.check checks) proof eligible = none

abbrev Responder (checks : LocalChecks) :=
  ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
    (proof : NativeJudgement true scope a) (request : Gap checks proof),
      Option (Inspection request.family.rules.moves proof)

/-- The same typed grouping and priority of root families as the
    original query, retaining the family names for diagnostics. -/
inductive Schedule : NativeJudgement.RootRelation → Type 1 where
  | cuts : Schedule NativeJudgement.innermostCutRoots
  | family (tag : Family) : Schedule tag.rules
  | union {left right : NativeJudgement.RootRelation} : Schedule left → Schedule right → Schedule (left.union right)

def Schedule.query (checks : LocalChecks) : {roots : NativeJudgement.RootRelation} → Schedule roots → OptionalQuery roots
  | _, .cuts => OptionalQuery.complete NativeJudgement.StepSearch.cutQuery
  | _, .family tag => OptionalQuery.gate tag.eligible tag.required (tag.check checks)
  | _, .union left right => OptionalQuery.union (left.query checks) (right.query checks)

def Schedule.gaps (checks : LocalChecks) : {roots : NativeJudgement.RootRelation} → Schedule roots →
    (proof : NativeJudgement true scope a) → List (Gap checks proof)
  | _, .cuts, _ => []
  | _, .family tag, proof =>
    if eligible : tag.eligible proof = true then
      match answered : (tag.check checks) proof eligible with
      | none => [⟨tag, eligible, answered⟩]
      | some _ => []
    else []
  | _, .union left right, proof => left.gaps checks proof ++ right.gaps checks proof

def Schedule.resolve (checks : LocalChecks) (respond : Responder checks) :
    {roots : NativeJudgement.RootRelation} → Schedule roots → OptionalQuery roots
  | _, .cuts => OptionalQuery.complete NativeJudgement.StepSearch.cutQuery
  | _, .family tag => OptionalQuery.gate tag.eligible tag.required (fun proof eligible =>
      match answered : (tag.check checks) proof eligible with
      | none => respond proof ⟨tag, eligible, answered⟩
      | some result => some result)
  | _, .union left right => OptionalQuery.union (left.resolve checks respond) (right.resolve checks respond)

private theorem union_available {left right : NativeJudgement.RootRelation} (first : OptionalQuery left) (later : OptionalQuery right)
    (proof : NativeJudgement true scope a) (hasFirst : (first proof).isSome = true)
    (hasLater : (later proof).isSome = true) : ((first.union later) proof).isSome = true := by
  obtain ⟨before, firstRead⟩ := Option.isSome_iff_exists.mp hasFirst
  obtain ⟨after, laterRead⟩ := Option.isSome_iff_exists.mp hasLater
  unfold OptionalQuery.union
  dsimp only
  rw [firstRead]
  cases before with
  | found => rfl
  | absent => rw [laterRead]; cases after <;> rfl

theorem Schedule.available {roots : NativeJudgement.RootRelation} (schedule : Schedule roots) (checks : LocalChecks)
    (respond : Responder checks) (proof : NativeJudgement true scope a)
    (covers : ∀ gap ∈ schedule.gaps checks proof, (respond proof gap).isSome = true) :
    ((schedule.resolve checks respond) proof).isSome = true := by
  induction schedule with
  | cuts => rfl
  | family tag =>
    unfold Schedule.resolve OptionalQuery.gate
    dsimp only
    split
    · rename_i eligible
      split
      · rename_i missing
        apply covers
        simp only [Schedule.gaps, dite_eq_left eligible]
        split
        · exact List.mem_cons_self
        · rename_i result impossible
          rw [missing] at impossible
          contradiction
      · rfl
    · rfl
  | union left right leftComplete rightComplete =>
    exact union_available _ _ proof
      (leftComplete (fun gap listed => covers gap (List.mem_append_left _ listed)))
      (rightComplete (fun gap listed => covers gap (List.mem_append_right _ listed)))

private theorem Schedule.resolve_empty {roots : NativeJudgement.RootRelation} (schedule : Schedule roots) (checks : LocalChecks) :
    @Eq (OptionalQuery roots) (schedule.resolve checks (fun _ _ => none)) (schedule.query checks) := by
  induction schedule with
  | cuts => rfl
  | family tag =>
    unfold Schedule.resolve Schedule.query OptionalQuery.gate
    funext c n scope A member proof
    dsimp only
    split
    · split <;> symm <;> assumption
    · rfl
  | union left right leftEmpty rightEmpty =>
    unfold Schedule.resolve Schedule.query
    rw [leftEmpty, rightEmpty]

theorem Schedule.gaps_nonempty {roots : NativeJudgement.RootRelation} (schedule : Schedule roots) (checks : LocalChecks)
    (proof : NativeJudgement true scope a) (undecided : schedule.query checks proof = none) :
    schedule.gaps checks proof ≠ [] := by
  intro empty
  have ready := schedule.available checks (fun _ _ => none) proof (fun request present => by
    rw [empty] at present
    exact (List.not_mem_nil present).elim)
  have same := congrArg (fun check : OptionalQuery roots => check proof) (schedule.resolve_empty checks)
  change (schedule.resolve checks (fun _ _ => none)) proof = schedule.query checks proof at same
  rw [same, undecided] at ready
  contradiction

def integrated : Schedule searchRoots :=
  .union
    (.union .cuts (.union (.union (.family .ordinary) (.family .rebuilt)) (.family .identity)))
    (.union (.family .boundary)
      (.union (.family .inverse)
        (.union
          (.union (.family .mixedKan) (.union (.family .movedNat) (.family .mixedPath)))
          (.union (.family .mixedGlue)
            (.union (.union (.family .rebuiltPath) (.family .quotedPath))
              (.union (.family .rebuiltGlue) (.union (.family .rebuiltSigma) (.family .rebuiltPi))))))))

theorem query_exact (checks : LocalChecks) : @Eq Query (integrated.query checks) checks.query := rfl

theorem missing_families (checks : LocalChecks) (proof : NativeJudgement true scope a)
    (missing : checks.query proof = none) : integrated.gaps checks proof ≠ [] :=
  integrated.gaps_nonempty checks proof missing

theorem generated_variable_families {names : GeneratedFormation.Names} (forms : GeneratedFormation.Resolver names)
    (scope : Telescope c n) (index : Fin n) :
    (integrated.gaps (LocalChecks.generated forms) (.variable scope index)).map Gap.family = [.boundary] := rfl

/-- Preserve each previous integrated answer and ask for family
    responses only at the remaining unanswered queries. -/
def withResponses (checks : LocalChecks) (respond : Responder checks) : Query :=
  fun proof => (checks.query proof).orElse fun _ => integrated.resolve checks respond proof

theorem withResponses_preserves (checks : LocalChecks) (respond : Responder checks) (proof : NativeJudgement true scope a)
    {answer : Inspection searchRoots.moves proof} (selected : checks.query proof = some answer) :
    withResponses checks respond proof = some answer := by
  change (checks.query proof).orElse _ = some answer
  rw [selected]
  rfl

def inspector (checks : LocalChecks) (respond : Responder checks) :
    (site : RecursiveSystemTerms.DependentNat.Unified.ResidualReceiptCatalogue.ScopedProof) →
      Option (Inspection searchRoots.moves site.proof.proof) :=
  fun site => withResponses checks respond site.proof.proof

/-- It suffices to answer the particular family requests at originally
    pending locations of reachable native proofs. -/
def Covered (checks : LocalChecks) (respond : Responder checks) (source : NativeCutProof scope) : Prop :=
  ∀ current, ReductionPath Integrated.Exact source current →
    ∀ position : Located (pending checks.query) current.proof,
      ∀ request ∈ integrated.gaps checks position.proof, (respond position.proof request).isSome = true

theorem no_pending_of_covered (checks : LocalChecks) (respond : Responder checks) {source : NativeCutProof scope}
    (covered : Covered checks respond source) (current : NativeCutProof scope) (trace : ReductionPath Integrated.Exact source current)
    (position : Located (pending (withResponses checks respond)) current.proof) : False := by
  have missing : withResponses checks respond position.proof = none := position.marked
  change (checks.query position.proof).orElse _ = none at missing
  cases original : checks.query position.proof with
  | some found =>
    rw [original] at missing
    contradiction
  | none =>
    let before : Located (pending checks.query) current.proof :=
      ⟨position.context, position.count, position.scope, position.type, position.member,
        position.proof, original, position.frame⟩
    have decided := integrated.available checks respond position.proof (covered current trace before)
    rw [original, Option.orElse_none] at missing
    rw [missing] at decided
    contradiction

def normalizeCovered (checks : LocalChecks) (respond : Responder checks) (source : NativeCutProof scope)
    (covered : Covered checks respond source) : Integrated.Result source :=
  let searched := Integrated.Partial.run (withResponses checks respond) source
  match searched.stop with
  | .terminal terminal => ⟨searched.last, searched.trace, terminal, searched.reads⟩
  | .pending position => (no_pending_of_covered checks respond covered searched.last searched.trace position).elim

section Catalogue

open RecursiveSystemTerms.DependentNat.Unified.ResidualReceiptCatalogue (ScopedProof View)

universe u

/-- A family-scoped answer can exclude its own rule family while
    other families at the same proof stay open. -/
structure Entry {Key : Type u} (view : View Key) where
  family : Family
  site : ScopedProof
  code : Key
  named : view.key site = some code
  answer : Inspection family.rules.moves site.proof.proof

variable {Key : Type u} (view : View Key) [DecidableEq Key] (entries : List (Entry view))

private def readEntry (family : Family) (site : ScopedProof) (code : Key) (named : view.key site = some code)
    (row : Entry view) : Option (Inspection family.rules.moves site.proof.proof) :=
  if sameFamily : row.family = family then
    if sameKey : row.code = code then
      some (by
        have sameSite := view.reflects (sameKey ▸ row.named) named
        cases row with
        | mk known stored oldCode registered value =>
          dsimp only at sameFamily sameSite
          subst known
          subst stored
          exact value)
    else none
  else none

def lookup (family : Family) (site : ScopedProof) : Option (Inspection family.rules.moves site.proof.proof) :=
  match named : view.key site with
  | none => none
  | some code => entries.findSome? (readEntry view family site code named)

theorem lookup_of_named (row : Entry view) (listed : row ∈ entries) (site : ScopedProof)
    (named : view.key site = some row.code) : (lookup view entries row.family site).isSome = true := by
  unfold lookup
  split
  · rename_i absent
    rw [named] at absent
    contradiction
  · rename_i code read
    have same : row.code = code := Option.some.inj (named.symm.trans read)
    exact List.findSome?_isSome_iff.mpr ⟨row, listed, by simp [readEntry, same]⟩

def registered (checks : LocalChecks) : Responder checks :=
  fun proof request => lookup view entries request.family (ScopedProof.ofProof (pack proof))

theorem registered_answers (checks : LocalChecks) (proof : NativeJudgement true scope a) (request : Gap checks proof)
    (provided : ∃ row ∈ entries, row.family = request.family ∧
      view.key (ScopedProof.ofProof (pack proof)) = some row.code) :
    (registered view entries checks proof request).isSome = true := by
  obtain ⟨row, listed, tag, named⟩ := provided
  change (lookup view entries request.family (ScopedProof.ofProof (pack proof))).isSome = true
  rw [← tag]
  exact lookup_of_named view entries row listed _ named

/-- The catalogue need only cover named active requests in reachable
    pending premises. Typed positive and negative replies complete the
    original scheduler on these inputs. -/
def normalizeRegistered (checks : LocalChecks) (source : NativeCutProof scope)
    (covers : ∀ current, ReductionPath Integrated.Exact source current →
      ∀ position : Located (pending checks.query) current.proof,
        ∀ request ∈ integrated.gaps checks position.proof,
          ∃ row ∈ entries, row.family = request.family ∧
            view.key (ScopedProof.ofProof (pack position.proof)) = some row.code) : Integrated.Result source :=
  normalizeCovered checks (registered view entries checks) source
    (fun current trace position request listed =>
      registered_answers view entries checks position.proof request (covers current trace position request listed))

end Catalogue

section Reports

open GeneratedFormation (Names Resolver)
open RecursiveSystemTerms.DependentNat.Unified
open RecursiveSystemTerms.DependentNat.Unified.ResidualReceiptDiscovery (Hints)

/-- The pending position retains the exact scope and frame, together
    with the named families that still lack a decision there. -/
structure Report (checks : LocalChecks) (current : NativeCutProof scope) where
  position : Located (pending checks.query) current.proof
  requests : List (Gap checks position.proof)
  exactRequests : requests = integrated.gaps checks position.proof
  nonempty : requests ≠ []

private theorem original_pending (checks : LocalChecks) (respond : Responder checks) (proof : NativeJudgement true scope a)
    (missing : CombinedResidualExecution.localChecks (withResponses checks respond) proof = none) :
    checks.query proof = none := by
  cases original : checks.query proof with
  | none => rfl
  | some received =>
    change ((withResponses checks respond) proof).orElse _ = none at missing
    rw [withResponses_preserves checks respond proof original] at missing
    contradiction

/-- Open the actual reported residual of the combined scheduler and
    recover exactly the unresolved gated checks at its pending premise. -/
def diagnose {names : Names} (forms : Resolver names) (probes : CombinedResidualExecution.Probes)
    (hints : Hints) (checks : LocalChecks) (respond : Responder checks) {source : NativeCutProof scope}
    (ending : CombinedResidualExecution.Stalled forms probes hints (withResponses checks respond) source) :
    Report checks ending.search.search.last := by
  cases stopped : ending.search.search.stop with
  | terminal certificate =>
    have missing := ending.terminalMissing
    unfold FiniteResidualExecution.readTerminal at missing
    rw [stopped] at missing
    contradiction
  | pending current =>
    have unknown := original_pending checks respond current.proof current.marked
    let position : Located (pending checks.query) ending.search.search.last.proof :=
      ⟨current.context, current.count, current.scope, current.type, current.member,
        current.proof, unknown, current.frame⟩
    exact ⟨position, integrated.gaps checks position.proof, rfl, missing_families checks position.proof unknown⟩

end Reports

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.Integrated.Partial.RuleFamilyDecisions
