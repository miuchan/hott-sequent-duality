import CubicalNativeResidualDecisionResume

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.AdaptiveResidualDecisions

open ScheduledRussellProducts (Small)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Marker Located markedRoots)
open NativeJudgement (CompatibleStep)
open GeneratedFormation (Names Resolver)
open ResidualReceiptDiscovery (Hints)
open ResidualReceiptCatalogue (ScopedProof View)
open ResidualDecisionCatalogue (Decision Entry overlay)
open SimpleFunctions (ReductionPath)

universe u

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

/-- List the actual typed proof occurrences, counting a repeated proof
    separately at each position of its native derivation. -/
def premises :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {a : Section A} →
    NativeJudgement true scope a → List ScopedProof
  | _, _, _, _, _, proof => ScopedProof.ofProof (pack proof) ::
    match proof with
    | .supplied _ _ | .variable _ _ => []
    | .substitute _ _ inside | .lambda _ inside | .first _ inside | .second _ inside
    | .convert _ _ inside | .path inside | .pathApply _ _ inside _ | .unglue _ inside => premises inside
    | .apply _ left right | .pair _ left right | .glue _ left right _ | .russell _ left right =>
      premises left ++ premises right
    | .pathAt ends body _ => premises body ++ (premises (ends false) ++ premises (ends true))
    | .kan _ _ cap walls _ => premises cap ++ (List.ofFn fun i => premises (walls i)).flatten
termination_by structural _ _ _ _ _ proof => proof

private abbrev Seen (mark : Marker) (sites : List ScopedProof) :=
  ∃ site ∈ sites, mark site.proof.proof

private theorem Seen.through {mark : Marker} {inside outside : List ScopedProof}
    (found : Seen mark inside) (includeSite : ∀ site ∈ inside, site ∈ outside) : Seen mark outside := by
  obtain ⟨site, listed, witness⟩ := found
  exact ⟨site, includeSite site listed, witness⟩

private theorem marked_listed {mark : Marker} {before after : NativeJudgement true scope a}
    (position : CompatibleStep (markedRoots mark) before after) : Seen mark (premises before) := by
  induction position with
  | root actual =>
    exact ⟨ScopedProof.ofProof (pack _), by rw [premises.eq_def]; exact List.mem_cons_self, actual.1⟩
  | underCut _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | lambda _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | applyFn _ _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | applyArg _ _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | pairLeft _ _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | pairRight _ _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | first _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | second _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | convert _ _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | path _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | pathBody _ _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | pathEndpoint _ _ side _ _ inside =>
    cases side <;> exact inside.through (fun site listed => by simp [premises, listed])
  | pathApply _ _ _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | kanCap _ _ _ _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | kanWall _ _ _ _ row _ _ inside =>
    apply inside.through
    intro site listed
    simp only [premises, List.mem_cons, List.mem_append, List.mem_flatten, List.mem_ofFn]
    exact .inr (.inr ⟨_, ⟨row, rfl⟩, listed⟩)
  | glueBase _ _ _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | gluePart _ _ _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | unglue _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | russellCode _ _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])
  | russellValue _ _ _ inside => exact inside.through (fun site listed => by simp [premises, listed])

theorem exists_listed_mark {mark : Marker} {current : NativeCutProof scope}
    (location : Located mark current.proof) : Seen mark (premises current.proof) :=
  marked_listed (location.applyRoot (roots := markedRoots mark) ⟨location.marked, rfl⟩)

private theorem countP_strict {X : Type u} (list : List X) (old new : X → Bool)
    (monotone : ∀ item ∈ list, new item = true → old item = true)
    (changed : ∃ item ∈ list, old item = true ∧ new item = false) :
    list.countP new < list.countP old := by
  have split := List.countP_eq_countP_filter_add list old new
  have agrees : (list.filter new).countP old = list.countP new := by
    rw [List.countP_filter]
    apply List.countP_congr
    intro item present
    cases found : new item with
    | false => simp only [Bool.and_false, Bool.false_eq_true]
    | true => simp only [monotone item present found, Bool.and_true]
  have lost : 0 < (list.filter fun item => !new item).countP old := by
    obtain ⟨item, listed, was, now⟩ := changed
    apply List.countP_pos_iff.mpr
    exact ⟨item, List.mem_filter.mpr ⟨listed, by simp [now]⟩, was⟩
  omega

variable {names : Names} (forms : Resolver names) (probes : CombinedResidualExecution.Probes)
  (hints : Hints) (checks : Integrated.Partial.Query) {Key : Type u} (view : View Key) [DecidableEq Key]

private abbrev currentChecks (entries : List (Entry view)) : Integrated.Partial.Query := overlay view entries checks

private abbrev effective (entries : List (Entry view)) : Integrated.Partial.Query :=
  CombinedResidualExecution.localChecks (currentChecks checks view entries)

private def unresolved (entries : List (Entry view)) (site : ScopedProof) : Bool :=
  (effective checks view entries site.proof.proof).isNone

/-- Count unanswered queries on the live proof, including obligations
    under binders, equations at endpoints and individual Kan walls. -/
def pendingCount (entries : List (Entry view)) (proof : NativeCutProof scope) : Nat :=
  (premises proof.proof).countP (unresolved checks view entries)

private theorem unresolved_iff (entries : List (Entry view)) (site : ScopedProof) :
    unresolved checks view entries site = true ↔
      checks site.proof.proof = none ∧ ResidualDecisionCatalogue.query view entries site.proof.proof = none ∧
        NativeCutProof.ConstructorTerminals.query site.proof.proof = none := by
  change ((overlay view entries checks site.proof.proof).orElse
    (fun _ => NativeCutProof.ConstructorTerminals.query site.proof.proof)).isNone = true ↔ _
  cases selected : overlay view entries checks site.proof.proof with
  | none =>
    obtain ⟨base, table⟩ := (ResidualDecisionCatalogue.overlay_none_iff view entries checks site.proof.proof).mp selected
    simp only [Option.orElse_none, Option.isNone_iff_eq_none, base, table, true_and]
  | some reply =>
    constructor
    · intro denied
      cases denied
    · rintro ⟨base, table, _⟩
      have absent := (ResidualDecisionCatalogue.overlay_none_iff view entries checks site.proof.proof).mpr ⟨base, table⟩
      rw [selected] at absent
      contradiction

private theorem more_decisions (entries : List (Entry view)) (fresh : Entry view) (site : ScopedProof)
    (missing : unresolved checks view (fresh :: entries) site = true) :
    unresolved checks view entries site = true := by
  obtain ⟨base, table, constructor⟩ := (unresolved_iff checks view (fresh :: entries) site).mp missing
  have earlier : ResidualDecisionCatalogue.query view entries site.proof.proof = none := by
    cases answered : ResidualDecisionCatalogue.query view entries site.proof.proof with
    | none => rfl
    | some answer =>
      have ready : (ResidualDecisionCatalogue.query view entries site.proof.proof).isSome = true := by rw [answered]; rfl
      obtain ⟨row, listed, same⟩ := (ResidualDecisionCatalogue.query_iff view entries site.proof.proof).mp ready
      have added := (ResidualDecisionCatalogue.query_iff view (fresh :: entries) site.proof.proof).mpr
        ⟨row, List.mem_cons_of_mem _ listed, same⟩
      rw [table] at added
      contradiction
  exact (unresolved_iff checks view entries site).mpr ⟨base, earlier, constructor⟩

theorem pendingCount_drops (entries : List (Entry view)) {proof : NativeCutProof scope}
    (position : Located (Integrated.Partial.pending (effective checks view entries)) proof.proof)
    (fresh : Entry view) (exact : fresh.site = ScopedProof.ofProof (pack position.proof)) :
    pendingCount checks view (fresh :: entries) proof < pendingCount checks view entries proof := by
  apply countP_strict
  · intro site _
    exact more_decisions checks view entries fresh site
  · obtain ⟨site, listed, marked⟩ :=
      marked_listed (mark := fun premise => ScopedProof.ofProof (pack premise) = ScopedProof.ofProof (pack position.proof))
        (position.applyRoot ⟨rfl, rfl⟩)
    have canonical : ScopedProof.ofProof site.proof = site := by cases site; rfl
    have exactSite : site = fresh.site := canonical.symm.trans (marked.trans exact.symm)
    have oldMissing : unresolved checks view entries site = true := by
      have untested := position.marked
      change effective checks view entries position.proof = none at untested
      have same : site = ScopedProof.ofProof (pack position.proof) := exactSite.trans exact
      rw [same]
      change (effective checks view entries position.proof).isNone = true
      rw [untested]
      rfl
    have improved : unresolved checks view (fresh :: entries) site = false := by
      cases still : unresolved checks view (fresh :: entries) site with
      | false => rfl
      | true =>
        have ready := (ResidualDecisionCatalogue.query_iff view (fresh :: entries) site.proof.proof).mpr
          ⟨fresh, List.mem_cons_self, exactSite.symm.trans canonical.symm⟩
        rw [((unresolved_iff checks view (fresh :: entries) site).mp still).2.1] at ready
        contradiction
    exact ⟨site, listed, oldMissing, improved⟩

/-- Each answer is indexed by the exact scoped premise requested by the
    scheduler. Missing support is represented by an empty option. -/
abbrev Inspector := (site : ScopedProof) → Option (Decision site)

variable (inspect : Inspector)

inductive Refused (site : ScopedProof) : Prop where
  | unnamed (missing : view.key site = none)
  | unanswered (missing : inspect site = none)

structure Blocked (source : NativeCutProof scope) where
  start : NativeCutProof scope
  earlier : ReductionPath Integrated.Exact source start
  entries : List (Entry view)
  ending : CombinedResidualExecution.Stalled forms probes hints (currentChecks checks view entries) start
  location : Located (Integrated.Partial.pending (effective checks view entries)) ending.search.search.last.proof
  refused : Refused view inspect (ScopedProof.ofProof (pack location.proof))

inductive Result (source : NativeCutProof scope) where
  | terminal (finished : Integrated.Result source)
  | blocked (remaining : Blocked forms probes hints checks view inspect source)

def Result.last {source : NativeCutProof scope} : Result forms probes hints checks view inspect source → NativeCutProof scope
  | .terminal finished => finished.last
  | .blocked remaining => remaining.ending.search.search.last

theorem Result.trace {source : NativeCutProof scope} (result : Result forms probes hints checks view inspect source) :
    ReductionPath Integrated.Exact source result.last := by
  cases result with
  | terminal finished => exact finished.trace
  | blocked remaining => exact remaining.earlier.trans remaining.ending.search.search.trace

theorem Result.reads {source : NativeCutProof scope} (result : Result forms probes hints checks view inspect source) :
    result.last.inferredMember = source.inferredMember :=
  (Integrated.trace_reads result.trace).symm

private def Result.prepend {source target : NativeCutProof scope} (preparation : ReductionPath Integrated.Exact source target) :
    Result forms probes hints checks view inspect target → Result forms probes hints checks view inspect source
  | .terminal complete => .terminal (complete.prepend preparation)
  | .blocked waiting => .blocked { waiting with earlier := preparation.trans waiting.earlier }

private structure State (scope : Telescope c n) where
  proof : NativeCutProof scope
  entries : List (Entry view)

private abbrev Earlier (scope : Telescope c n) :=
  Relation.TransGen (fun next first : NativeCutProof scope => Integrated.Exact first next)

private def measure (state : State view scope) :=
  (state.proof, pendingCount checks view state.entries state.proof)

private abbrev Lower (last before : State view scope) :=
  Prod.Lex (Earlier scope) Nat.lt (measure checks view last) (measure checks view before)

private theorem lower_wf : WellFounded (Lower checks view (scope := scope)) :=
  InvImage.wf (measure checks view)
    (Prod.lex ⟨Earlier scope, Integrated.exact_stronglyNormalizing.transGen⟩ Nat.lt_wfRel).wf

private theorem earlier_or_same {first last : NativeCutProof scope} (trace : ReductionPath Integrated.Exact first last) :
    last = first ∨ Earlier scope last first := by
  induction trace with
  | refl => exact .inl rfl
  | more edge _ tail =>
    rcases tail with rfl | strict
    · exact .inr (.single edge)
    · exact .inr (.tail strict edge)

private theorem lower_after_answer (state : State view scope) {current : NativeCutProof scope}
    (trace : ReductionPath Integrated.Exact state.proof current)
    (position : Located (Integrated.Partial.pending (effective checks view state.entries)) current.proof)
    (fresh : Entry view) (exactSite : fresh.site = ScopedProof.ofProof (pack position.proof)) :
    Lower checks view ⟨current, fresh :: state.entries⟩ state := by
  rcases earlier_or_same trace with same | earlier
  · have smaller := pendingCount_drops checks view state.entries position fresh exactSite
    rw [same] at smaller
    change Prod.Lex (Earlier scope) Nat.lt (current, _) (state.proof, _)
    rw [same]
    exact .right _ smaller
  · exact .left _ _ earlier

private def pendingLocation {entries : List (Entry view)} {source : NativeCutProof scope}
    (ending : CombinedResidualExecution.Stalled forms probes hints (currentChecks checks view entries) source) :
    Located (Integrated.Partial.pending (effective checks view entries)) ending.search.search.last.proof := by
  cases stopped : ending.search.search.stop with
  | terminal finished =>
    have missing := ending.terminalMissing
    unfold FiniteResidualExecution.readTerminal at missing
    rw [stopped] at missing
    contradiction
  | pending location => exact location

private def advance (state : State view scope)
    (recurse : ∀ after, Lower checks view after state → Result forms probes hints checks view inspect after.proof) :
    Result forms probes hints checks view inspect state.proof :=
  match CombinedResidualExecution.run forms probes hints (currentChecks checks view state.entries) state.proof with
  | .terminal finished => .terminal finished
  | .stalled ending =>
    let location := pendingLocation forms probes hints checks view ending
    let site := ScopedProof.ofProof (pack location.proof)
    let blocked (reason : Refused view inspect site) : Result forms probes hints checks view inspect state.proof :=
      .blocked ⟨state.proof, .refl _, state.entries, ending, location, reason⟩
    match named : view.key site with
    | none => blocked (.unnamed named)
    | some code =>
      match answered : inspect site with
      | none => blocked (.unanswered answered)
      | some decision =>
        let fresh : Entry view := ⟨site, code, named, decision⟩
        let continued := recurse ⟨ending.search.search.last, fresh :: state.entries⟩
          (lower_after_answer checks view state ending.search.search.trace location fresh rfl)
        continued.prepend forms probes hints checks view inspect ending.search.search.trace

/-- Ask for a decision only at the actual pending position. A round
    either lowers the proof in the native relation or, at the identical
    proof, reduces its finite number of unanswered occurrences. -/
def run (source : NativeCutProof scope) (entries : List (Entry view)) :
    Result forms probes hints checks view inspect source :=
  (lower_wf checks view).fix (C := fun state => Result forms probes hints checks view inspect state.proof)
    (advance forms probes hints checks view inspect) ⟨source, entries⟩

/-- Start adaptive inspection at an existing stalled report, retaining
    its exact prefix from the original compiled proof. -/
def resume {source : NativeCutProof scope} (stalled : CombinedResidualExecution.Stalled forms probes hints checks source)
    (entries : List (Entry view)) : Result forms probes hints checks view inspect source :=
  (run forms probes hints checks view inspect stalled.search.search.last entries).prepend
    forms probes hints checks view inspect stalled.search.search.trace

/-- An inspector need only respond at genuine pending positions of
    reachable proofs. It can leave unrelated semantic data unspecified. -/
def Covered (source : NativeCutProof scope) : Prop :=
  ∀ current, ReductionPath Integrated.Exact source current → ∀ entries : List (Entry view),
    ∀ position : Located (Integrated.Partial.pending (effective checks view entries)) current.proof,
      let site := ScopedProof.ofProof (pack position.proof)
      (view.key site).isSome = true ∧ (inspect site).isSome = true

private theorem notBlocked {source : NativeCutProof scope}
    (covered : Covered checks view inspect source) (waiting : Blocked forms probes hints checks view inspect source) : False := by
  obtain ⟨named, answered⟩ := covered _ (waiting.earlier.trans waiting.ending.search.search.trace)
    waiting.entries waiting.location
  cases refused : waiting.refused with
  | unnamed missing =>
    rw [missing] at named
    contradiction
  | unanswered missing =>
    rw [missing] at answered
    contradiction

def runCovered (source : NativeCutProof scope) (entries : List (Entry view))
    (covered : Covered checks view inspect source) : Integrated.Result source :=
  match run forms probes hints checks view inspect source entries with
  | .terminal finished => finished
  | .blocked waiting => (notBlocked forms probes hints checks view inspect covered waiting).elim

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.AdaptiveResidualDecisions
