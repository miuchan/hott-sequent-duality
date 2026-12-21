import CubicalNativeGeneratedNormalization
import CubicalNativePrincipalObligationLocations
import CubicalNativePrincipalPremisePeaks
import CubicalNativeDefinitiveOrdinaryHeads
import CubicalNativeConversionDecisions

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement.StepSearch

open ScheduledRussellProducts (Small)

abbrev OptionalQuery (roots : RootRelation) :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A},
    (proof : NativeJudgement true s a) → Option (Inspection roots.moves proof)

def OptionalQuery.complete {roots : RootRelation} (check : RootQuery roots) : OptionalQuery roots :=
  fun before => some (check before)

/-- A missing answer from one rule cannot suppress an available answer
    from another. Both negatives are needed to certify the union absent. -/
def OptionalQuery.union {left right : RootRelation} (first : OptionalQuery left) (later : OptionalQuery right) :
    OptionalQuery (left.union right) := fun before =>
  match first before with
  | some (.found ⟨next, move⟩) => some (.found ⟨next, .inl move⟩)
  | some (.absent noFirst) =>
    match later before with
    | some (.found ⟨next, move⟩) => some (.found ⟨next, .inr move⟩)
    | some (.absent noLater) => some (.absent fun next move => move.elim (noFirst next) (noLater next))
    | none => none
  | none =>
    match later before with
    | some (.found ⟨next, move⟩) => some (.found ⟨next, .inr move⟩)
    | _ => none

def OptionalQuery.gate {roots : RootRelation}
    (candidate : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A},
      NativeJudgement true s a → Bool)
    (needed : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
      {before after : NativeJudgement true s a}, roots.moves before after → candidate before = true)
    (check : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
      (before : NativeJudgement true s a), candidate before = true → Option (Inspection roots.moves before)) :
    OptionalQuery roots := fun before =>
  if eligible : candidate before = true then check before eligible
  else some (.absent fun _ edge => eligible (needed edge))

def chosenRoots {roots : RootRelation} (query : OptionalQuery roots) : RootRelation where
  moves before after := ∃ edge : roots.moves before after, query before = some (.found ⟨after, edge⟩)

theorem chosen_includes {roots : RootRelation} (query : OptionalQuery roots) : (chosenRoots query).Subset roots :=
  fun step => step.1

def chosenQuery {roots : RootRelation} (query : OptionalQuery roots) : RootQuery (chosenRoots query) := fun before =>
  match result : query before with
  | some (.found ⟨next, edge⟩) => .found ⟨next, edge, result⟩
  | some (.absent noMove) => .absent fun next ⟨edge, _⟩ => noMove next edge
  | none => .absent fun _ ⟨_, positive⟩ => by simp only [result] at positive; contradiction

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement.StepSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.Integrated.Partial

open NativeJudgement (CompatibleStep innermostCutRoots)
open NativeJudgement.StepSearch (Inspection OptionalQuery RootQuery chosenRoots chosen_includes chosenQuery cutQuery inspect)
open PartialPrincipalSearch (Located MarkQuery Marker locateMarked locateMarked_complete markedRoots)
open RecursiveSystemTerms (pack)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}

abbrev Query := OptionalQuery searchRoots

/-- Structural cuts are always queried independently of whatever
    semantic decisions are available for the other integrated rules. -/
abbrev available (check : Query) := innermostCutRoots.union (chosenRoots check)

private def availableQuery (check : Query) : RootQuery (available check) := fun before =>
  match cutQuery before with
  | .found ⟨next, edge⟩ => .found ⟨next, .inl edge⟩
  | .absent noCut =>
    match chosenQuery check before with
    | .found ⟨next, edge⟩ => .found ⟨next, .inr edge⟩
    | .absent noRule => .absent fun next edge => edge.elim (noCut next) (noRule next)

private theorem available_includes (check : Query) : (available check).Subset searchRoots :=
  fun edge => edge.elim (fun cut => .inl (.inl cut)) (chosen_includes check)

abbrev pending (check : Query) : Marker := fun before => check before = none

private def detect (check : Query) : MarkQuery (pending check) := fun before =>
  match result : check before with
  | none => some ⟨result⟩
  | some _ => none

private theorem detect_complete (check : Query)
    (before : NativeJudgement true s a) (missing : pending check before) :
    (detect check before).isSome = true := by
  unfold detect
  split
  · rfl
  · rename_i answer found
    have impossible := missing.symm.trans found
    cases impossible

/-- Each genuine root can either be replaced by the answer actually
    selected at that node or account for an unresolved local test. -/
private theorem root_covered (check : Query) {before after : NativeJudgement true s a}
    (step : searchRoots.moves before after) :
    ∃ candidate, CompatibleStep ((available check).union (markedRoots (pending check))) before candidate := by
  cases found : check before with
  | none => exact ⟨before, .root (.inr ⟨found, rfl⟩)⟩
  | some result =>
    cases result with
    | found candidate => exact ⟨candidate.val, .root (.inl (.inr ⟨candidate.property, found⟩))⟩
    | absent impossible => exact (impossible after step).elim

theorem terminal_of_exhausted (check : Query) (proof : NativeCutProof s)
    (noAvailable : ∀ next, ¬ CompatibleStep (available check) proof.proof next)
    (noMissing : locateMarked (detect check) proof.proof = none) :
    ∀ next, ¬ Full proof next := by
  intro next edge
  obtain ⟨candidate, allowed⟩ := full_progress edge
  cases exact_iff_compatible.mp allowed with
  | atProof native =>
    obtain ⟨target, present⟩ := redirect_compatible (root_covered check) native
    rcases present.splitUnion with available | missing
    · exact noAvailable target available
    · have located := locateMarked_complete (detect check) (detect_complete check) missing
      rw [noMissing] at located
      exact Bool.noConfusion located

inductive Stop (check : Query) (proof : NativeCutProof s) where
  | terminal (certified : ∀ next, ¬ Full proof next)
  | pending (occurrence : Located (pending check) proof.proof)

structure Run (check : Query) (source : NativeCutProof s) where
  last : NativeCutProof s
  trace : ReductionPath Exact source last
  stop : Stop check last
  exhausted : ∀ next, ¬ CompatibleStep (available check) last.proof next
  reads : last.inferredMember = source.inferredMember

/-- Search all available typed steps before returning a missing test.
    Missing tests are reported with their premise and rebuilding frame. -/
def run (check : Query) (source : NativeCutProof s) : Run check source :=
  exact_stronglyNormalizing.fix (C := Run check) (fun before recurse =>
    match inspect (availableQuery check) before.proof with
    | .found ⟨next, edge⟩ =>
      let candidate := pack next
      have accepted : Exact before candidate := by
        apply exact_iff_compatible.mpr
        cases before
        exact .atProof (edge.weakenRoots (available_includes check))
      let result := recurse candidate accepted
      ⟨result.last, .more accepted result.trace, result.stop, result.exhausted, result.reads.trans (exact_reads accepted).symm⟩
    | .absent denied =>
      match missing : locateMarked (detect check) before.proof with
      | some occurrence => ⟨before, .refl _, .pending occurrence, denied, rfl⟩
      | none => ⟨before, .refl _, .terminal (terminal_of_exhausted check before denied missing), denied, rfl⟩) source

/-- Even a pending result is cut-free. The search spends every available
    structural cut before reporting absence of a semantic answer. -/
theorem Run.readback {check : Query} {source : NativeCutProof s} (result : Run check source) :
    ∃ reading : SurfaceReading s, ofReading reading = result.last ∧ reading.inferredMember = source.inferredMember := by
  have cutFree : ∀ next, ¬ NativeJudgement.InnermostCut result.last.proof next := by
    intro next edge
    exact result.exhausted next (edge.toCompatible.weakenRoots (nextRules := available check) Or.inl)
  have same : ofReading result.last.normalReading = result.last := by
    rw [ofReading_normalReading]
    exact congrArg (NativeCutProof.mk result.last.type result.last.member)
      (NativeJudgement.InnermostCut.eq_normal_of_terminal result.last.proof cutFree).symm
  exact ⟨result.last.normalReading, same, (ofReading_inferred_exact _).symm.trans
    ((congrArg NativeCutProof.inferredMember same).trans result.reads)⟩

def Run.prepend {check : Query} {first next : NativeCutProof s} (trace : ReductionPath Exact first next)
    (rest : Run check next) : Run check first :=
  ⟨rest.last, trace.trans rest.trace, rest.stop, rest.exhausted, rest.reads.trans (trace_reads trace).symm⟩

/-- Updated evidence is run at the existing residual, with the complete
    prefix from the original written input retained. -/
def Run.resume {check : Query} {first : NativeCutProof s} (earlier : Run check first) (laterCheck : Query) :
    Run laterCheck first :=
  (run laterCheck earlier.last).prepend earlier.trace

theorem Run.reply_step {check : Query} {first : NativeCutProof s} (earlier : Run check first)
    (location : Located (pending check) earlier.last.proof) {after : NativeJudgement true location.scope location.member}
    (checked : searchRoots.moves location.proof after) : Exact earlier.last (pack (location.frame.rebuild after)) := by
  apply exact_iff_compatible.mpr
  exact .atProof (location.applyRoot checked)

/-- A typed answer at the reported occurrence can be applied by itself.
    The same local checker then continues from that genuine contextual step. -/
def Run.reply {check : Query} {first : NativeCutProof s} (earlier : Run check first)
    (location : Located (pending check) earlier.last.proof) {after : NativeJudgement true location.scope location.member}
    (checked : searchRoots.moves location.proof after) : Run check first :=
  (run check (pack (location.frame.rebuild after))).prepend
    (earlier.trace.trans (.single (earlier.reply_step location checked)))

theorem Run.full_of_complete {check : Query} {source : NativeCutProof s} (result : Run check source)
    (complete : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
      (proof : NativeJudgement true s a), (check proof).isSome = true) : ∀ next, ¬ Full result.last next := by
  cases result.stop with
  | terminal certified => exact certified
  | pending location =>
    have present := complete location.proof
    have missing : check location.proof = none := location.marked
    rw [missing] at present
    cases present

private theorem endpoint_pulled (fork : DeclaredEndpointFork s) (fromBeta : Bool) :
    (fork.branch fromBeta).proof.formation.rootIsPull = true := by
  cases fromBeta
  · change (fork.boundary fork.side).allowCuts.formation.rootIsPull = true
    rw [allowCuts_formation, fork.exactEndpoint]
    rfl
  · change (fork.body.eliminateAlong s (DependentPaths.endpointSite c fork.side)).allowCuts.formation.rootIsPull = true
    rw [allowCuts_formation, NativeJudgement.eliminateAlong_formation]
    rfl

private theorem boundary_pulled {first next : NativeCutProof s}
    (edge : (PrincipalSpecializationReplay boundaryPrincipalPackedRoots first next ∨ EndpointTreeReplay first next) ∨
      (EndpointConversionReplay first next ∨ EndpointSkeletonReplay first next)) :
    first.proof.formation.rootIsPull = true := by
  rcases edge with (specialize | tree) | (conversion | skeleton)
  · cases specialize with
    | @afterCut old oldCount source change outer before after principle =>
      exact congrArg (fun read : InferredMember c => read.formation.rootIsPull)
        (structuralSpecialization_inferred before s change)
  · cases tree with
    | witnessed fork direction smaller => exact endpoint_pulled fork direction
  · cases conversion with
    | witnessed fork direction equal smaller => exact endpoint_pulled fork direction
  · cases skeleton with
    | witnessed fork direction equal smaller => exact endpoint_pulled fork direction

def boundaryHead (proof : NativeJudgement true s a) : Bool := proof.formation.rootIsPull

theorem boundaryHead_required {before after : NativeJudgement true s a} (edge : boundaryRepairs.moves before after) :
    boundaryHead before = true :=
  boundary_pulled (first := pack before) (next := pack after) edge

def mixedKanHead (proof : NativeJudgement true s a) : Bool :=
  match proof.tree with
  | .node .kan _ => true
  | _ => false

open RecursiveSystemTerms.DependentNat.Unified.MixedKanFull in
private theorem mixedKanHead_packed {first next : NativeCutProof s} (edge : Root first next) :
    mixedKanHead first.proof = true := by
  cases edge with
  | compiled => rfl
  | pushed =>
    unfold mixedKanHead pushedCut
    rw [structuralSpecialization_tree]
    rfl

theorem mixedKanHead_required {before after : NativeJudgement true s a} (edge : mixedKanRoots.moves before after) :
    mixedKanHead before = true := by
  rcases edge with single | nested
  · exact mixedKanHead_packed (first := pack before) (next := pack after) single
  · obtain ⟨premises, shape⟩ := RecursiveSystemTerms.DependentNat.Unified.NestedKanFull.Root.kan_tree nested
    rw [mixedKanHead, shape]

def movedNatHead (proof : NativeJudgement true s a) : Bool :=
  RecursiveSystemTerms.DependentNat.Unified.NatCutHeads.mixedNatHead (pack proof)

theorem movedNatHead_required {before after : NativeJudgement true s a} (edge : movedNatRoots.moves before after) :
    movedNatHead before = true :=
  RecursiveSystemTerms.DependentNat.Unified.NatCutHeads.Root.mixedNatHead edge

def mixedPathHead (proof : NativeJudgement true s a) : Bool :=
  RecursiveSystemTerms.DependentNat.Unified.MixedPathEndpoint.mixedPathHead (pack proof)

theorem mixedPathHead_required {before after : NativeJudgement true s a} (edge : mixedPathRoots.moves before after) :
    mixedPathHead before = true :=
  RecursiveSystemTerms.DependentNat.Unified.MixedPathEndpoint.Root.mixedPathHead edge

def mixedGlueHead (proof : NativeJudgement true s a) : Bool :=
  RecursiveSystemTerms.DependentNat.Unified.MixedGlueBeta.mixedGlueHead (pack proof)

theorem mixedGlueHead_required {before after : NativeJudgement true s a} (edge : mixedGlueRoots.moves before after) :
    mixedGlueHead before = true :=
  RecursiveSystemTerms.DependentNat.Unified.MixedGlueBeta.Root.mixedGlueHead edge

theorem rebuiltPathHead_required {before after : NativeJudgement true s a} (edge : rebuiltPathRoots.moves before after) :
    mixedPathHead before = true :=
  RecursiveSystemTerms.DependentNat.Unified.RebuiltPathEndpoint.Root.mixedPathHead edge

theorem quotedPathHead_required {before after : NativeJudgement true s a} (edge : quotedPathRoots.moves before after) :
    mixedPathHead before = true :=
  RecursiveSystemTerms.DependentNat.Unified.QuotedPathEndpoint.Root.mixedPathHead edge

theorem rebuiltGlueHead_required {before after : NativeJudgement true s a} (edge : rebuiltGlueRoots.moves before after) :
    mixedGlueHead before = true :=
  RecursiveSystemTerms.DependentNat.Unified.RebuiltGlueBeta.Root.mixedGlueHead edge

def rebuiltSigmaHead (proof : NativeJudgement true s a) : Bool :=
  RecursiveSystemTerms.DependentNat.Unified.RebuiltSigmaProjection.projectionHead (pack proof)

theorem rebuiltSigmaHead_required {before after : NativeJudgement true s a} (edge : rebuiltSigmaRoots.moves before after) :
    rebuiltSigmaHead before = true :=
  RecursiveSystemTerms.DependentNat.Unified.RebuiltSigmaProjection.Root.projectionHead edge

def rebuiltPiHead (proof : NativeJudgement true s a) : Bool :=
  RecursiveSystemTerms.DependentNat.Unified.RebuiltPiApplication.applicationHead (pack proof)

theorem rebuiltPiHead_required {before after : NativeJudgement true s a} (edge : rebuiltPiRoots.moves before after) :
    rebuiltPiHead before = true :=
  RecursiveSystemTerms.DependentNat.Unified.RebuiltPiApplication.Root.applicationHead edge

abbrev CheckAt (roots : NativeJudgement.RootRelation)
    (candidate : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A},
      NativeJudgement true s a → Bool) :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    (proof : NativeJudgement true s a), candidate proof = true → Option (Inspection roots.moves proof)

structure LocalChecks where
  ordinary : PartialPrincipalSearch.Query
  rebuilt : CheckAt Rebuilt.repairRoots Rebuilt.repairHead
  identity : CheckAt identityRoots Rebuilt.identityHead
  boundary : CheckAt boundaryRepairs boundaryHead
  inverse : CheckAt conversions inversePairHead
  mixedKan : CheckAt mixedKanRoots mixedKanHead
  movedNat : CheckAt movedNatRoots movedNatHead
  mixedPath : CheckAt mixedPathRoots mixedPathHead
  mixedGlue : CheckAt mixedGlueRoots mixedGlueHead
  rebuiltPath : CheckAt rebuiltPathRoots mixedPathHead
  quotedPath : CheckAt quotedPathRoots mixedPathHead
  rebuiltGlue : CheckAt rebuiltGlueRoots mixedGlueHead
  rebuiltSigma : CheckAt rebuiltSigmaRoots rebuiltSigmaHead
  rebuiltPi : CheckAt rebuiltPiRoots rebuiltPiHead

/-- Local syntactic negatives are certified independently of whether a
    semantic checker is available at the remaining eligible premises. -/
def LocalChecks.query (checks : LocalChecks) : Query :=
  OptionalQuery.union
    (OptionalQuery.union (OptionalQuery.complete cutQuery)
      (OptionalQuery.union
        (OptionalQuery.union (OptionalQuery.gate principalHead principalHead_required checks.ordinary)
          (OptionalQuery.gate Rebuilt.repairHead Rebuilt.repairHead_required checks.rebuilt))
        (OptionalQuery.gate Rebuilt.identityHead Rebuilt.identityHead_required checks.identity)))
    (OptionalQuery.union (OptionalQuery.gate boundaryHead boundaryHead_required checks.boundary)
      (OptionalQuery.union (OptionalQuery.gate inversePairHead inversePairHead_required checks.inverse)
        (OptionalQuery.union
          (OptionalQuery.union (OptionalQuery.gate mixedKanHead mixedKanHead_required checks.mixedKan)
            (OptionalQuery.union (OptionalQuery.gate movedNatHead movedNatHead_required checks.movedNat)
              (OptionalQuery.gate mixedPathHead mixedPathHead_required checks.mixedPath)))
          (OptionalQuery.union (OptionalQuery.gate mixedGlueHead mixedGlueHead_required checks.mixedGlue)
            (OptionalQuery.union
              (OptionalQuery.union (OptionalQuery.gate mixedPathHead rebuiltPathHead_required checks.rebuiltPath)
                (OptionalQuery.gate mixedPathHead quotedPathHead_required checks.quotedPath))
              (OptionalQuery.union (OptionalQuery.gate mixedGlueHead rebuiltGlueHead_required checks.rebuiltGlue)
                (OptionalQuery.union (OptionalQuery.gate rebuiltSigmaHead rebuiltSigmaHead_required checks.rebuiltSigma)
                  (OptionalQuery.gate rebuiltPiHead rebuiltPiHead_required checks.rebuiltPi))))))))

/-- Generated formations can use named conversion maps or a supplied
    finite exact test on the actual total carrier. -/
def LocalChecks.generatedWithProbes {names : GeneratedFormation.Names} (resolve : GeneratedFormation.Resolver names)
    (lookup : ConversionDecision.ProbeLookup) : LocalChecks where
  ordinary := DefinitiveOrdinaryHeads.query resolve
  rebuilt := fun _ _ => none
  identity := fun proof _ => ConversionDecision.identity resolve lookup proof
  boundary := fun _ _ => none
  inverse := fun proof _ => ConversionDecision.inversePair resolve lookup proof
  mixedKan := fun _ _ => none
  movedNat := fun _ _ => none
  mixedPath := fun _ _ => none
  mixedGlue := fun _ _ => none
  rebuiltPath := fun _ _ => none
  quotedPath := fun _ _ => none
  rebuiltGlue := fun _ _ => none
  rebuiltSigma := fun _ _ => none
  rebuiltPi := fun _ _ => none

def LocalChecks.generated {names : GeneratedFormation.Names} (resolve : GeneratedFormation.Resolver names) : LocalChecks :=
  generatedWithProbes resolve (fun _ _ => none)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.Integrated.Partial

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeTerms

open NativeCutProof.NatNormalization
open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}

/-- Continue from a source-directed prefix if one is available, or
    start at the proof emitted by the original compiler. -/
noncomputable def normalizePartialWith (host : Host) (recognizer : Recognizer)
    {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal)
    (checks : Integrated.Partial.LocalChecks) (start : Option (CompiledPrefix host recognizer written)) :
    Option ((proof : NativeCutProof scope) × Integrated.Partial.Run checks.query proof) :=
  match start with
  | some start => some ⟨start.source, (Integrated.Partial.run checks.query start.reduct).prepend start.trace⟩
  | none => (compile host recognizer written).map fun proof => ⟨proof, Integrated.Partial.run checks.query proof⟩

theorem normalizePartialWith_reads (host : Host) (recognizer : Recognizer)
    (checks : Integrated.Partial.LocalChecks) {mode : Judgement} {goal : Goal c mode}
    {written : Written scope decls goal} {output : Output scope goal} {term : SurfaceReading scope}
    (checked : Written.Checks host recognizer written output) (selects : termReading goal output = some term)
    (chosen : Option (CompiledPrefix host recognizer written)) :
    ∃ answer, normalizePartialWith host recognizer written checks chosen = some answer ∧
      answer.2.last.inferredMember = term.inferredMember := by
  obtain ⟨compiled, actual, same⟩ := compile_checked host recognizer checked selects
  cases chosen with
  | none =>
    let result := Integrated.Partial.run checks.query compiled
    refine ⟨⟨compiled, result⟩, ?_, result.reads.trans same⟩
    simp only [normalizePartialWith, actual, Option.map_some, result]
  | some start =>
    let result := (Integrated.Partial.run checks.query start.reduct).prepend start.trace
    have exactSource := Option.some.inj (start.compiles.symm.trans actual)
    exact ⟨⟨start.source, result⟩, rfl, result.reads.trans ((congrArg NativeCutProof.inferredMember exactSource).trans same)⟩

/-- Read a positive source-directed prefix and continue by locating
    exactly the first unresolved native premise after the available steps. -/
noncomputable def normalizePartial (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) {mode : Judgement} {goal : Goal c mode} (written : Written scope decls goal)
    (checks : Integrated.Partial.LocalChecks := .generated resolve) :
    Option ((proof : NativeCutProof scope) × Integrated.Partial.Run checks.query proof) :=
  normalizePartialWith host recognizer written checks (readGenerated host recognizer resolve bases written)

theorem normalizePartial_reads (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
    (bases : GuardBases) (checks : Integrated.Partial.LocalChecks) {mode : Judgement} {goal : Goal c mode}
    {written : Written scope decls goal} {output : Output scope goal} {term : SurfaceReading scope}
    (checked : Written.Checks host recognizer written output) (selects : termReading goal output = some term) :
    ∃ answer, normalizePartial host recognizer resolve bases written checks = some answer ∧
      answer.2.last.inferredMember = term.inferredMember :=
  normalizePartialWith_reads host recognizer checks checked selects _

/-- A checked open Nat program can contribute the certified prefix
    selected from its actual written replacement before any cut is spent. -/
noncomputable def normalizeMovedNat (host : Host) (recognizer : Recognizer)
    {c' : Presheaf.{0}} {k : Nat} {target : Telescope c' k} {targetDecls : VariableDeclarations target}
    (program : NatCutHeads.Program host recognizer decls target targetDecls)
    (checks : Integrated.Partial.LocalChecks) :
    Option ((proof : NativeCutProof target) × Integrated.Partial.Run checks.query proof) :=
  normalizePartialWith host recognizer program.written checks (readMovedNat program)

theorem normalizeMovedNat_reads (host : Host) (recognizer : Recognizer)
    {c' : Presheaf.{0}} {k : Nat} {target : Telescope c' k} {targetDecls : VariableDeclarations target}
    (program : NatCutHeads.Program host recognizer decls target targetDecls) (checks : Integrated.Partial.LocalChecks) :
    ∃ result, normalizeMovedNat host recognizer program checks = some result ∧
      result.2.last.inferredMember = program.compiled.inferredMember := by
  cases chosen : readMovedNat program with
  | none =>
    let result := Integrated.Partial.run checks.query program.compiled
    refine ⟨⟨program.compiled, result⟩, ?_, result.reads⟩
    simp only [normalizeMovedNat, normalizePartialWith, chosen, program.compiles, result, Option.map_some]
  | some start =>
    let result := (Integrated.Partial.run checks.query start.reduct).prepend start.trace
    have exactSource := Option.some.inj (start.compiles.symm.trans program.compiles)
    refine ⟨⟨start.source, result⟩, ?_, result.reads.trans (congrArg NativeCutProof.inferredMember exactSource)⟩
    simp only [normalizeMovedNat, normalizePartialWith, chosen, result]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.NativeTerms
