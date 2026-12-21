import CubicalNativeUnifiedCoveringKan
import CubicalNativeIntegratedPartialNormalization
import CubicalNativeOrdinaryProjectionContexts

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualCoveringKan

open NativeCutProof (Compatible)
open NativeJudgement (CompatibleStep)
open NativeJudgement.StepSearch (Inspection OptionalQuery chosenRoots chosen_includes chosenQuery)
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Frame)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)

set_option maxHeartbeats 650000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {first next : NativeCutProof scope}

abbrev Step (first next : NativeCutProof scope) := Compatible CoveringKan.roots.align first next

theorem reads (move : Step first next) : first.inferredMember = next.inferredMember :=
  move.preserves_inferredMember (CoveringKan.roots.align_preservesFormation CoveringKan.Root.reads)

theorem decreases (move : Step first next) : sizeOf next.proof.tree < sizeOf first.proof.tree :=
  move.decreases_tree CoveringKan.decreasesTree

/-- Exact formation and member preservation also give the original
symmetric native conversion at every compatible occurrence. -/
theorem replays (move : Step first next) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization first next :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital (reads move))

theorem stronglyNormalizing : WellFounded (fun next first : NativeCutProof scope => Step first next) :=
  Subrelation.wf (fun move => decreases move) (measure fun proof : NativeCutProof scope => sizeOf proof.proof.tree).wf

section Location

variable {A : Small c} {value : Section A} {before : NativeJudgement true scope value}

abbrev Receipt (before : NativeJudgement true scope value) :=
  {after // CoveringKan.roots.align.moves before after}

/-- Align the checked packed root to the literal typed premise. The
result retains the exact packed reduct, not a replacement proof with
the same reading. -/
def Receipt.ofRoot (target : NativeCutProof scope) (move : CoveringKan.Root (pack before) target) :
    {receipt : Receipt before // pack receipt.val = target} := by
  cases target with
  | mk targetType targetMember targetProof =>
    obtain ⟨typeEq, memberEq, _⟩ := InferredMember.mk.inj move.reads
    change A = targetType at typeEq
    subst targetType
    have memberEq : value = targetMember := eq_of_heq memberEq
    subst targetMember
    exact ⟨⟨targetProof, move⟩, rfl⟩

def Receipt.ofCandidate {host : Host} {recognizer : WrittenNat.Recognizer}
    {decls : VariableDeclarations scope} {mode : Judgement} {goal : Goal c mode} {source : Written scope decls goal}
    (candidate : CoveringKan.Candidate host recognizer source) (atLocation : pack before = candidate.initial) :
    {receipt : Receipt before // pack receipt.val = candidate.target} :=
  Receipt.ofRoot candidate.target (atLocation.symm ▸ candidate.reduction)

abbrev Reader := OptionalQuery CoveringKan.roots.align

abbrev Selected (reader : Reader) (first next : NativeCutProof scope) := Compatible (chosenRoots reader) first next

theorem Selected.toStep {reader : Reader} (move : Selected reader first next) : Step first next :=
  move.weakenRoots (chosen_includes reader)

/-- Visit the actual native proof tree using the chosen root reader.
All rebuilding is the checked compatible rebuilding of the original
outer derivation. An unavailable query remains outside this search. -/
def select (reader : Reader) (proof : NativeCutProof scope) : Option {next // Selected reader proof next} :=
  (NativeJudgement.StepSearch.scan (chosenQuery reader) proof.proof).map fun hit => ⟨pack hit.val, .atProof hit.property⟩

theorem select_iff (reader : Reader) (proof : NativeCutProof scope) :
    (select reader proof).isSome = true ↔ ∃ next, Selected reader proof next := by
  constructor
  · intro seen
    obtain ⟨hit, _⟩ := Option.isSome_iff_exists.mp seen
    exact ⟨hit.val, hit.property⟩
  · rintro ⟨next, move⟩
    cases move with
    | atProof edge => simpa only [select, Option.isSome_map] using NativeJudgement.StepSearch.scan_complete (chosenQuery reader) edge

structure Run (reader : Reader) (source : NativeCutProof scope) where
  last : NativeCutProof scope
  trace : ReductionPath (Selected reader) source last
  exhausted : ∀ next, ¬ Selected reader last next

private theorem selectedWellFounded (reader : Reader) : WellFounded (fun next first : NativeCutProof scope => Selected reader first next) :=
  Subrelation.wf (fun move => move.toStep) stronglyNormalizing

/-- Terminate the finite contextual strategy exposed by this reader.
The certificate concerns its checked covering Kan steps. -/
def run (reader : Reader) (source : NativeCutProof scope) : Run reader source :=
  (selectedWellFounded reader).fix (C := Run reader) (fun before recurse =>
    match found : select reader before with
    | none =>
      ⟨before, .refl _, fun next step => by
        have available := (select_iff reader before).mpr ⟨next, step⟩
        rw [found] at available
        contradiction⟩
    | some hit =>
      let tail := recurse hit.val hit.property
      ⟨tail.last, .more hit.property tail.trace, tail.exhausted⟩) source

theorem Run.reads {reader : Reader} {source : NativeCutProof scope} (result : Run reader source) :
    source.inferredMember = result.last.inferredMember := by
  have preserve {before after : NativeCutProof scope} (trace : ReductionPath (Selected reader) before after) :
      before.inferredMember = after.inferredMember := by
    induction trace with
    | refl => rfl
    | more edge tail ih => exact (ContextualCoveringKan.reads edge.toStep).trans ih
  exact preserve result.trace

theorem Run.originalConversion {reader : Reader} {source : NativeCutProof scope} (result : Run reader source) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization source result.last :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital result.reads)

end Location

section Source

open FormationCompiler (Derivation)
open ExtendedHeadDecision (KanHead)
open Lexical (SubstitutionContext)
open NativeCutProof (ofReading)
open OrdinaryRightFibreReplay.NativeFrame (through specializeConvert)
open OrdinaryRightFibreSpines (specialize)
open WrittenNat (Recognizer)

variable {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}

private theorem specializedProof (ctx : SubstitutionContext) (reading : SurfaceReading ctx.source) :
    (specialize ctx reading).proof = (reading.term.read.eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  change (reading.term.read.allowCuts.normalizeCuts.eliminateAlong ctx.target ctx.geometry.map).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]

private theorem pushedProof {width : Nat}
    {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → BoundSides.Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) :
    (NestedKanFull.pushed (.single ctx) head).proof = (head.reading.term.read.eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  have ready : NestedKanFull.pushed (.single ctx) head = specialize ctx head.reading :=
    NativeCutProof.ofReading_normalReading (NestedKanFull.compiled (.single ctx) head)
  exact (eq_of_heq (NativeCutProof.mk.inj ready).2.2).trans (specializedProof ctx head.reading)

/-- A checked whole output after the literal outer cut has been
structurally pushed to the actual native frame. -/
structure Prepared (ctx : SubstitutionContext) (reading : SurfaceReading ctx.source) where
  target : NativeCutProof ctx.target
  contraction : Step (specialize ctx reading) target

private def prepareFrame {width : Nat}
    {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → BoundSides.Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)} {reading : SurfaceReading ctx.source}
    (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (cover : CoveringKan.JointCover ctx guards)
    (frame : Frame (NestedKanFull.pushed (.single ctx) head).proof (specialize ctx reading).proof) : Prepared ctx reading := by
  let target := CoveringKan.assembled (.single ctx) head cover.covers
  let chosen := Receipt.ofRoot (before := (NestedKanFull.pushed (.single ctx) head).proof) target (.pushed (.single ctx) head cover.covers)
  have edge := frame.carry (CompatibleStep.root chosen.val.property)
  have inFrame : CompatibleStep CoveringKan.roots.align (specialize ctx reading).proof (frame.rebuild chosen.val.val) :=
    Eq.mp (congrArg (fun before => CompatibleStep CoveringKan.roots.align before (frame.rebuild chosen.val.val)) frame.original) edge
  exact ⟨pack (frame.rebuild chosen.val.val), .atProof inFrame⟩

structure SourceStep (host : Host) (recognizer : Recognizer) (source : Written scope decls .synth) where
  initial : NativeCutProof scope
  ready : NativeCutProof scope
  target : NativeCutProof scope
  compiles : NativeTerms.compile host recognizer source = some initial
  preparation : ReductionPath NativeCutProof.Step initial ready
  contraction : Step ready target

private def fromPrepared {term : Source .synth ctx.n ctx.source.dimensionCount} {reading : SurfaceReading ctx.source}
    (accepted : Derives host recognizer (_decls := ctx.sourceDecls) term .synth reading) (prepared : Prepared ctx reading) :
    SourceStep host recognizer (.cut (goal := .synth) ctx (.raw term)) := by
  have rawCompiles : NativeTerms.compile host recognizer (.raw term : Written ctx.source ctx.sourceDecls .synth) = some (ofReading reading) := by
    rw [NativeTerms.compile, (run_iff _ _ _ _ _).mpr accepted]
    rfl
  have moved := congrArg (Option.map fun (proof : NativeCutProof ctx.source) => proof.underSubstitution ctx.target ctx.geometry.code) rawCompiles
  exact ⟨(ofReading reading).underSubstitution ctx.target ctx.geometry.code, specialize ctx reading, prepared.target,
    moved,
    (ofReading reading).structuralSpecialization_reaches ctx.target ctx.geometry.code, prepared.contraction⟩

theorem SourceStep.reads {source : Written scope decls .synth} (prepared : SourceStep host recognizer source) :
    prepared.initial.inferredMember = prepared.target.inferredMember := by
  have same {first next : NativeCutProof scope} (path : ReductionPath NativeCutProof.Step first next) :
      first.inferredMember = next.inferredMember := by
    induction path with
    | refl => rfl
    | more step tail ih => exact (NativeCutProof.PathComputation.preserves_inferredMember (.inl step)).trans ih
  exact (same prepared.preparation).trans (ContextualCoveringKan.reads prepared.contraction)

theorem SourceStep.originalConversion {source : Written scope decls .synth} (prepared : SourceStep host recognizer source) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization prepared.initial prepared.target :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital prepared.reads)

theorem SourceStep.decreases {source : Written scope decls .synth} (prepared : SourceStep host recognizer source) :
    sizeOf prepared.target.proof.tree < sizeOf prepared.initial.proof.tree := by
  have unchanged {first next : NativeCutProof scope} (path : ReductionPath NativeCutProof.Step first next) :
      first.proof.tree = next.proof.tree := by
    induction path with
    | refl => rfl
    | more step tail ih =>
      cases step with
      | atProof raw => exact raw.tree_eq.trans ih
  rw [unchanged prepared.preparation]
  exact ContextualCoveringKan.decreases prepared.contraction

section Wrappers

variable {width : Nat} {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
  {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → BoundSides.Dimension ctx.source.dimensionCount}
  {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
  (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (cover : CoveringKan.JointCover ctx guards)
  {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}

private abbrev typedCompose := Source.compose family cap guards walls
private abbrev ascribed := Source.ascribe type (.convert (typedCompose (family := family) (cap := cap) (guards := guards) (walls := walls)))

private def convertedReading (wanted : Lexical.TypeReading ctx.old) (iso : FibrantIso head.reading.type wanted.expected.type) : SurfaceReading ctx.source :=
  .ofDecorated (.convert wanted.expected.form iso head.reading.term)

theorem checkedAscription {wanted : Lexical.TypeReading ctx.old} (iso : FibrantIso head.reading.type wanted.expected.type)
    (wantedAt : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) wanted)
    (offered : host.lexical.conversions.query head.reading.formation wanted.expected.form = some iso) :
    Derives host recognizer (_decls := ctx.sourceDecls) (ascribed (family := family) (cap := cap) (guards := guards) (walls := walls) (type := type))
      .synth (convertedReading head wanted iso) :=
  .ascribe wantedAt (.convert head.accepts ((head.reading.coerce_exact host.lexical.conversions wanted.expected.form _).mpr
    ⟨iso, offered, rfl⟩))

/-- Compile the genuine enclosing ascription and carry the checked
covering move below the actual reindexed conversion. -/
noncomputable def underAscription {wanted : Lexical.TypeReading ctx.old} (iso : FibrantIso head.reading.type wanted.expected.type)
    (wantedAt : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) wanted)
    (offered : host.lexical.conversions.query head.reading.formation wanted.expected.form = some iso) :
    SourceStep host recognizer (.cut (goal := .synth) ctx (.raw (ascribed (family := family) (cap := cap) (guards := guards) (walls := walls) (type := type)))) := by
  apply fromPrepared (checkedAscription head iso wantedAt offered)
  apply prepareFrame head cover
  rw [pushedProof, specializedProof]
  exact specializeConvert ctx.target ctx.geometry.map wanted.expected.form iso head.reading.term.read

open OrdinaryProjectionContexts (Projection firstFrame secondFrame)

/-- Check an actual first or second projection of a converted Σ
ascription. The structural cut builds the corresponding native
projection frame before the covering contraction takes place. -/
noncomputable def underProjection (projection : Projection) {domain : Small ctx.old} {codomain : Small domain.family.total}
    (domainForm : Derivation ctx.old domain) (tail : Derivation _ codomain)
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain.sigma codomain, .sigma domainForm tail⟩)}
    (iso : FibrantIso head.reading.type (domain.sigma codomain))
    (wantedAt : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.sigma codomain, .sigma domainForm tail⟩, metadata⟩)
    (offered : host.lexical.conversions.query head.reading.formation (.sigma domainForm tail) = some iso) :
    SourceStep host recognizer (.cut (goal := .synth) ctx (.raw (projection.source
      (ascribed (family := family) (cap := cap) (guards := guards) (walls := walls) (type := type))))) := by
  let core := NativeJudgement.convert (.sigma domainForm tail) iso head.reading.term.read
  let liftCast := specializeConvert ctx.target ctx.geometry.map (.sigma domainForm tail) iso head.reading.term.read
  have checked := checkedAscription head iso wantedAt offered
  cases projection with
  | first =>
    have accepted := Derives.first checked rfl
    apply fromPrepared accepted
    apply prepareFrame head cover
    rw [pushedProof, specializedProof]
    exact through liftCast (firstFrame ctx core domainForm)
  | second =>
    have accepted := Derives.second checked rfl
    apply fromPrepared accepted
    apply prepareFrame head cover
    rw [pushedProof, specializedProof]
    exact through liftCast (secondFrame ctx core tail)

end Wrappers
end Source

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualCoveringKan
