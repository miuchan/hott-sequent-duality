import CubicalNativeContextualCoveringKanLiteralChains
import CubicalNativeKanGuardStage

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualCoveringKan.GuardSpines

open ExtendedHeadDecision (KanHead)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open NativeCutProof (Compatible PackedRoots ofReading)
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Frame)
open NativeJudgement (CompatibleStep)
open NestedKanFull (Chain)
open OrdinaryLambdaBodyReplay (binder)
open OrdinaryProjectionContexts (Projection)
open OrdinaryRightFibreSpines (specialize)
open ScheduledRussellProducts (Small)
open Spines (Checked)
open WrittenNat (Recognizer)

set_option maxHeartbeats 1200000

def roots : PackedRoots := ⟨fun first next => NestedKanFull.Root first next ∨ CoveringKan.Root first next⟩

theorem roots_reads {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {first next : NativeCutProof scope}
    (step : roots.moves first next) : first.inferredMember = next.inferredMember :=
  step.elim NestedKanFull.Root.reads CoveringKan.Root.reads

theorem roots_decreases : roots.align.DecreasesTree :=
  fun step => step.elim (fun full => NestedKanFull.decreasesTree full) (fun cover => CoveringKan.decreasesTree cover)

section Location

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
  {A : Small c} {value : Section A} {premise : NativeJudgement true scope value}

/-- Retain the actual correct local proof, with its original choice of
full-wall contraction or proper joint assembly. -/
inductive Chosen (premise : NativeJudgement true scope value) where
  | full (next : NativeJudgement true scope value) (move : NestedKanFull.roots.align.moves premise next)
  | cover (next : NativeJudgement true scope value) (move : CoveringKan.roots.align.moves premise next)

def Chosen.reduct : Chosen premise → NativeJudgement true scope value
  | .full next _ | .cover next _ => next

theorem Chosen.step (choice : Chosen premise) : CompatibleStep roots.align premise choice.reduct := by
  cases choice with
  | full _ move => exact .root (.inl move)
  | cover _ move => exact .root (.inr move)

private def alignFull (target : NativeCutProof scope) (move : NestedKanFull.Root (pack premise) target) :
    {choice : Chosen premise // pack choice.reduct = target} := by
  cases target with
  | mk other member proof =>
    obtain ⟨typeEq, valueEq, _⟩ := InferredMember.mk.inj move.reads
    change A = other at typeEq
    subst other
    have same : value = member := eq_of_heq valueEq
    subst member
    exact ⟨.full proof move, rfl⟩

end Location

section Positive

variable {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}
  {body : Source .synth ctx.n ctx.source.dimensionCount}

/-- The checked original source supplies the polymorphic native frames.
The chosen reply can be the exact full-wall proof even when the frame
was obtained from an actual covering certificate. -/
structure Positive (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (body : Source .synth ctx.n ctx.source.dimensionCount) where
  checked : Checked host recognizer ctx body
  chosen : Chosen checked.location.premise

section AtKan

variable {width : Nat} {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
  {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → BoundSides.Dimension ctx.source.dimensionCount}
  {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
  (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)

private abbrev fromFull_checked (index : Fin width) (full : KanGuardStage.Full guards index) :=
  LiteralChains.coveredHead head (fun point => ⟨index, full point⟩)

private def fromFullReply (index : Fin width) (full : KanGuardStage.Full guards index) :
    {choice : Chosen (fromFull_checked head index full).location.premise //
      pack choice.reduct = NestedKanFull.wallReduct (.single ctx) head index full} := by
  apply alignFull
  change NestedKanFull.Root (specialize ctx head.reading) (NestedKanFull.wallReduct (.single ctx) head index full)
  have same : NestedKanFull.pushed (.single ctx) head = specialize ctx head.reading :=
    NativeCutProof.ofReading_normalReading (NestedKanFull.compiled (.single ctx) head)
  exact Eq.mp (congrArg (fun before => NestedKanFull.Root before
    (NestedKanFull.wallReduct (.single ctx) head index full)) same) (.pushed (.single ctx) head index full)

def fromFull (index : Fin width) (full : KanGuardStage.Full guards index) :
    Positive host recognizer ctx (.compose family cap guards walls) :=
  ⟨fromFull_checked head index full, (fromFullReply head index full).val⟩

theorem fromFull_exact (index : Fin width) (full : KanGuardStage.Full guards index) :
    pack (fromFull head index full).chosen.reduct = NestedKanFull.wallReduct (.single ctx) head index full :=
  (fromFullReply head index full).property

def fromCover (cover : CoveringKan.JointCover ctx guards) :
    Positive host recognizer ctx (.compose family cap guards walls) :=
  let checked := Spines.atCompose head cover
  ⟨checked, .cover checked.location.receipt.val checked.location.receipt.property⟩

theorem fromCover_exact (cover : CoveringKan.JointCover ctx guards) :
    pack (fromCover head cover).chosen.reduct = CoveringKan.assembled (.single ctx) head cover.covers := by
  change pack (Spines.atCompose head cover).location.receipt.val = _
  unfold Spines.atCompose
  exact (ContextualCoveringKan.Receipt.ofRoot _ _).property

end AtKan

namespace Positive

variable (packet : Positive host recognizer ctx body)

def movedLocation (chain : Chain ctx) :
    Spines.Location (LiteralChains.ready chain packet.checked).proof :=
  LiteralChains.restoredLocation chain packet.checked

def target (chain : Chain ctx) : NativeCutProof ctx.target :=
  pack ((packet.movedLocation chain).frame.rebuild packet.chosen.reduct)

theorem step (chain : Chain ctx) :
    Compatible roots.align (LiteralChains.ready chain packet.checked) (packet.target chain) := by
  apply NativeCutProof.Compatible.atProof
  have moved := (packet.movedLocation chain).frame.carry packet.chosen.step
  have original : (packet.movedLocation chain).frame.rebuild packet.checked.location.premise =
      (LiteralChains.ready chain packet.checked).proof := (packet.movedLocation chain).frame.original
  exact Eq.mp (congrArg (fun proof => CompatibleStep roots.align proof
    ((packet.movedLocation chain).frame.rebuild packet.chosen.reduct)) original) moved

theorem reads (chain : Chain ctx) :
    (packet.target chain).inferredMember = (LiteralChains.initial chain packet.checked).inferredMember :=
  ((packet.step chain).preserves_inferredMember (roots.align_preservesFormation roots_reads)).symm.trans
    (LiteralChains.ready_reads chain packet.checked)

theorem decreases (chain : Chain ctx) :
    sizeOf (packet.target chain).proof.tree < sizeOf (LiteralChains.initial chain packet.checked).proof.tree := by
  rw [← LiteralChains.ready_tree chain packet.checked]
  exact (packet.step chain).decreases_tree roots_decreases

theorem originalConversion (chain : Chain ctx) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (LiteralChains.initial chain packet.checked) (packet.target chain) :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital (packet.reads chain).symm)

end Positive
end Positive

noncomputable section

section Reader

open DependentSpines (Trail)

private def withRead {A : Type u} {B : Type v} (found : Option A)
    (use : (value : A) → found = some value → Option B) : Option B :=
  match found with
  | none => none
  | some value => use value rfl

private theorem withRead_some {A : Type u} {B : Type v} {found : Option A}
    {use : (value : A) → found = some value → Option B} {value : A} (exactRead : found = some value) :
    withRead found use = use value exactRead := by
  cases exactRead
  rfl

private abbrev recheck (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (term : Source mode ctx.n ctx.source.dimensionCount) (goal : Goal ctx.old mode) :=
  Unified.run host recognizer ctx.source ctx.sourceDecls term goal

/-- Negative evidence retains its independently checked local source
and genuine uncovered generator. The enclosing source is checked separately. -/
structure Hole (host : Host) (recognizer : Recognizer) where
  context : Presheaf.{0}
  count : Nat
  scope : Telescope context count
  decls : VariableDeclarations scope
  source : Written scope decls .synth
  checked : KanGuardStage.Packet host recognizer source
  missing : checked.Missing

structure CheckedWhole (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (body : Source .synth ctx.n ctx.source.dimensionCount) where
  reading : SurfaceReading ctx.source
  derives : Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading

inductive Reply (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    (body : Source .synth ctx.n ctx.source.dimensionCount) where
  | positive (checked : Positive host recognizer ctx body)
  | negative (whole : CheckedWhole host recognizer ctx body) (atHole : Hole host recognizer)

def Reply.whole : Reply host recognizer ctx body → CheckedWhole host recognizer ctx body
  | .positive checked => ⟨checked.checked.reading, checked.checked.derives⟩
  | .negative whole _ => whole

private def underSource (term : Source .synth ctx.n ctx.source.dimensionCount)
    (lower : Reply host recognizer inner body)
    (liftPositive : Positive host recognizer inner body → Option (Positive host recognizer ctx term)) :
    Option (Reply host recognizer ctx term) :=
  match lower with
  | .positive checked => (liftPositive checked).map .positive
  | .negative _ hole =>
    withRead (recheck host recognizer ctx term .synth) fun observed accepted =>
      some (.negative ⟨observed, (run_iff host recognizer term .synth observed).mp accepted⟩ hole)

section Partners

variable (host : Host) (recognizer : Recognizer)
  {ctx : SubstitutionContext} {body fn arg : Source .synth ctx.n ctx.source.dimensionCount}
  {other : Source .check ctx.n ctx.source.dimensionCount}
  {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}

private def readFunction (packet : Positive host recognizer ctx fn) :
    Option (Positive host recognizer ctx (.apply fn other)) :=
  withRead packet.checked.reading.productHead fun product chosen =>
    withRead (recheck host recognizer ctx other (.check ⟨⟨_, product.head⟩, none⟩)) fun output accepted =>
      some ⟨DependentSpines.applyFunction packet.checked chosen ((run_iff host recognizer other _ output).mp accepted),
        packet.chosen⟩

private def readArgument (packet : Positive host recognizer ctx arg) :
    Option (Positive host recognizer ctx (.apply fn (.convert arg))) :=
  withRead (recheck host recognizer ctx fn .synth) fun reading inferred =>
    withRead reading.productHead fun product chosen =>
      withRead (host.lexical.conversions.query packet.checked.reading.formation product.head) fun iso offered =>
        some ⟨DependentSpines.applyArgument packet.checked ((run_iff host recognizer fn .synth reading).mp inferred) chosen iso offered,
          packet.chosen⟩

private def readPairLeft (packet : Positive host recognizer ctx body) :
    Option (Positive host recognizer ctx (.ascribe type (.pair (.convert body) other))) :=
  withRead (recheck host recognizer ctx type (.russell .formation)) fun
  | ⟨⟨_, .sigma head tail⟩, metadata⟩, formed =>
    withRead (host.lexical.conversions.query packet.checked.reading.formation head) fun iso offered =>
      let selected := Derivation.pull tail (DependentPiSigma.convert iso packet.checked.reading.member).member
      withRead (recheck host recognizer ctx other (.check ⟨⟨_, selected⟩, none⟩)) fun rhs checked =>
        let sum : Lexical.TypeReading ctx.old := ⟨⟨_, .sigma head tail⟩, metadata⟩
        some ⟨DependentSpines.pairLeft packet.checked ((run_iff host recognizer type (.russell .formation) sum).mp formed) iso offered
          ((run_iff host recognizer other (.check ⟨⟨_, selected⟩, none⟩) rhs).mp checked), packet.chosen⟩
  | _, _ => none

private def readPairRight (packet : Positive host recognizer ctx body) :
    Option (Positive host recognizer ctx (.ascribe type (.pair other (.convert body)))) :=
  withRead (recheck host recognizer ctx type (.russell .formation)) fun
  | ⟨⟨_, .sigma head tail⟩, metadata⟩, formed =>
    withRead (recheck host recognizer ctx other (.check ⟨⟨_, head⟩, none⟩)) fun lhs checked =>
      let selected := Derivation.pull tail lhs.member.member
      withRead (host.lexical.conversions.query packet.checked.reading.formation selected) fun iso offered =>
        let sum : Lexical.TypeReading ctx.old := ⟨⟨_, .sigma head tail⟩, metadata⟩
        some ⟨DependentSpines.pairRight packet.checked ((run_iff host recognizer type (.russell .formation) sum).mp formed)
          ((run_iff host recognizer other (.check ⟨⟨_, head⟩, none⟩) lhs).mp checked) iso offered, packet.chosen⟩
  | _, _ => none

private def readAscribe (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (packet : Positive host recognizer ctx body) :
    Option (Positive host recognizer ctx (.ascribe type (.convert body))) :=
  withRead (recheck host recognizer ctx type (.russell .formation)) fun wanted formed =>
    withRead (host.lexical.conversions.query packet.checked.reading.formation wanted.expected.form) fun iso offered =>
      some ⟨packet.checked.ascribe ((run_iff host recognizer type (.russell .formation) wanted).mp formed) iso offered,
        packet.chosen⟩

private def readProject (kind : Projection) (packet : Positive host recognizer ctx body) :
    Option (Positive host recognizer ctx (kind.source body)) :=
  withRead packet.checked.reading.sumHead fun _ chosen =>
    some ⟨packet.checked.project kind chosen, packet.chosen⟩

private def readBinder (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    {under : Source .synth (ctx.n + 1) ctx.source.dimensionCount}
    (down : ∀ {domain : Small ctx.old} (head : Derivation ctx.old domain),
      Option (Reply host recognizer (binder ctx head) under)) :
    Option (Reply host recognizer ctx (.ascribe type (.lambda (.convert under)))) :=
  withRead (recheck host recognizer ctx type (.russell .formation)) fun
  | ⟨⟨_, .pi head tail⟩, metadata⟩, formed =>
    (down head).bind fun lower =>
      underSource (.ascribe type (.lambda (.convert under))) lower fun packet =>
        withRead (host.lexical.conversions.query packet.checked.reading.formation tail) fun iso offered =>
          let product : Lexical.TypeReading ctx.old := ⟨⟨_, .pi head tail⟩, metadata⟩
          some ⟨Checked.lambda head tail packet.checked ((run_iff host recognizer type (.russell .formation) product).mp formed) iso offered,
            packet.chosen⟩
  | _, _ => none

end Partners

def readHead {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer} {width : Nat}
    {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → BoundSides.Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (basis : FiniteGenerators ctx.new) :
    Reply host recognizer ctx (.compose family cap guards walls) :=
  match KanGuardStage.decide guards basis with
  | .full index full => .positive (fromFull head index full)
  | .cover cover => .positive (fromCover head cover)
  | .uncovered witness => .negative ⟨head.reading, head.accepts⟩
    ⟨ctx.new, ctx.m, ctx.target, ctx.targetDecls, _, .checked (.single ctx) head basis, witness⟩

/-- Follow one actual written route. A missing guard remains a local
certificate, carried with the independent check of the enclosing source.
Positive routes replay the selected full-wall or proper-cover proof. -/
noncomputable def readTrail (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases) :
    (ctx : SubstitutionContext) → {body : Source .synth ctx.n ctx.source.dimensionCount} →
    Trail body → Option (Reply host recognizer ctx body)
  | ctx, _, .compose family cap guards walls =>
    withRead (bases ctx.target) fun basis _ =>
      (KanHead.check host recognizer ctx.sourceDecls family cap guards walls).map (readHead · basis)
  | ctx, _, .ascribe type lower => (readTrail host recognizer bases ctx lower).bind fun reply =>
    underSource _ reply (readAscribe host recognizer type)
  | ctx, _, .project kind lower => (readTrail host recognizer bases ctx lower).bind fun reply =>
    underSource _ reply (readProject host recognizer kind)
  | ctx, _, .lambda type lower =>
    readBinder host recognizer type (fun head => readTrail host recognizer bases (binder ctx head) lower)
  | ctx, _, .function _ lower => (readTrail host recognizer bases ctx lower).bind fun reply =>
    underSource _ reply (readFunction host recognizer)
  | ctx, _, .argument _ lower => (readTrail host recognizer bases ctx lower).bind fun reply =>
    underSource _ reply (readArgument host recognizer)
  | ctx, _, .pairLeft _ _ lower => (readTrail host recognizer bases ctx lower).bind fun reply =>
    underSource _ reply (readPairLeft host recognizer)
  | ctx, _, .pairRight _ _ lower => (readTrail host recognizer bases ctx lower).bind fun reply =>
    underSource _ reply (readPairRight host recognizer)
termination_by _ _ trail => trail.depth
decreasing_by
  all_goals simp only [Trail.depth]
  all_goals exact Nat.lt_succ_self _

theorem readTrail_compose (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    {ctx : SubstitutionContext} {width : Nat} {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
    {cap : Source .synth ctx.n ctx.source.dimensionCount} {guards : Fin width → BoundSides.Dimension ctx.source.dimensionCount}
    {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
    (head : KanHead host recognizer ctx.sourceDecls family cap guards walls) (basis : FiniteGenerators ctx.new)
    (available : bases ctx.target = some basis) :
    readTrail host recognizer bases ctx (.compose family cap guards walls) = some (readHead head basis) := by
  rw [readTrail, withRead_some available, KanHead.check_complete head]
  rfl

theorem Reply.compiles {host : Host} {recognizer : Recognizer} {ctx : SubstitutionContext}
    {body : Source .synth ctx.n ctx.source.dimensionCount} (reply : Reply host recognizer ctx body)
    (chain : Chain ctx) :
    NativeTerms.compile host recognizer (chain.applyWritten (.raw body)) =
      some (chain.applyNative (ofReading reply.whole.reading)) := by
  rw [chain.compiles]
  simp only [NativeTerms.compile, (run_iff host recognizer body .synth reply.whole.reading).mpr reply.whole.derives,
    Option.bind_some, NativeTerms.termReading, Option.map_some]


end Reader


section Catalogue

open DependentSpines (Trail)

theorem Hole.noContraction (hole : Hole host recognizer) : ∀ target, ¬ hole.checked.Move target :=
  hole.checked.missing_noMove hole.missing

variable (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
  {ctx : SubstitutionContext} {body : Source .synth ctx.n ctx.source.dimensionCount}

/-- A report has an exact syntactic address and the actual successful
reading at that address. Failed rechecks do not constitute a report. -/
structure Entry (body : Source .synth ctx.n ctx.source.dimensionCount) where
  trail : Trail body
  reply : Reply host recognizer ctx body
  returned : readTrail host recognizer bases ctx trail = some reply

noncomputable def catalogue (ctx : SubstitutionContext) (body : Source .synth ctx.n ctx.source.dimensionCount) :
    List (Entry host recognizer bases body) :=
  (Trail.enumerate body).filterMap fun trail =>
    withRead (readTrail host recognizer bases ctx trail) fun reply exactRead =>
      some ⟨trail, reply, exactRead⟩

/-- Every successfully rechecked route is retained, even when another
route in the same source also contracts. -/
theorem catalogue_complete (entry : Entry host recognizer bases body) :
    entry ∈ catalogue host recognizer bases ctx body := by
  apply List.mem_filterMap.mpr
  refine ⟨entry.trail, entry.trail.mem_enumerate, ?_⟩
  rw [withRead_some entry.returned]

private def Entry.positive (entry : Entry host recognizer bases body) :
    Option (Positive host recognizer ctx body) :=
  match entry.reply with
  | .positive selected => some selected
  | .negative _ _ => none

noncomputable def firstPositive (ctx : SubstitutionContext) (body : Source .synth ctx.n ctx.source.dimensionCount) :
    Option (Positive host recognizer ctx body) :=
  (catalogue host recognizer bases ctx body).findSome? (Entry.positive host recognizer bases)

theorem firstPositive_iff :
    (firstPositive host recognizer bases ctx body).isSome = true ↔
      ∃ (trail : Trail body) (selected : Positive host recognizer ctx body),
        readTrail host recognizer bases ctx trail = some (.positive selected) := by
  unfold firstPositive
  rw [List.findSome?_isSome_iff]
  constructor
  · rintro ⟨entry, _, found⟩
    cases reply : entry.reply with
    | positive selected => exact ⟨entry.trail, selected, entry.returned.trans (congrArg some reply)⟩
    | negative _ _ =>
      simp only [Entry.positive, reply, Option.isSome_none, Bool.false_eq_true] at found
  · rintro ⟨trail, chosen, found⟩
    let entry : Entry host recognizer bases body := ⟨trail, .positive chosen, found⟩
    exact ⟨entry, catalogue_complete host recognizer bases entry, rfl⟩

end Catalogue

section Written

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {mode : Judgement} {goal : Goal c mode}

inductive WrittenEntry (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Type 1 where
  | checked {ctx : SubstitutionContext} (chain : Chain ctx)
      {body : Source .synth ctx.n ctx.source.dimensionCount}
      (entry : Entry host recognizer bases (ctx := ctx) body) :
      WrittenEntry host recognizer bases (chain.applyWritten (.raw body))

def WrittenEntry.hole {host : Host} {recognizer : Recognizer} {bases : CoveringKan.Bases}
    {source : Written scope decls goal} : WrittenEntry host recognizer bases source → Option (Hole host recognizer)
  | .checked _ entry =>
    match entry.reply with
    | .negative _ hole => some hole
    | .positive _ => none

noncomputable def catalogueWritten (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    (source : Written scope decls goal) : List (WrittenEntry host recognizer bases source) :=
  match WrittenCutSpine.read source with
  | some (.cuts chain body) => (catalogue host recognizer bases _ body).map (.checked chain)
  | _ => []

theorem catalogueWritten_chain (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    {ctx : SubstitutionContext} (chain : Chain ctx) (body : Source .synth ctx.n ctx.source.dimensionCount) :
    catalogueWritten host recognizer bases (chain.applyWritten (.raw body : Written ctx.source ctx.sourceDecls .synth)) =
      (catalogue host recognizer bases ctx body).map (.checked chain) := by
  rw [catalogueWritten, WrittenCutSpine.read_chain]

theorem catalogueWritten_complete {host : Host} {recognizer : Recognizer} {bases : CoveringKan.Bases}
    {ctx : SubstitutionContext} (chain : Chain ctx) {body : Source .synth ctx.n ctx.source.dimensionCount}
    (entry : Entry host recognizer bases (ctx := ctx) body) :
    .checked chain entry ∈ catalogueWritten host recognizer bases (chain.applyWritten (.raw body)) := by
  rw [catalogueWritten_chain host recognizer bases]
  exact List.mem_map_of_mem (catalogue_complete host recognizer bases entry)

/-- The positive whole step retains the literal initial proof, restored
contextual step, strict drop and original CCHM conversion. -/
structure WrittenMove (host : Host) (recognizer : Recognizer) (source : Written scope decls goal) where
  initial : NativeCutProof scope
  ready : NativeCutProof scope
  target : NativeCutProof scope
  compiles : NativeTerms.compile host recognizer source = some initial
  step : Compatible roots.align ready target
  reads : target.inferredMember = initial.inferredMember
  decreases : sizeOf target.proof.tree < sizeOf initial.proof.tree
  originalConversion : NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization initial target

def ofPositive {host : Host} {recognizer : Recognizer} {ctx : SubstitutionContext}
    {body : Source .synth ctx.n ctx.source.dimensionCount} (chain : Chain ctx)
    (selected : Positive host recognizer ctx body) :
    WrittenMove host recognizer (chain.applyWritten (.raw body)) :=
  ⟨LiteralChains.initial chain selected.checked, LiteralChains.ready chain selected.checked, selected.target chain,
    LiteralChains.initial_compiles chain selected.checked,
    selected.step chain, selected.reads chain, selected.decreases chain, selected.originalConversion chain⟩

/-- Preserve the literal cuts in the initial native proof and use their
actual composite only at the checked local route. -/
noncomputable def readWritten (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    (source : Written scope decls goal) : Option (WrittenMove host recognizer source) :=
  (WrittenCutSpine.read source).bind fun
  | .raw _ => none
  | .cuts chain body => (firstPositive host recognizer bases _ body).map (ofPositive chain)

theorem readWritten_chain (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    {ctx : SubstitutionContext} (chain : Chain ctx) (body : Source .synth ctx.n ctx.source.dimensionCount) :
    readWritten host recognizer bases (chain.applyWritten (.raw body : Written ctx.source ctx.sourceDecls .synth)) =
      (firstPositive host recognizer bases ctx body).map (ofPositive chain) := by
  rw [readWritten, WrittenCutSpine.read_chain]
  rfl

theorem readWritten_iff (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    {ctx : SubstitutionContext} (chain : Chain ctx) (body : Source .synth ctx.n ctx.source.dimensionCount) :
    (readWritten host recognizer bases (chain.applyWritten (.raw body : Written ctx.source ctx.sourceDecls .synth))).isSome = true ↔
      ∃ (trail : DependentSpines.Trail body) (selected : Positive host recognizer ctx body),
        readTrail host recognizer bases ctx trail = some (.positive selected) := by
  rw [readWritten_chain, Option.isSome_map, firstPositive_iff]

end Written


end

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualCoveringKan.GuardSpines
