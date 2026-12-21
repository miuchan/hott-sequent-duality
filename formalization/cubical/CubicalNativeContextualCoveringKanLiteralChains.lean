import CubicalNativeContextualCoveringKanDependentSpines
import CubicalNativeCoveringKanBaseChange

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualCoveringKan.LiteralChains

open Lexical (SubstitutionContext)
open NativeCutProof (Compatible literalNativeUnitalCutPackedRoots ofReading)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Frame)
open NestedKanFull (Chain)
open OrdinaryRightFibreSpines (specialize)
open ResidualReceiptDiscovery (Hints)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open Spines (Checked Location)
open WrittenNat (Recognizer)

noncomputable section

set_option maxHeartbeats 1000000

section Restore

variable {ctx : SubstitutionContext} (chain : Chain ctx) (body : NativeCutProof ctx.source)
  {value : Section (body.type.reindex ctx.geometry.map)}
  (proof : NativeJudgement true ctx.target value)

/-- Restore the actual nested formation of the checked enclosing term.
This frame changes neither the local redex nor its matched receipt. -/
def restoreOuter : Frame proof (chain.retag body proof).proof :=
  ⟨.convert (chain.applyNative body).proof.formation (chain.restoreFrame body).identityIso, rfl,
    .convert (chain.applyNative body).proof.formation (chain.restoreFrame body).identityIso⟩

theorem restore_exact (same : value = body.member.pull ctx.geometry.map) :
    (chain.retag body proof).inferredMember = (chain.applyNative body).inferredMember := by
  have restored := (congrArg _ same).trans (chain.restore_member body)
  exact congrArg (fun value => InferredMember.mk _ value (chain.applyNative body).proof.formation) restored

end Restore

section CheckedChain

variable {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}
  {body : Source .synth ctx.n ctx.source.dimensionCount} (chain : Chain ctx)
  (checked : Checked host recognizer ctx body)

abbrev original : NativeCutProof ctx.source := ofReading checked.reading

def restoredLocation :
    Location (chain.retag (original checked) (specialize ctx checked.reading).proof).proof :=
  checked.location.through (restoreOuter chain (original checked) (specialize ctx checked.reading).proof)

/-- Every literal cut appears in the initial proof. The selected native
covering root is rebuilt at the common final scope and carried under
the actual comparison back to that original nested formation. -/
def initial : NativeCutProof ctx.target := chain.applyNative (original checked)

def ready : NativeCutProof ctx.target := chain.retag (original checked) (specialize ctx checked.reading).proof

def target : NativeCutProof ctx.target := (restoredLocation chain checked).target

theorem initial_compiles :
    NativeTerms.compile host recognizer (chain.applyWritten (.raw body)) = some (initial chain checked) := by
  rw [chain.compiles]
  simp only [NativeTerms.compile, (run_iff host recognizer body .synth checked.reading).mpr checked.derives,
    Option.bind_some, NativeTerms.termReading, Option.map_some, initial, original]

theorem fuses :
    ReductionPath (Compatible literalNativeUnitalCutPackedRoots.align) (initial chain checked)
      ((original checked).underSubstitution ctx.target ctx.geometry.code) :=
  chain.fuses (original checked)

theorem pushes :
    ReductionPath NativeCutProof.Step ((original checked).underSubstitution ctx.target ctx.geometry.code)
      (specialize ctx checked.reading) :=
  (original checked).structuralSpecialization_reaches ctx.target ctx.geometry.code

theorem ready_reads : (ready chain checked).inferredMember = (initial chain checked).inferredMember :=
  restore_exact chain (original checked) (specialize ctx checked.reading).proof rfl

/-- A compatible covering contraction under the real restoration frame. -/
theorem step : ContextualCoveringKan.Step (ready chain checked) (target chain checked) :=
  (restoredLocation chain checked).contraction

theorem ready_tree : (ready chain checked).proof.tree = (initial chain checked).proof.tree := by
  change (specialize ctx checked.reading).proof.tree = (chain.applyNative (original checked)).proof.tree
  exact ((original checked).structuralSpecialization_tree ctx.target ctx.geometry.map).trans
    (chain.tree (original checked)).symm

theorem decreases : sizeOf (target chain checked).proof.tree < sizeOf (initial chain checked).proof.tree := by
  rw [← ready_tree chain checked]
  exact ContextualCoveringKan.decreases (step chain checked)

theorem reads : (target chain checked).inferredMember = (initial chain checked).inferredMember :=
  (ContextualCoveringKan.reads (step chain checked)).symm.trans (ready_reads chain checked)

/-- The conversion to the restored starting proof is certified as
symmetric conversion. The ensuing compatible step is directed. -/
theorem restoreConversion :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (initial chain checked) (ready chain checked) :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital (ready_reads chain checked).symm)

theorem originalConversion :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (initial chain checked) (target chain checked) :=
  (restoreConversion chain checked).trans (ContextualCoveringKan.replays (step chain checked))

end CheckedChain

section ExistingCover

variable {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer}
  {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
  {cap : Source .synth ctx.n ctx.source.dimensionCount}
  {guards : Fin width → BoundSides.Dimension ctx.source.dimensionCount}
  {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
  (head : ExtendedHeadDecision.KanHead host recognizer ctx.sourceDecls family cap guards walls)
  (cover : ∀ {d} (point : ctx.new.At d), ∃ i, (CoveringKan.region ctx guards i).holds point)

private theorem headPushed :
    NestedKanFull.pushed (.single ctx) head = specialize ctx head.reading :=
  NativeCutProof.ofReading_normalReading (NestedKanFull.compiled (.single ctx) head)

private def coverLocation : Location (specialize ctx head.reading).proof := by
  refine Location.ofRoot (CoveringKan.assembled (.single ctx) head cover) ?_
  rw [← headPushed head]
  exact .pushed (.single ctx) head cover

/-- Retain an already checked covering Kan head. All of the ordinary
dependent source frames can build around it, even when one wall is full. -/
def coveredHead : Checked host recognizer ctx (.compose family cap guards walls) :=
  ⟨head.reading, head.accepts, coverLocation head cover⟩

theorem coveredHead_target :
    (coveredHead head cover).location.target = CoveringKan.assembled (.single ctx) head cover := by
  unfold coveredHead coverLocation
  exact Location.ofRoot_target _ _

variable {final : Presheaf.{0}} {count : Nat} (destination : Telescope final count) (decls : VariableDeclarations destination)
  {written : LexicalSubstitution ctx.m ctx.target.dimensionCount count destination.dimensionCount}
  (geometry : LexicalSubstitution.Geometry ctx.target destination written)

/-- Pull back the existing cover using the actual signed region pullbacks.
The resulting checked head retains the same original cap and wall readings. -/
def appendCoveredHead : Checked host recognizer (ctx.thenDo destination decls geometry) (.compose family cap guards walls) :=
  coveredHead (ctx := ctx.thenDo destination decls geometry) head
    (CoveringKan.BaseChange.covers_pull destination decls geometry cover)

theorem appendCoveredHead_reads (chain : Chain ctx) :
    (target (.append chain destination decls geometry) (appendCoveredHead head cover destination decls geometry)).inferredMember =
      ((CoveringKan.assembled chain head cover).structuralSpecialization destination geometry.map).inferredMember := by
  let later := Chain.append chain destination decls geometry
  let checked := appendCoveredHead head cover destination decls geometry
  have first : (target later checked).inferredMember = (NestedKanFull.compiled later head).inferredMember :=
    reads later checked
  have another := CoveringKan.assembled_reads (ctx := ctx.thenDo destination decls geometry) later head
    (CoveringKan.BaseChange.covers_pull destination decls geometry cover)
  exact first.trans ((congrArg NativeCutProof.inferredMember
    (CoveringKan.BaseChange.assembly_specializes destination decls geometry chain head cover)).trans another).symm

theorem appendCoveredHead_full (chain : Chain ctx) (index : Fin width)
    (full : CutBoundary.FullWall (MixedKanFull.movedGuard (ctx.thenDo destination decls geometry) (guards index))) :
    (target (.append chain destination decls geometry) (appendCoveredHead head cover destination decls geometry)).inferredMember =
      (NestedKanFull.wallReduct (.append chain destination decls geometry) head index full).inferredMember :=
  (reads (.append chain destination decls geometry) (appendCoveredHead head cover destination decls geometry)).trans
    (NestedKanFull.wallReduct_reads (.append chain destination decls geometry) head index full)

end ExistingCover

/-- A successful reading of an actual chain and its fully checked
compound source. The written index uses the chain's literal cuts. -/
inductive Packet (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Type 1 where
  | checked {ctx : SubstitutionContext} (chain : Chain ctx)
      {body : Source .synth ctx.n ctx.source.dimensionCount} (selected : Checked host recognizer ctx body) :
      Packet host recognizer (chain.applyWritten (.raw body))

section Packet

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {mode : Judgement} {goal : Goal c mode} {host : Host} {recognizer : Recognizer}
  {origin : Written scope decls goal}

def Packet.initial : Packet host recognizer origin → NativeCutProof scope
  | .checked chain selected => LiteralChains.initial chain selected

def Packet.ready : Packet host recognizer origin → NativeCutProof scope
  | .checked chain selected => LiteralChains.ready chain selected

def Packet.target : Packet host recognizer origin → NativeCutProof scope
  | .checked chain selected => LiteralChains.target chain selected

theorem Packet.compiles (packet : Packet host recognizer origin) :
    NativeTerms.compile host recognizer origin = some packet.initial := by
  cases packet with | checked chain selected => exact initial_compiles chain selected

theorem Packet.step (packet : Packet host recognizer origin) : ContextualCoveringKan.Step packet.ready packet.target := by
  cases packet with | checked chain selected => exact LiteralChains.step chain selected

theorem Packet.decreases (packet : Packet host recognizer origin) :
    sizeOf packet.target.proof.tree < sizeOf packet.initial.proof.tree := by
  cases packet with | checked chain selected => exact LiteralChains.decreases chain selected

theorem Packet.reads (packet : Packet host recognizer origin) :
    packet.target.inferredMember = packet.initial.inferredMember := by
  cases packet with | checked chain selected => exact LiteralChains.reads chain selected

theorem Packet.originalConversion (packet : Packet host recognizer origin) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization packet.initial packet.target := by
  cases packet with | checked chain selected => exact LiteralChains.originalConversion chain selected

end Packet

section Read

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {mode : Judgement} {goal : Goal c mode}

def readWritten (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    (source : Written scope decls goal) : Option (Packet host recognizer source) :=
  (WrittenCutSpine.read source).bind fun
  | .cuts chain body => (DependentSpines.readChecked host recognizer bases _ body).map (.checked chain)
  | .raw _ => none

theorem readWritten_chain (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    {ctx : SubstitutionContext} (chain : Chain ctx) (body : Source .synth ctx.n ctx.source.dimensionCount) :
    readWritten host recognizer bases (chain.applyWritten (.raw body : Written ctx.source ctx.sourceDecls .synth)) =
      (DependentSpines.readChecked host recognizer bases ctx body).map (.checked chain) := by
  rw [readWritten, WrittenCutSpine.read_chain]
  rfl

theorem readWritten_chain_iff (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    {ctx : SubstitutionContext} (chain : Chain ctx) (body : Source .synth ctx.n ctx.source.dimensionCount) :
    (readWritten host recognizer bases (chain.applyWritten (.raw body : Written ctx.source ctx.sourceDecls .synth))).isSome = true ↔
      ∃ trail : DependentSpines.Trail body, (DependentSpines.readTrail host recognizer bases ctx trail).isSome = true := by
  rw [readWritten_chain host recognizer bases, Option.isSome_map, DependentSpines.readChecked_iff]

/-- A subsequent literal cut still reads the actual accumulated chain.
Only the local checking context is composed for the recheck. -/
theorem readWritten_append (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    {ctx : SubstitutionContext} (chain : Chain ctx) (body : Source .synth ctx.n ctx.source.dimensionCount)
    {final : Presheaf.{0}} {count : Nat} (target : Telescope final count) (declarations : VariableDeclarations target)
    {written : LexicalSubstitution ctx.m ctx.target.dimensionCount count target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry ctx.target target written) :
    readWritten host recognizer bases
        (.cut (ctx.next target declarations geometry) (chain.applyWritten (.raw body))) =
      (DependentSpines.readChecked host recognizer bases (ctx.thenDo target declarations geometry) body).map
        (.checked (.append chain target declarations geometry)) :=
  readWritten_chain host recognizer bases (.append chain target declarations geometry) body

/-- Recheck a specified route through the same original source when the
caller needs to keep its chosen dependent operand. -/
def readRoute (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    {ctx : SubstitutionContext} (chain : Chain ctx) {body : Source .synth ctx.n ctx.source.dimensionCount}
    (trail : DependentSpines.Trail body) : Option (Packet host recognizer (chain.applyWritten (.raw body))) :=
  (DependentSpines.readTrail host recognizer bases ctx trail).map (.checked chain)

theorem readRoute_exact (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    {ctx : SubstitutionContext} (chain : Chain ctx) {body : Source .synth ctx.n ctx.source.dimensionCount}
    {trail : DependentSpines.Trail body} {selected : Checked host recognizer ctx body}
    (rechecked : DependentSpines.readTrail host recognizer bases ctx trail = some selected) :
    readRoute host recognizer bases chain trail = some (.checked chain selected) := by
  rw [readRoute, rechecked]
  rfl

structure Result (host : Host) (recognizer : Recognizer) (source : Written scope decls goal) where
  prepared : Packet host recognizer source
  tail : Integrated.Result prepared.target

variable {host : Host} {recognizer : Recognizer} {origin : Written scope decls goal}

def complete (hints : Hints) (checks : Integrated.Partial.Query) (packet : Packet host recognizer origin) :
    Result host recognizer origin :=
  ⟨packet, ResidualGapNormalization.normalize hints checks packet.target⟩

def runWritten (host : Host) (recognizer : Recognizer) (bases : CoveringKan.Bases)
    (hints : Hints) (checks : Integrated.Partial.Query) (source : Written scope decls goal) :
    Option (Result host recognizer source) :=
  (readWritten host recognizer bases source).map (complete hints checks)

theorem Result.compiles (done : Result host recognizer origin) :
    NativeTerms.compile host recognizer origin = some done.prepared.initial :=
  done.prepared.compiles

theorem Result.terminal (done : Result host recognizer origin) : ∀ next, ¬ Integrated.Full done.tail.last next :=
  done.tail.terminal

theorem Result.reads (done : Result host recognizer origin) :
    done.tail.last.inferredMember = done.prepared.initial.inferredMember :=
  done.tail.reads.trans done.prepared.reads

theorem Result.originalConversion (done : Result host recognizer origin) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization done.prepared.initial done.tail.last :=
  done.prepared.originalConversion.trans (NativeCutProof.symmetricCutSpecialization_iff_unital.mpr
    (congrArg InferredMember.unital done.tail.reads.symm))

end Read
end

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualCoveringKan.LiteralChains
