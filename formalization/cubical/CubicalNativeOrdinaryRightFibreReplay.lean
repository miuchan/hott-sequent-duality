import CubicalNativeWrittenOrdinaryStrategy
import CubicalNativePrincipalObligationLocations

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryRightFibreReplay

open FormationCompiler (Derivation Comparison)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)
open GeneratedFormation (Names Resolver Certificate)
open WrittenNat (Recognizer)
open AutomaticOrdinaryCuts (Receipt readReceipt)
open NativeCutProof (Step ofReading OrdinarySpecializationReplay ordinarySpecializationReplayPackedRoots)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Frame Located Marker MarkQuery)
open NativeJudgement (CompatibleStep)
open SimpleFunctions (ReductionPath)

noncomputable section
set_option maxHeartbeats 2400000

namespace NativeFrame

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
  {A B C : Small c} {a : Section A} {b : Section B} {d : Section C}
  {inside : NativeJudgement true scope a} {middle : NativeJudgement true scope b} {outside : NativeJudgement true scope d}

def through (first : Frame inside middle) (next : Frame middle outside) : Frame inside outside :=
  ⟨fun replacement => next.rebuild (first.rebuild replacement),
    (congrArg next.rebuild first.original).trans next.original,
    fun step => next.carry (first.carry step)⟩

private theorem cast_allow {a b : Section A} (proof : NativeJudgement false scope a) (same : a = b) :
    (same ▸ proof : NativeJudgement false scope b).allowCuts = same ▸ proof.allowCuts := by
  cases same
  rfl

def castValue {a b : Section A} (proof : NativeJudgement false scope a) (same : a = b) :
    Frame proof.allowCuts (same ▸ proof : NativeJudgement false scope b).allowCuts := by
  cases same
  exact ⟨id, rfl, fun edge => edge⟩

def convert (form : Derivation c B) (iso : FibrantIso A B) (proof : NativeJudgement false scope a) :
    Frame proof.allowCuts (.convert form iso proof : NativeJudgement false scope (DependentPiSigma.convert iso a)).allowCuts :=
  ⟨.convert form iso, rfl, .convert form iso⟩

private def finished {old : Presheaf.{0}} {oldType : Small old}
    {change : Map c old} (comparison : Comparison A oldType change) {original : Section oldType}
    (form : Derivation old oldType) (proof : NativeJudgement false scope a)
    (reads : Section.Compares comparison original a) :
    Frame proof.allowCuts (NativeJudgement.finish comparison form proof reads).allowCuts :=
  through (convert (.pull form change) comparison.iso proof)
    (castValue (.convert (.pull form change) comparison.iso proof)
      (CutFreeJudgement.convert_to_pull comparison reads))

section Specialization

variable {old new : Presheaf.{0}} {m k : Nat} {source : Telescope old m} (target : Telescope new k)
  (change : Map new old)

/-- Specializing a conversion keeps the actual pulled proof inside its
    reindexed isomorphism and the exact section comparison. -/
def specializeConvert {A B : Small old} {member : Section A} (form : Derivation old B)
    (iso : FibrantIso A B) (child : NativeJudgement false source member) :
    Frame (child.eliminateAlong target change).allowCuts
      ((NativeJudgement.convert form iso child).eliminateAlong target change).allowCuts :=
  through (convert (.pull form change) (iso.reindex change) (child.eliminateAlong target change))
    (castValue (.convert (.pull form change) (iso.reindex change) (child.eliminateAlong target change))
      (CutFreeJudgement.convert_pull iso member change))

/-- The actual moved right field sits under its dependent-fibre
    conversion, the pair, and the final specialization comparison. -/
def specializePairRight {domain : Small old} {family : Small domain.family.total}
    {left : Section domain} {right : Section (family.reindex left.member)}
    (form : Derivation domain.family.total family)
    (lhs : NativeJudgement false source left) (rhs : NativeJudgement false source right) :
    Frame (rhs.eliminateAlong target change).allowCuts
      ((NativeJudgement.pair form lhs rhs).eliminateAlong target change).allowCuts := by
  let head := Comparison.canonical domain change
  let tail := Comparison.canonical family head.map.value
  let firstLocal := lhs.eliminateAlong target change
  let agrees : Section.Compares head left (left.pull change) := Section.recover_compares head left
  let selected := selectedBody head tail left (left.pull change) agrees
  let selectedForm := (.pull (.pull form head.map.value) (left.pull change).member : Derivation new _)
  let rightLocal := NativeJudgement.localizeProof selected right selectedForm (rhs.eliminateAlong target change)
  let pairProof := NativeJudgement.pair (.pull form head.map.value) firstLocal rightLocal
  have localize : Frame (rhs.eliminateAlong target change).allowCuts rightLocal.allowCuts :=
    convert selectedForm (CutFreeJudgement.reverseIso selected.iso) (rhs.eliminateAlong target change)
  have pair : Frame rightLocal.allowCuts pairProof.allowCuts :=
    ⟨NativeJudgement.pair (.pull form head.map.value) firstLocal.allowCuts, rfl,
      CompatibleStep.pairRight (.pull form head.map.value) firstLocal.allowCuts⟩
  have reads : Section.Compares (head.sigma tail) (pairTerm left right)
      (pairTerm (left.pull change) (CutFreeJudgement.localize selected right)) :=
    sigma_substitute_pair head tail left (left.pull change) right
      (CutFreeJudgement.localize selected right) agrees (CutFreeJudgement.localize_compares selected right)
  exact through (through localize pair) (finished (head.sigma tail) (.sigma lhs.formation form) pairProof reads)

end Specialization
end NativeFrame

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}

/-- Retain the source readings of the pair and the chosen host
    conversion at its actual dependent right fibre. -/
structure Plan (ctx : SubstitutionContext) where
  domain : Small ctx.old
  family : Small domain.family.total
  head : Derivation ctx.old domain
  tail : Derivation domain.family.total family
  left : SurfaceAt ctx.source head
  right : SurfaceReading ctx.source
  iso : FibrantIso right.type (family.reindex left.member.member)
  ordinary : Receipt (ofReading right)

namespace Plan

variable {ctx : SubstitutionContext} (plan : Plan ctx)

abbrev rightGoal := Derivation.pull plan.tail plan.left.member.member

def originalReading : SurfaceReading ctx.source :=
  .ofDecorated (.pair plan.tail plan.left.term (.convert plan.rightGoal plan.iso plan.right.term))

def source : NativeCutProof ctx.target :=
  (ofReading plan.originalReading).underSubstitution ctx.target ctx.geometry.code

def afterCut : NativeCutProof ctx.target :=
  (ofReading plan.originalReading).structuralSpecialization ctx.target ctx.geometry.map

def inner : NativeCutProof ctx.target :=
  (ofReading plan.right).structuralSpecialization ctx.target ctx.geometry.map

def innerNext : NativeCutProof ctx.target :=
  plan.ordinary.target.structuralSpecialization ctx.target ctx.geometry.map

private theorem structural_compiled (reading : SurfaceReading ctx.source) :
    ((ofReading reading).structuralSpecialization ctx.target ctx.geometry.map).proof =
      (reading.term.read.eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  change (reading.term.read.allowCuts.normalizeCuts.eliminateAlong ctx.target ctx.geometry.map).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]

/-- Recover the precise inner location from the original dependent
    proof, with both native specialization comparisons still present. -/
def frame : Frame plan.inner.proof plan.afterCut.proof := by
  unfold inner afterCut
  rw [structural_compiled, structural_compiled]
  exact NativeFrame.through (NativeFrame.specializeConvert ctx.target ctx.geometry.map plan.rightGoal plan.iso plan.right.term.read)
    (NativeFrame.specializePairRight ctx.target ctx.geometry.map plan.tail plan.left.term.read
      (.convert plan.rightGoal plan.iso plan.right.term.read))

theorem repaired : OrdinarySpecializationReplay plan.inner plan.innerNext :=
  .afterCut ctx.geometry.code plan.ordinary.beta

private def alignedTarget :
    {after : NativeJudgement true ctx.target plan.inner.member // Rebuilt.repairRoots.moves plan.inner.proof after} := by
  have replay := plan.repaired
  generalize plan.innerNext = next at replay
  obtain ⟨T, v, proof⟩ := next
  have fields := InferredMember.mk.inj replay.preserves_inferredMember
  have types : plan.inner.type = T := fields.1
  subst T
  have members : plan.inner.member = v := eq_of_heq fields.2.1
  subst v
  exact ⟨proof, .inl (.inr replay)⟩

abbrev replayRoot : Marker := fun {_ _ _ _ _} proof => ∃ after, Rebuilt.repairRoots.moves proof after

def occurrence : Located replayRoot plan.afterCut.proof :=
  ⟨ctx.new, ctx.m, ctx.target, plan.inner.type, plan.inner.member, plan.inner.proof,
    ⟨plan.alignedTarget.val, plan.alignedTarget.property⟩, plan.frame⟩

def reduct : NativeCutProof ctx.target :=
  pack (plan.occurrence.frame.rebuild plan.alignedTarget.val)

theorem contextual_step : Integrated.Exact plan.afterCut plan.reduct := by
  apply Integrated.exact_iff_compatible.mpr
  exact .atProof (plan.occurrence.applyRoot
    (.inl (.inr (.inl (.inr plan.alignedTarget.property)))))

/-- Test a property at the actual residual occurrence, retaining the
    frame so a certified reply can be placed back in the original proof. -/
def markedLocation {mark : Marker} (detect : MarkQuery mark) : Option (Located mark plan.afterCut.proof) :=
  (detect plan.occurrence.proof).map fun found => ⟨_, _, _, _, _, plan.occurrence.proof, found.down, plan.frame⟩

theorem schedule : ReductionPath Integrated.Exact plan.source plan.reduct := by
  have first : ReductionPath Step plan.source plan.afterCut :=
    (ofReading plan.originalReading).structuralSpecialization_reaches ctx.target ctx.geometry.code
  exact (first.lift id (fun step => .single (.inl (.inl (.inl step))))).trans (.single plan.contextual_step)

theorem reads : plan.reduct.inferredMember = plan.source.inferredMember :=
  (Integrated.trace_reads plan.schedule).symm

end Plan
/-- Select the actual visible sum annotation before the recursive right
    field is checked. Rebuilt ascriptions use a separate lane. -/
private structure VisibleSum (reading : Lexical.TypeReading c) where
  domain : Small c
  family : Small domain.family.total
  head : Derivation c domain
  tail : Derivation domain.family.total family
  reads : reading.expected = ⟨domain.sigma family, .sigma head tail⟩

private def visibleSum : (reading : Lexical.TypeReading c) → Option (VisibleSum reading)
  | ⟨⟨_, .sigma head tail⟩, _⟩ => some ⟨_, _, head, tail, rfl⟩
  | _ => none

variable (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
  (ctx : SubstitutionContext)
  (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
  (left : Source .check ctx.n ctx.source.dimensionCount)
  (right : Source .synth ctx.n ctx.source.dimensionCount)

abbrev writtenPair : Written ctx.source ctx.sourceDecls .synth :=
  .raw (.ascribe type (.pair left (.convert right)))

abbrev writtenCut := Written.cut ctx (writtenPair ctx type left right)

/-- Read the actual checked pair type and left field, then reuse the
    ordinary receipt of its original synthesized right argument. The
    conversion is the original test at the selected dependent fibre. -/
noncomputable def readPlan : Option (Plan ctx) := do
  let reading ← run host recognizer ctx.source ctx.sourceDecls type (.russell .formation)
  let selected ← visibleSum reading
  let lhs ← run host recognizer ctx.source ctx.sourceDecls left (.check ⟨⟨_, selected.head⟩, none⟩)
  let rhs ← run host recognizer ctx.source ctx.sourceDecls right .synth
  (match host.lexical.conversions.query rhs.formation (.pull selected.tail lhs.member.member) with
    | none => none
    | some iso => Option.map
        (fun receipt => ⟨selected.domain, selected.family, selected.head, selected.tail, lhs, rhs, iso, receipt⟩)
        (readReceipt resolve (ofReading rhs)))

private theorem compiledPair (reading : Lexical.TypeReading ctx.old) (selected : VisibleSum reading)
    (lhs : SurfaceAt ctx.source selected.head) (rhs : SurfaceReading ctx.source)
    (iso : FibrantIso rhs.type (selected.family.reindex lhs.member.member))
    (receipt : Receipt (ofReading rhs))
    (typeAt : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) reading)
    (leftAt : Derives host recognizer (_decls := ctx.sourceDecls) left (.check ⟨⟨_, selected.head⟩, none⟩) lhs)
    (rightAt : Derives host recognizer (_decls := ctx.sourceDecls) right .synth rhs)
    (chosen : host.lexical.conversions.query rhs.formation (.pull selected.tail lhs.member.member) = some iso) :
    NativeTerms.compile host recognizer (writtenPair ctx type left right) =
      some (ofReading (Plan.originalReading ⟨selected.domain, selected.family, selected.head, selected.tail, lhs, rhs, iso, receipt⟩)) := by
  obtain ⟨⟨total, original⟩, metadata⟩ := reading
  obtain ⟨domain, family, head, tail, fits⟩ := selected
  change ExpectedType.mk total original = ⟨domain.sigma family, .sigma head tail⟩ at fits
  have totalEq := (ExpectedType.mk.inj fits).1
  subst total
  have originalEq := eq_of_heq (ExpectedType.mk.inj fits).2
  subst original
  let goal := (⟨⟨domain.sigma family, .sigma head tail⟩, metadata⟩ : Lexical.TypeReading ctx.old)
  let checked := (⟨DependentPiSigma.convert iso rhs.member, .convert (.pull tail lhs.member.member) iso rhs.term, rfl⟩ :
    SurfaceAt ctx.source (.pull tail lhs.member.member))
  have converted : rhs.coerce host.lexical.conversions (.pull tail lhs.member.member) = some checked :=
    (rhs.coerce_exact _ _ _).mpr ⟨iso, chosen, rfl⟩
  have pairAt : Derives host recognizer (_decls := ctx.sourceDecls) (.pair left (.convert right)) (.check goal)
      (ExpectedType.pairResult tail lhs checked) :=
    Derives.pair (goal := goal) (site := Lexical.IntroductionSite.direct) rfl leftAt (.convert rightAt converted)
  have read := (run_iff host recognizer _ _ _).mpr (Derives.ascribe typeAt pairAt)
  rw [NativeTerms.compile, read]
  rfl

/-- The read plan's source is precisely the compiled original pair
    under the actual written mixed substitution. -/
theorem compiles {plan : Plan ctx} (found : readPlan host recognizer resolve ctx type left right = some plan) :
    NativeTerms.compile host recognizer (writtenCut ctx type left right) = some plan.source := by
  simp only [readPlan, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨reading, readType, selected, _, lhs, readLeft, rhs, readRight, found⟩ := found
  cases chosen : host.lexical.conversions.query rhs.formation (.pull selected.tail lhs.member.member) with
  | none => simp [chosen] at found
  | some iso =>
    rw [chosen] at found
    obtain ⟨receipt, _, rfl⟩ := Option.map_eq_some_iff.mp found
    have actual := compiledPair host recognizer ctx type left right reading selected lhs rhs iso receipt
      ((run_iff host recognizer type (.russell .formation) reading).mp readType)
      ((run_iff host recognizer left (.check ⟨⟨_, selected.head⟩, none⟩) lhs).mp readLeft)
      ((run_iff host recognizer right .synth rhs).mp readRight) chosen
    rw [NativeTerms.compile, actual, Option.map_some]
    rfl

/-- The prepass is complete for a directly selected dependent pair whose
    checked synthesized right-hand redex is in the registered ordinary
    source class. The conversion is still the actual host result. -/
theorem available {domain : Small ctx.old} {family : Small domain.family.total}
    {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain.sigma family, .sigma head tail⟩)}
    {lhs : SurfaceAt ctx.source head} {rhs : SurfaceReading ctx.source}
    {iso : FibrantIso rhs.type (family.reindex lhs.member.member)}
    (typeAt : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
      ⟨⟨domain.sigma family, .sigma head tail⟩, metadata⟩)
    (leftAt : Derives host recognizer (_decls := ctx.sourceDecls) left (.check ⟨⟨_, head⟩, none⟩) lhs)
    (rightAt : Derives host recognizer (_decls := ctx.sourceDecls) right .synth rhs)
    (chosen : host.lexical.conversions.query rhs.formation (.pull tail lhs.member.member) = some iso)
    (complete : resolve.Complete)
    (registered : WrittenOrdinaryStrategy.Registered host recognizer names
      (.raw right : Written ctx.source ctx.sourceDecls .synth)) :
    ∃ plan, readPlan host recognizer resolve ctx type left right = some plan := by
  obtain ⟨earlier, planned⟩ := WrittenOrdinaryStrategy.registered_available resolve host recognizer complete registered
  have rightReads := (run_iff host recognizer right .synth rhs).mpr rightAt
  have rightCompiled : NativeTerms.compile host recognizer (.raw right : Written ctx.source ctx.sourceDecls .synth) =
      some (ofReading rhs) := by
    rw [NativeTerms.compile, rightReads]
    rfl
  change ((NativeTerms.compile host recognizer (.raw right : Written ctx.source ctx.sourceDecls .synth)).bind
    fun proof => (readReceipt resolve proof).map fun receipt =>
      (⟨_, _, ctx.source, proof, receipt, WrittenOrdinaryStrategy.Chain.done ctx.source⟩ : WrittenOrdinaryStrategy.Plan ctx.source)) = some earlier at planned
  rw [rightCompiled, Option.bind_some] at planned
  obtain ⟨receipt, got, _⟩ := Option.map_eq_some_iff.mp planned
  refine ⟨⟨domain, family, head, tail, lhs, rhs, iso, receipt⟩, ?_⟩
  simp only [readPlan, (run_iff host recognizer _ _ _).mpr typeAt,
    (run_iff host recognizer _ _ _).mpr leftAt, rightReads, visibleSum, chosen, got,
    Option.bind_eq_bind, Option.bind_some, Option.map_some]

/-- Feed the actual located replay, preceded by the genuine cut steps,
    to the same integrated partial normalizer. -/
def readPrefix : Option (NativeTerms.CompiledPrefix host recognizer (writtenCut ctx type left right)) :=
  match found : readPlan host recognizer resolve ctx type left right with
  | none => none
  | some plan => some ⟨plan.source, plan.reduct,
      compiles host recognizer resolve ctx type left right found, plan.schedule⟩

theorem readPrefix_available {plan : Plan ctx}
    (found : readPlan host recognizer resolve ctx type left right = some plan) :
    (readPrefix host recognizer resolve ctx type left right).isSome := by
  unfold readPrefix
  split
  · rename_i missing
    rw [found] at missing
    contradiction
  · rfl


end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryRightFibreReplay
