import CubicalNativeDefinitiveSourceConversions
import CubicalNativeSourceFormationRegistration

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveRebuiltGlueInspection

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Payload certify)
open GeneratedFormation.SourceRegistration (Compare Table build compare exposeGlue)
open NativeCutProof (glueRedex)
open NativeCutProof.NatNormalization
open Integrated.ConversionDecision (iso_eq_of_forward)
open Integrated.Partial (LocalChecks)
open NativeJudgement.StepSearch (Inspection)
open PathGlueRetag (CancelRoundtrip rebuildIso rebuiltGoal reexposedTerm roundtripProof)
open WrittenNat (Recognizer)

set_option maxHeartbeats 1100000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

structure Choice (first : NativeCutProof scope) where
  target : NativeCutProof scope
  root : RebuiltGlueBeta.Root first target

theorem Choice.reads {first : NativeCutProof scope} (chosen : Choice first) :
    first.inferredMember = chosen.target.inferredMember :=
  chosen.root.reads

private theorem choice_transport {first next : NativeCutProof scope}
    (same : first = next) (picked : Choice first) : (same ▸ picked : Choice next).target = picked.target := by
  cases same
  rfl

def Choice.answer {proof : NativeJudgement true scope a} (chosen : Choice (pack proof)) :
    {hit : {next // Integrated.rebuiltGlueRoots.moves proof next} // pack hit.val = chosen.target} := by
  rcases chosen with ⟨⟨target, member, next⟩, root⟩
  have exact := InferredMember.mk.inj root.reads
  have types : A = target := exact.1
  subst target
  have values : a = member := eq_of_heq exact.2.1
  subst member
  exact ⟨⟨next, root⟩, rfl⟩

/-- The checked source spine supplies the actual lexical substitutions,
    including every ordered dimension and face premise. -/
def compiled (spine : RebuiltGlueBeta.Spine scope) : Choice spine.proofs.initial :=
  ⟨spine.proofs.base, .compiled spine⟩

def pushed (spine : RebuiltGlueBeta.Spine scope) : Choice (RebuiltGlueBeta.pushed spine.proofs.initial) :=
  ⟨RebuiltGlueBeta.pushed spine.proofs.base, .pushed spine⟩

section Written

variable {decls : VariableDeclarations scope} {mode : Judgement} {goal : Goal c mode}
  {host : Host} {recognizer : Recognizer} {written : Written scope decls goal}

/-- Retain exact agreement with compile before offering the selected
    native root. -/
structure WrittenChoice (host : Host) (recognizer : Recognizer) (written : Written scope decls goal) where
  initial : NativeCutProof scope
  compiles : NativeTerms.compile host recognizer written = some initial
  choice : Choice initial
  specializedChoice : Choice (RebuiltGlueBeta.pushed initial)

noncomputable def readWritten (host : Host) (recognizer : Recognizer) (written : Written scope decls goal) :
    Option (WrittenChoice host recognizer written) :=
  (RebuiltGlueBeta.parse host recognizer written).map fun parsed =>
    ⟨parsed.spine.proofs.initial, parsed.compiles, compiled parsed.spine, pushed parsed.spine⟩

theorem readWritten_exact {parsed : RebuiltGlueBeta.Parsed host recognizer written}
    (found : RebuiltGlueBeta.parse host recognizer written = some parsed) :
    readWritten host recognizer written =
      some ⟨parsed.spine.proofs.initial, parsed.compiles, compiled parsed.spine, pushed parsed.spine⟩ := by
  simp only [readWritten, found, Option.map_some]

end Written

private structure Verified (claim : Prop) : Type 1 where
  down : claim

private def equalForm (probe : Compare) (initial : Table) {B : Small c}
    (left : Derivation c A) (right : Derivation c B) :
    Option (Verified ((⟨A, left⟩ : ExpectedType c) = ⟨B, right⟩)) := do
  let registered ← build probe initial (GeneratedFormation.Inventory.fields left ++ GeneratedFormation.Inventory.fields right)
  let got ← certify registered.registry.resolve left
  let wanted ← certify registered.registry.resolve right
  if same : got.compare wanted = true then
    return ⟨eq_of_heq (Sigma.mk.inj ((got.compare_iff wanted).mp same)).2⟩
  else none

private theorem equalForm_complete (probe : Compare) (initial : Table) {B : Small c}
    (left : Derivation c A) (right : Derivation c B)
    (same : (⟨A, left⟩ : ExpectedType c) = ⟨B, right⟩)
    (ready : (build probe initial (GeneratedFormation.Inventory.fields left ++
      GeneratedFormation.Inventory.fields right)).isSome = true) :
    equalForm probe initial left right = some ⟨same⟩ := by
  have fields := ExpectedType.mk.inj same
  have types : A = B := fields.1
  subst B
  have exactForm := eq_of_heq fields.2
  subst right
  obtain ⟨registration, named⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨cert⟩ := registration.certificate left (fun item listed => List.mem_append_left _ listed)
  obtain ⟨found, reads⟩ := Option.isSome_iff_exists.mp
    (GeneratedFormation.certify_complete registration.registry.resolve registration.registry.complete cert)
  simp only [equalForm, named, reads, Option.bind_eq_bind, Option.bind_some,
    dite_eq_left ((found.compare_iff found).mpr rfl), Option.pure_def]

private def equalPayload (probe : Compare) (actual wanted : Payload) : Option (Verified (actual = wanted)) :=
  match compare probe actual wanted with
  | some (.isTrue same) => some ⟨same⟩
  | _ => none

private theorem equalPayload_complete (probe : Compare) (actual wanted : Payload)
    (same : actual = wanted) (ready : (compare probe actual wanted).isSome = true) :
    equalPayload probe actual wanted = some ⟨same⟩ := by
  obtain ⟨test, known⟩ := Option.isSome_iff_exists.mp ready
  cases test with
  | isTrue agrees => simp only [equalPayload, known]
  | isFalse disagreement => exact (disagreement same).elim

private structure Envelope (c : Presheaf.{0}) where
  prior : ExpectedType c
  forward : Payload

private def envelope : {B : Small c} → {b : Section B} → NativeJudgement true scope b → Option (Envelope c)
  | _, _, .convert _ _ (.convert middle go _) => some ⟨⟨_, middle⟩, .pull go.forward.value⟩
  | _, _, _ => none

private theorem same_wrappers {before after : NativeCutProof scope} (cancel : CancelRoundtrip before after)
    {B : Small c} (middle : Derivation c B) (go : FibrantIso A B) (term : NativeJudgement true scope a)
    (description : envelope before.proof = some ⟨⟨B, middle⟩, .pull go.forward.value⟩)
    (exposed : after = pack term) :
    before = pack (roundtripProof go middle term.formation term) := by
  cases cancel with
  | cancel actual inside outside original restoration =>
    have fields := NativeCutProof.mk.inj exposed
    have typeEq := fields.1
    subst A
    have memberEq := eq_of_heq fields.2.1
    subst a
    have termEq := eq_of_heq fields.2.2
    subst term
    have tags := Envelope.mk.inj (Option.some.inj description)
    have insideFields := ExpectedType.mk.inj tags.1
    have priorEq := insideFields.1
    subst B
    have insideEq := eq_of_heq insideFields.2
    subst middle
    have iso := iso_eq_of_forward (eq_of_heq (Payload.pull.inj tags.2).2.2)
    subst go
    subst outside
    rfl

private def outerGlue : {B : Small c} → {b : Section B} →
    NativeJudgement true scope b → Option (DependentGlue.Formation c)
  | _, _, .unglue formed _ => some formed
  | _, _, _ => none

private def innerGlue : {B : Small c} → {b : Section B} →
    NativeJudgement true scope b → Option (NativeCutProof scope)
  | _, _, .unglue _ operand => some (pack operand)
  | _, _, _ => none

private theorem whole_congr (formed : DependentGlue.Formation c) {first next : Section formed.type}
    {head : NativeJudgement true scope first} {body : NativeJudgement true scope next}
    (same : pack head = pack body) : pack (.unglue formed head) = pack (.unglue formed body) := by
  have fields := NativeCutProof.mk.inj same
  have member : first = next := eq_of_heq fields.2.1
  subst next
  have term : head = body := eq_of_heq fields.2.2
  subst body
  rfl

private structure DirectChoice (proof : NativeCutProof scope) where
  head : MixedGlueBeta.Head scope
  exact : head.native = proof

private def recoverDirect (probe : Compare) (initial : Table) : {proof : NativeCutProof scope} →
    ScopedGlueElimination.Head proof → Option (DirectChoice proof)
  | _, .checked formed base part valid selected => do
    let matchPart ← equalForm probe initial part.formation formed.part
    have partSelected : part.formation = formed.part := eq_of_heq (ExpectedType.mk.inj matchPart.down).2
    let actual : MixedGlueBeta.Head scope :=
      ⟨formed, ⟨_, base.quoteDecorated, (congrArg NativeJudgement.formation base.quoteDecorated_read).trans selected⟩,
        ⟨_, part.quoteDecorated, (congrArg NativeJudgement.formation part.quoteDecorated_read).trans partSelected⟩, valid⟩
    return ⟨actual, by
      exact (congrArg (fun whole => glueRedex formed whole part.quoteDecorated.read valid)
        base.quoteDecorated_read).trans
        (congrArg (fun localPart => glueRedex formed base localPart valid) part.quoteDecorated_read)⟩

private def introducedBase : {B : Small c} → {b : Section B} →
    NativeJudgement true scope b → Option (NativeCutProof scope)
  | _, _, .glue _ base _ _ => some (pack base)
  | _, _, _ => none

private def eliminatedBase : {B : Small c} → {b : Section B} →
    NativeJudgement true scope b → Option (NativeCutProof scope)
  | _, _, .unglue _ operand => introducedBase operand
  | _, _, _ => none

private theorem whole_congr_along {formed other : DependentGlue.Formation c}
    (annotation : formed = other) {first : Section formed.type} {next : Section other.type}
    {head : NativeJudgement true scope first} {body : NativeJudgement true scope next}
    (same : pack head = pack body) : pack (.unglue formed head) = pack (.unglue other body) := by
  cases annotation
  exact whole_congr formed same

private def rebuildLiteral (formed : DependentGlue.Formation c)
    {member exposed : Section formed.type} {operand : NativeJudgement true scope member}
    {directOperand : NativeJudgement true scope exposed}
    (cancel : CancelRoundtrip (pack operand) (pack directOperand))
    (direct : DirectChoice (pack (.unglue formed directOperand))) (data : Envelope c)
    (original : envelope operand = some data)
    (rebuilt : (⟨direct.head.formed.type, direct.head.formed.tree⟩ : ExpectedType c) = rebuiltGoal data.prior)
    (actual : data.forward = .pull (rebuildIso rebuilt).forward.value) :
    {head : RebuiltGlueBeta.Head scope // head.native = pack (.unglue formed operand) ∧ head.direct = direct.head} := by
  let head : RebuiltGlueBeta.Head scope := ⟨direct.head, data.prior, rebuilt⟩
  have source : head.direct.native = pack (.unglue formed directOperand) := direct.exact
  have annotation : head.direct.formed = formed := Option.some.inj (congrArg (fun p : NativeCutProof scope => outerGlue p.proof) source)
  have body : pack head.introduction.term.read.allowCuts = pack directOperand :=
    Option.some.inj (congrArg (fun p : NativeCutProof scope => innerGlue p.proof) source)
  have description : envelope (pack operand).proof = some ⟨head.prior, .pull (rebuildIso head.rebuilt).forward.value⟩ := by
    change envelope operand = some ⟨data.prior, .pull (rebuildIso rebuilt).forward.value⟩
    rw [original, ← actual]
  have wrappers := same_wrappers cancel head.prior.form (rebuildIso head.rebuilt) head.introduction.term.read.allowCuts
    description body.symm
  have checked : head.direct.formed.tree = head.introduction.term.read.allowCuts.formation := rfl
  rw [← checked] at wrappers
  exact ⟨head, (whole_congr_along annotation.symm wrappers).symm, rfl⟩

private structure Canonical (proof : NativeCutProof scope) (data : Envelope c) where
  direct : DirectChoice proof
  rebuilt : (⟨direct.head.formed.type, direct.head.formed.tree⟩ : ExpectedType c) = rebuiltGoal data.prior
  forward : data.forward = .pull (rebuildIso rebuilt).forward.value

private def recognize (probe : Compare) (initial : Table) (data : Envelope c)
    (proof : NativeCutProof scope) : Option (Canonical proof data) := do
  let exposed ← exposeGlue probe initial proof
  let direct ← recoverDirect probe initial exposed
  let exactFormation ← equalForm probe initial direct.head.formed.tree (rebuiltGoal data.prior).form
  let exactMap ← equalPayload probe data.forward (.pull (rebuildIso exactFormation.down).forward.value)
  return ⟨direct, exactFormation.down, exactMap.down⟩

private def atUnglue (probe : Compare) (initial : Table) (formed : DependentGlue.Formation c)
    {member : Section formed.type} (operand : NativeJudgement true scope member) :
    Option (Choice (pack (.unglue formed operand))) := do
  let recorded ← (envelope operand).attach
  let inverse ← match DefinitiveSourceConversions.inverseAt probe initial operand with
    | some (.found selected) => some selected
    | _ => none
  let accepted ← recognize probe initial recorded.val (pack (.unglue formed inverse.val))
  let recovered := rebuildLiteral formed inverse.property accepted.direct recorded.val recorded.property
    accepted.rebuilt accepted.forward
  return recovered.property.1 ▸ compiled (.raw recovered.val)

/-- Recognize the exact compiler-canonical rebuilt Glue root from an
    actual native elimination. Unavailable finite comparisons leave
    this family pending. -/
def select (probe : Compare) (initial : Table) :
    {A : Small c} → {a : Section A} →
    (proof : NativeJudgement true scope a) → Option (Choice (pack proof))
  | _, _, .unglue formed operand => atUnglue probe initial formed operand
  | _, _, _ => none

section Complete

open GeneratedFormation.SourceRegistration (buildProof headFields_listed)

private theorem exposeGlue_recovers (probe : Compare) (initial : Table) (formed : DependentGlue.Formation c)
    {whole : Section formed.input.base} {side : Section formed.input.part}
    (base : NativeJudgement false scope whole) (part : NativeJudgement false (.face scope formed.input.face) side)
    (fits : DependentGlue.Compatible formed.input whole side) (chosen : base.formation = formed.base)
    (ready : (buildProof probe initial (glueRedex formed base part fits)).isSome = true) :
    exposeGlue probe initial (glueRedex formed base part fits) = some (.checked formed base part fits chosen) := by
  obtain ⟨registered, found⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨certificate⟩ := registered.certificate formed.tree
    (fun item needed => headFields_listed (glueRedex formed base part fits) needed)
  simp only [exposeGlue, found]
  exact ScopedGlueElimination.expose_checked registered.registry.resolve formed base part fits chosen
    registered.registry.complete certificate

private abbrev body (head : RebuiltGlueBeta.Head scope) := head.introduction.term.read.allowCuts

private abbrev wrapped (head : RebuiltGlueBeta.Head scope) :=
  roundtripProof (rebuildIso head.rebuilt) head.prior.form head.direct.formed.tree (body head)

private abbrev envelopeFor (head : RebuiltGlueBeta.Head scope) : Envelope c :=
  ⟨head.prior, .pull (rebuildIso head.rebuilt).forward.value⟩

private theorem recognize_canonical (probe : Compare) (initial : Table) (head : RebuiltGlueBeta.Head scope)
    (directReady : (buildProof probe initial head.direct.native).isSome = true)
    (localReady : (build probe initial (GeneratedFormation.Inventory.fields head.direct.part.term.read.formation ++
      GeneratedFormation.Inventory.fields head.direct.formed.part)).isSome = true)
    (typeReady : (build probe initial (GeneratedFormation.Inventory.fields head.direct.formed.tree ++
      GeneratedFormation.Inventory.fields (rebuiltGoal head.prior).form)).isSome = true)
    (mapReady : (compare probe (envelopeFor head).forward (envelopeFor head).forward).isSome = true) :
    (recognize probe initial (envelopeFor head) head.direct.native).isSome = true := by
  have chosen := exposeGlue_recovers probe initial head.direct.formed head.direct.whole.term.read
    head.direct.part.term.read head.direct.fits head.direct.whole.formation directReady
  have part := equalForm_complete probe initial head.direct.part.term.read.formation head.direct.formed.part
    (congrArg (ExpectedType.mk _) head.direct.part.formation) localReady
  have formation := equalForm_complete probe initial head.direct.formed.tree (rebuiltGoal head.prior).form
    head.rebuilt typeReady
  have canonicalMap := equalPayload_complete probe (envelopeFor head).forward (envelopeFor head).forward rfl mapReady
  simp only [recognize, MixedGlueBeta.Head.native] at *
  rw [chosen]
  simp only [Option.bind_eq_bind, Option.bind_some, recoverDirect, part, Option.pure_def]
  rw [formation]
  simp only [Option.bind_some]
  rw [canonicalMap]
  rfl

private def erased : {B : Small c} → {value : Section B} → NativeJudgement true scope value → Option (NativeCutProof scope)
  | _, _, .convert _ _ (.convert _ _ child) => some (pack child)
  | _, _, _ => none

private theorem exact_erased {first next : NativeCutProof scope} (move : CancelRoundtrip first next) :
    erased first.proof = some next := by
  cases move
  rfl

private theorem pack_cast {B : Small c} {first next : Section B} (same : first = next)
    (proof : NativeJudgement true scope first) : pack (same ▸ proof : NativeJudgement true scope next) = pack proof := by
  cases same
  rfl

/-- For an actual compiler-canonical head, successful finite inventories
    at the inverse pair, restored Glue rule, and chosen local/rebuilt
    formations suffice. The only new map query is the exact forward map. -/
theorem select_canonical (probe : Compare) (initial : Table) (head : RebuiltGlueBeta.Head scope)
    (conversionReady : (buildProof probe initial (pack (roundtripProof (rebuildIso head.rebuilt)
      head.prior.form head.direct.formed.tree head.introduction.term.read.allowCuts))).isSome = true)
    (directReady : (buildProof probe initial head.direct.native).isSome = true)
    (localReady : (build probe initial (GeneratedFormation.Inventory.fields head.direct.part.term.read.formation ++
      GeneratedFormation.Inventory.fields head.direct.formed.part)).isSome = true)
    (typeReady : (build probe initial (GeneratedFormation.Inventory.fields head.direct.formed.tree ++
      GeneratedFormation.Inventory.fields (rebuiltGoal head.prior).form)).isSome = true)
    (mapReady : (compare probe (.pull (rebuildIso head.rebuilt).forward.value)
      (.pull (rebuildIso head.rebuilt).forward.value)).isSome = true) :
    ∃ chosen, select probe initial head.native.proof = some chosen ∧ chosen.target = head.direct.baseProof := by
  let restored := (PathGlueRetag.roundtrip_member (rebuildIso head.rebuilt) head.introduction.member).symm ▸ body head
  have restores : pack restored = pack (body head) := pack_cast _ (body head)
  have cancel : Integrated.conversions.moves (wrapped head) restored := by
    change CancelRoundtrip (pack (wrapped head)) (pack restored)
    rw [restores]
    exact .cancel (rebuildIso head.rebuilt) head.prior.form head.direct.formed.tree (body head) rfl
  obtain ⟨⟨selected, selectedStep⟩, read⟩ :=
    (DefinitiveSourceConversions.inverse_found_iff probe initial (wrapped head) rfl conversionReady).mpr
      ⟨restored, cancel⟩
  have packed : pack selected = pack restored := Option.some.inj
    ((exact_erased (first := pack (wrapped head)) (next := pack selected) selectedStep).symm.trans
      (exact_erased (first := pack (wrapped head)) (next := pack restored) cancel))
  have same : selected = restored := eq_of_heq (NativeCutProof.mk.inj packed).2.2
  subst selected
  have directReached : pack (.unglue head.direct.formed restored) = head.direct.native :=
    whole_congr head.direct.formed restores
  have ready : (recognize probe initial (envelopeFor head) (pack (.unglue head.direct.formed restored))).isSome = true := by
    rw [directReached]
    exact recognize_canonical probe initial head directReady localReady typeReady mapReady
  obtain ⟨chosen, available⟩ := Option.isSome_iff_exists.mp ready
  have exactBase : chosen.direct.head.baseProof = head.direct.baseProof :=
    Option.some.inj (congrArg (fun proof : NativeCutProof scope => eliminatedBase proof.proof)
      (chosen.direct.exact.trans directReached))
  change ∃ found, atUnglue probe initial head.direct.formed (wrapped head) = some found ∧ found.target = head.direct.baseProof
  have observed : envelope (wrapped head) = some (envelopeFor head) := rfl
  simp only [atUnglue, Option.attach_eq_some _ ⟨envelopeFor head, observed⟩,
    Option.bind_eq_bind, Option.bind_some, read, available, Option.pure_def]
  refine ⟨_, rfl, ?_⟩
  let final := rebuildLiteral head.direct.formed selectedStep chosen.direct
    (envelopeFor head) observed chosen.rebuilt chosen.forward
  change (final.property.1 ▸ compiled (.raw final.val) :
    Choice (pack (.unglue head.direct.formed (wrapped head)))).target = head.direct.baseProof
  exact (choice_transport final.property.1 (compiled (.raw final.val))).trans
    ((congrArg MixedGlueBeta.Head.baseProof final.property.2).trans exactBase)

end Complete

/-- Prefer earlier answers at the reached proof. The new consultation
    only offers a certified positive rebuilt Glue root. -/
def withNativeRebuiltGlue (probe : Compare) (initial : Table) (checks : LocalChecks) : LocalChecks :=
  {checks with rebuiltGlue := fun proof eligible => (checks.rebuiltGlue proof eligible).orElse fun _ =>
    (select probe initial proof).map fun hit => .found hit.answer.val}

theorem withNativeRebuiltGlue_preserves (probe : Compare) (initial : Table) (checks : LocalChecks)
    (proof : NativeJudgement true scope a) (eligible : Integrated.Partial.mixedGlueHead proof = true)
    {answer : Inspection Integrated.rebuiltGlueRoots.moves proof}
    (known : checks.rebuiltGlue proof eligible = some answer) :
    (withNativeRebuiltGlue probe initial checks).rebuiltGlue proof eligible = some answer := by
  simp only [withNativeRebuiltGlue, known, Option.orElse_some]

theorem withNativeRebuiltGlue_found (probe : Compare) (initial : Table) (checks : LocalChecks)
    (proof : NativeJudgement true scope a) (eligible : Integrated.Partial.mixedGlueHead proof = true)
    (missing : checks.rebuiltGlue proof eligible = none) {hit : Choice (pack proof)}
    (found : select probe initial proof = some hit) :
    (withNativeRebuiltGlue probe initial checks).rebuiltGlue proof eligible = some (.found hit.answer.val) := by
  simp only [withNativeRebuiltGlue, missing, found, Option.orElse_none, Option.map_some]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveRebuiltGlueInspection
