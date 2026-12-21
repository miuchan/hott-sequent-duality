import CubicalNativeDefinitiveSourceConversions
import CubicalNativeRebuiltRootExclusion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveRebuiltPiInspection

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Certificate Payload certify certify_complete)
open GeneratedFormation.SourceRegistration (Compare Table Registered buildProof proofFields siteFields headFields_listed)
open ResidualReceiptCatalogue (ScopedProof)
open NativeCutProof (Compatible OrdinaryBeta ordinaryPackedRoots lambdaCut)
open NativeCutProof.NatNormalization
open Integrated.ConversionDecision (ProbeLookup inversePair)
open NativeJudgement.StepSearch (Inspection OptionalQuery)
open PathGlueRetag (CancelRoundtrip roundtripPacked roundtripProof inverse)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
variable {names : Names} (forms : Resolver names) (probes : ProbeLookup)

abbrev noProbes : ProbeLookup := fun _ _ => none

/-- Keep the actual contextual cancellation, the exposed application
    and its ordinary typed beta rule. -/
structure Reply (source : NativeCutProof scope) where
  exposed : NativeCutProof scope
  reduct : NativeCutProof scope
  cancellation : Compatible roundtripPacked.align source exposed
  beta : OrdinaryBeta exposed reduct
  selected : RebuiltPiApplication.applicationHead source = true

def Reply.replay {source : NativeCutProof scope} (reply : Reply source) : RebuiltPiApplication.Replay scope :=
  ⟨source, reply.exposed, reply.reduct, reply.cancellation,
    ordinaryPackedRoots.compatible reply.beta reply.beta.preserves_inferredMember, reply.selected⟩

theorem Reply.root {source : NativeCutProof scope} (reply : Reply source) :
    RebuiltPiApplication.Root source reply.reduct :=
  .compiled reply.replay

theorem Reply.reads {source : NativeCutProof scope} (reply : Reply source) :
    reply.reduct.inferredMember = source.inferredMember :=
  reply.root.reads.symm

private def foundInverse (proof : NativeJudgement true scope a) :
    Option {next // Integrated.conversions.moves proof next} :=
  (inversePair forms probes proof).bind fun
  | .found move => some move
  | .absent _ => none

private def lambdaChoice {before : NativeJudgement true scope a} :
    FormationCertificates.OrdinaryHead before → Option (AutomaticOrdinaryCuts.Receipt (pack before))
  | .lambda (domain := domain) (arg := argument) head selected body operand => do
    let actual ← certify forms body.formation
    let expected ← certify forms selected
    match actual.decideFormation expected with
    | isFalse _ => none
    | isTrue same => some (by
      subst selected
      let code := MixedSubstitution.Code.factor (.term scope domain) argument.member
      exact ⟨lambdaCut body code, .lambda head body operand code⟩)
  | _ => none

/-- Use the ordinary native exposure, retaining the literal factor of
    the argument map selected by its typed lambda branch. -/
def readLambdaReceipt (source : NativeCutProof scope) : Option (AutomaticOrdinaryCuts.Receipt source) :=
  (AutomaticOrdinary.expose forms source.proof).bind (lambdaChoice forms)

private def finish {source exposed : NativeCutProof scope}
    (cancellation : Compatible roundtripPacked.align source exposed) : Option (Reply source) :=
  if shape : RebuiltPiApplication.applicationHead source = true then
    (readLambdaReceipt forms exposed).map fun receipt =>
      ⟨exposed, receipt.target, cancellation, receipt.beta, shape⟩
  else none

section Application

variable {domain : Small c} {family : Small domain.family.total}
  {function : Section (domain.pi family)} {argument : Section domain}
  (selected : Derivation _ family) (fn : NativeJudgement true scope function)
  (arg : NativeJudgement true scope argument)

def readFunction : Option (Reply (pack (.apply selected fn arg))) := do
  let move ← foundInverse forms probes fn
  finish forms (.atProof (.applyFn selected arg (.root move.property)))

def readArgument : Option (Reply (pack (.apply selected fn arg))) := do
  let move ← foundInverse forms probes arg
  finish forms (.atProof (.applyArg selected fn (.root move.property)))

end Application

/-- Read the real inverse pair in the function, then try the argument.
    Neither missing an inverse nor an incomplete ordinary lookup is a
    negative judgment for the whole rebuilt family. -/
def readAt (proof : NativeJudgement true scope a) : Option (Reply (pack proof)) :=
  match proof with
  | .apply selected fn arg =>
    (readFunction forms probes selected fn arg).orElse fun _ => readArgument forms probes selected fn arg
  | _ => none

/-- The registration is built from the reached proof, including the
    original conversion maps and the checked formation of its body. -/
def read (probe : Compare) (initial : Table) (proof : NativeJudgement true scope a) :
    Option (Reply (pack proof)) :=
  (buildProof probe initial (pack proof)).bind fun registered =>
    readAt registered.registry.resolve noProbes proof

private def align {proof : NativeJudgement true scope a} {target : NativeCutProof scope}
    (root : RebuiltPiApplication.Root (pack proof) target) :
    {next : {native // Integrated.rebuiltPiRoots.moves proof native} // pack next.val = target} := by
  obtain ⟨type, member, reduct⟩ := target
  have same := InferredMember.mk.inj root.reads
  have typeEq : A = type := same.1
  subst type
  have memberEq : a = member := eq_of_heq same.2.1
  subst member
  exact ⟨⟨reduct, root⟩, rfl⟩

/-- Positive answers for the actual rebuilt Π family. Unavailable
    reflection leaves the adapter pending. -/
def inspect (probe : Compare) (initial : Table) : OptionalQuery Integrated.rebuiltPiRoots :=
  fun proof => (read probe initial proof).map fun reply => .found (align reply.root).val

theorem inspect_exact (probe : Compare) (initial : Table) (proof : NativeJudgement true scope a)
    {reply : Reply (pack proof)} (selected : read probe initial proof = some reply) :
    ∃ found, inspect probe initial proof = some (.found found) ∧ pack found.val = reply.reduct :=
  ⟨(align reply.root).val, by simp only [inspect, selected, Option.map_some], (align reply.root).property⟩

private def readRoundtripBody (proof : NativeJudgement true scope a) : Option (NativeCutProof scope) :=
  match proof with
  | .convert _ _ (.convert _ _ body) => some (pack body)
  | _ => none

private theorem readRoundtripBody_exact {first target : NativeCutProof scope}
    (step : CancelRoundtrip first target) :
    readRoundtripBody first.proof = some target := by
  cases step
  rfl

theorem cancellation_target_unique {source first next : NativeCutProof scope}
    (left : CancelRoundtrip source first) (right : CancelRoundtrip source next) : first = next :=
  Option.some.inj ((readRoundtripBody_exact left).symm.trans (readRoundtripBody_exact right))

set_option allowUnsafeReducibility true in
attribute [local reducible] pack

section Inventory

variable {domain : Small c} {family : Small domain.family.total}

private theorem apply_fields {function : Section (domain.pi family)} {argument : Section domain}
    (selected : Derivation _ family) (fn : NativeJudgement true scope function) (arg : NativeJudgement true scope argument) :
    proofFields (pack (.apply selected fn arg)) =
      siteFields (ScopedProof.ofProof (pack (.apply selected fn arg))) ++
        (proofFields (pack fn) ++ proofFields (pack arg)) := by
  unfold proofFields
  rw [AdaptiveResidualDecisions.premises.eq_def]
  simp only [List.flatMap_cons, List.flatMap_append]

private theorem apply_function_fields {function : Section (domain.pi family)} {argument : Section domain}
    (selected : Derivation _ family) (fn : NativeJudgement true scope function) (arg : NativeJudgement true scope argument) :
    proofFields (pack fn) ⊆ proofFields (pack (.apply selected fn arg)) := by
  rw [apply_fields]
  exact (List.subset_append_left _ _).trans (List.subset_append_right _ _)

private theorem apply_argument_fields {function : Section (domain.pi family)} {argument : Section domain}
    (selected : Derivation _ family) (fn : NativeJudgement true scope function) (arg : NativeJudgement true scope argument) :
    proofFields (pack arg) ⊆ proofFields (pack (.apply selected fn arg)) := by
  rw [apply_fields]
  exact (List.subset_append_right _ _).trans (List.subset_append_right _ _)

private theorem own_fields (proof : NativeJudgement true scope a) {item : Payload}
    (needed : item ∈ GeneratedFormation.Inventory.fields proof.formation) : item ∈ proofFields (pack proof) := by
  apply GeneratedFormation.SourceRegistration.siteFields_listed (pack proof) (site := ScopedProof.ofProof (pack proof))
  · rw [AdaptiveResidualDecisions.premises.eq_def]
    exact List.mem_cons_self
  · exact List.mem_append_left _ needed

private theorem allowCuts_formation (proof : NativeJudgement false scope a) :
    proof.allowCuts.formation = proof.formation := by
  rw [← proof.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

/-- The actual ordinary reader on a certified λ selects the literal
    canonical cut code, not just some β result of the right type. -/
theorem lambda_receipt_exact (complete : forms.Complete) (head : Derivation c domain)
    (selected : Derivation _ family) {value : Section family} {argument : Section domain}
    (body : NativeJudgement false (.term scope domain) value) (operand : NativeJudgement false scope argument)
    (domainNamed : Certificate names head) (selectedNamed : Certificate names selected)
    (domainExact : operand.formation = head) (selectedExact : body.formation = selected) :
    ∃ receipt, readLambdaReceipt forms
        (pack (.apply selected (.lambda head body.allowCuts) operand.allowCuts)) = some receipt ∧
      receipt.target = lambdaCut body (MixedSubstitution.Code.factor (.term scope domain) argument.member) := by
  have exposed := AutomaticOrdinary.lambda_replays forms head selected body operand complete
    domainNamed selectedNamed domainExact selectedExact
  subst selected
  let literal := lambdaCut body (MixedSubstitution.Code.factor (.term scope domain) argument.member)
  let certified : AutomaticOrdinaryCuts.Receipt (pack (.apply body.formation (.lambda head body.allowCuts) operand.allowCuts)) :=
    ⟨literal, .lambda head body operand (MixedSubstitution.Code.factor (.term scope domain) argument.member)⟩
  unfold readLambdaReceipt
  rw [exposed, Option.bind_some]
  obtain ⟨name, found⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete selectedNamed)
  simp only [lambdaChoice, found, Option.bind_eq_bind, Option.bind_some]
  split
  · rename_i refused _
    exact (refused rfl).elim
  · exact ⟨certified, rfl, rfl⟩

end Inventory

section Canonical

variable (head : RebuiltPiApplication.Head scope)

private abbrev ordinaryFunction : NativeJudgement true scope (DependentPiSigma.lambda head.inside.member) :=
  head.introduction.term.read.allowCuts

private abbrev wrappedFunction :=
  roundtripProof (PathGlueRetag.rebuildIso head.rebuilt) head.prior.form
    (.pi head.domainForm head.familyForm) (ordinaryFunction head)

private theorem native_exact :
    head.native = pack (.apply head.familyForm (wrappedFunction head) head.argument.term.read.allowCuts) :=
  rfl

private theorem restored_function : CancelRoundtrip (pack (wrappedFunction head)) (pack (ordinaryFunction head)) :=
  .cancel (PathGlueRetag.rebuildIso head.rebuilt) head.prior.form (.pi head.domainForm head.familyForm) _
    ((allowCuts_formation head.introduction.term.read).trans head.introduction.formation).symm

private def alignCancel {proof : NativeJudgement true scope a} {target : NativeCutProof scope}
    (step : CancelRoundtrip (pack proof) target) : {next // Integrated.conversions.moves proof next} := by
  obtain ⟨type, member, next⟩ := target
  have same := InferredMember.mk.inj step.reads
  have typeEq : A = type := same.1
  subst type
  have memberEq : a = member := eq_of_heq same.2.1
  subst member
  exact ⟨next, step⟩

private theorem readReceipt_transport (resolver : Resolver names) {first next out : NativeCutProof scope}
    (same : first = next)
    (known : ∃ got, readLambdaReceipt resolver next = some got ∧ got.target = out) :
    ∃ got, readLambdaReceipt resolver first = some got ∧ got.target = out := by
  cases same
  exact known

private theorem same_application {left right : Section (head.domain.pi head.family)}
    {fn : NativeJudgement true scope left} {next : NativeJudgement true scope right}
    (same : pack fn = pack next) :
    pack (.apply head.familyForm fn head.argument.term.read.allowCuts) =
      pack (.apply head.familyForm next head.argument.term.read.allowCuts) := by
  have parts := NativeCutProof.mk.inj same
  have sameValue : left = right := eq_of_heq parts.2.1
  subst right
  have sameProof : fn = next := eq_of_heq parts.2.2
  subst next
  rfl

/-- The fresh inventory of the actual original application suffices
    both to cancel its wrapped function and to check the actual
    restored λ and argument at the selected dependent type. -/
theorem readAt_checked {probe : Compare} {initial : Table}
    (registered : Registered probe initial (proofFields head.native)) :
    ∃ result, readAt registered.registry.resolve noProbes head.native.proof = some result ∧
      result.exposed = head.exposed ∧ result.reduct = head.reduct := by
  let resolver := registered.registry.resolve
  let complete := registered.registry.complete
  have included : proofFields (pack (wrappedFunction head)) ⊆ proofFields head.native := by
    rw [native_exact head]
    exact apply_function_fields _ _ _
  have ready : (inversePair resolver noProbes (wrappedFunction head)).isSome = true :=
    SourceConversionStack.inverse_from_inventory registered
      (.pi head.domainForm head.familyForm) (PathGlueRetag.inverse (PathGlueRetag.rebuildIso head.rebuilt))
      head.prior.form (PathGlueRetag.rebuildIso head.rebuilt) (ordinaryFunction head) included
  obtain ⟨checked, found⟩ := Option.isSome_iff_exists.mp ready
  cases checked with
  | absent denied =>
    let positive := alignCancel (restored_function head)
    exact (denied positive.val positive.property).elim
  | found move =>
    have inverseRead : foundInverse resolver noProbes (wrappedFunction head) = some move := by
      unfold foundInverse
      rw [found]
      rfl
    have restored : pack move.val = pack (ordinaryFunction head) :=
      cancellation_target_unique move.property (restored_function head)
    have exposed : pack (.apply head.familyForm move.val head.argument.term.read.allowCuts) = head.exposed :=
      same_application head restored
    have argIncluded : proofFields (pack head.argument.term.read.allowCuts) ⊆ proofFields head.native := by
      rw [native_exact head]
      exact apply_argument_fields _ _ _
    obtain ⟨domainNamed⟩ := registered.certificate head.domainForm (fun item needed => argIncluded
      (own_fields head.argument.term.read.allowCuts (by
        rwa [allowCuts_formation, head.argument.formation])))
    obtain ⟨familyNamed⟩ := registered.certificate head.familyForm (fun item needed => by
      rw [native_exact head]
      exact headFields_listed _ (List.mem_cons_of_mem _ needed))
    obtain ⟨receipt, receiptRead, resultRead⟩ :=
      lambda_receipt_exact resolver complete head.domainForm head.familyForm head.inside.term.read
        head.argument.term.read domainNamed familyNamed head.argument.formation head.inside.formation
    have readExposed : readLambdaReceipt resolver head.exposed = some receipt := receiptRead
    have changed : ∃ translated, readLambdaReceipt resolver
        (pack (.apply head.familyForm move.val head.argument.term.read.allowCuts)) = some translated ∧
        translated.target = head.reduct :=
      readReceipt_transport resolver exposed ⟨receipt, readExposed, resultRead⟩
    obtain ⟨translated, translatedRead, target⟩ := changed
    have gate : RebuiltPiApplication.applicationHead
        (pack (.apply head.familyForm (wrappedFunction head) head.argument.term.read.allowCuts)) = true := rfl
    change ∃ reply, readAt resolver noProbes
      (.apply head.familyForm (wrappedFunction head) head.argument.term.read.allowCuts) = some reply ∧
      reply.exposed = head.exposed ∧ reply.reduct = head.reduct
    simp only [readAt, readFunction, inverseRead, Option.bind_eq_bind, Option.bind_some, finish, dite_eq_left gate,
      translatedRead, Option.map_some, Option.orElse_some]
    exact ⟨_, rfl, exposed, target⟩

theorem read_checked (probe : Compare) (initial : Table)
    (ready : (buildProof probe initial head.native).isSome = true) :
    ∃ result, read probe initial head.native.proof = some result ∧
      result.exposed = head.exposed ∧ result.reduct = head.reduct := by
  obtain ⟨registered, found⟩ := Option.isSome_iff_exists.mp ready
  change buildProof probe initial (pack head.native.proof) = some registered at found
  simpa only [read, found, Option.bind_some] using readAt_checked head registered

end Canonical

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveRebuiltPiInspection
