import CubicalNativeCertifiedCompletion
import CubicalLexicalDirectWrittenCompletion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)
open NativeCutProof (CompletedStep completed ofReading)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}

/-- Read only the label of a bare written primitive. This is a
syntactic invariant, independent of the host's semantic name lookup. -/
def bareName : CutSource s decls → Option Nat
  | .name label => some label
  | _ => none

theorem ScriptEquivalent.bareName_eq {first next : CutSource s decls} (same : ScriptEquivalent first next) :
    first.bareName = next.bareName := by
  induction same
  case refl => rfl
  case symm ih => exact ih.symm
  case trans left right => exact left.trans right
  all_goals rfl

def scriptClassBareName : ScriptClass s decls → Option Nat :=
  Quotient.lift bareName (fun _ _ recoded => recoded.bareName_eq)

def DoesNotOfferConversions (host : Host) : Prop :=
  ∀ {ctx : Presheaf.{0}} {A B : Small ctx} (first : Derivation ctx A) (next : Derivation ctx B),
    host.lexical.conversions.query first next = none

/-- If the original checker offers no conversions, even the sole
principal rule that can return an arbitrary bare operand, the checked
identity case of unglue, cannot occur. -/
theorem PrincipalRoot.bareName_eq {host : Host} (declines : DoesNotOfferConversions host)
    {first next : CutSource s decls} (move : PrincipalRoot host first next) :
    first.bareName = next.bareName := by
  cases move
  case unglueIdentity offered _ _ _ =>
    rw [declines] at offered
    cases offered
  all_goals rfl

theorem PrincipalStep.bareName_eq {host : Host} (declines : DoesNotOfferConversions host)
    {first next : CutSource s decls} (move : PrincipalStep host first next) :
    first.bareName = next.bareName := by
  cases move
  case root edge => exact PrincipalRoot.bareName_eq declines edge
  all_goals rfl

private theorem writtenConversion_preserves_bareName {rule : RootRelation}
    (invariant : ∀ {first next : CutSource s decls}, ContextStep rule first next → first.bareName = next.bareName)
    {first next : ScriptClass s decls} (path : ScriptClassConversion rule first next) :
    scriptClassBareName first = scriptClassBareName next := by
  have unchanged {before after : ScriptClass s decls} (edge : QuotientScriptStep rule before after) :
      scriptClassBareName before = scriptClassBareName after := by
    obtain ⟨_, _, actual, rfl, rfl⟩ := edge
    exact invariant actual
  induction path with
  | refl => rfl
  | more edge _ tail => exact (edge.elim unchanged (fun reversed => (unchanged reversed).symm)).trans tail

/-- Bare labels remain distinguishable even along backward principal
steps of actual script representatives. -/
theorem principalScriptConversion_bareName_eq {host : Host} (declines : DoesNotOfferConversions host)
    {first next : ScriptClass s decls} (path : ScriptClassConversion (principalRules host) first next) :
    scriptClassBareName first = scriptClassBareName next :=
  writtenConversion_preserves_bareName (PrincipalStep.bareName_eq declines) path

private theorem identity_ascription_absent {host : Host} (declines : DoesNotOfferConversions host)
    {first next : CutSource s decls} (step : IdentityAscriptionRoot host first next) : False := by
  cases step with
  | erase formed accepted offered =>
    rw [declines] at offered
    cases offered

private theorem originalEndpointRepair_bareName_eq {host : Host} {first next : CutSource s decls}
    (step : EndpointRepairRoot host first next) : first.bareName = next.bareName := by
  cases step with
  | toEndpoint fork _ =>
    obtain ⟨_, _, endpoint⟩ := fork.endpointShape
    exact (congrArg bareName fork.betaShape).trans (congrArg bareName endpoint).symm
  | toBeta fork _ =>
    obtain ⟨_, _, endpoint⟩ := fork.endpointShape
    exact (congrArg bareName endpoint).trans (congrArg bareName fork.betaShape).symm

private theorem outerAscriptionPath_bareName_eq {host : Host} {first next : CutSource s decls}
    (path : ReductionPath (CheckedOuterAscriptionStep host) first next) : first.bareName = next.bareName := by
  induction path with
  | refl => rfl
  | more move _ rest =>
    cases move with
    | alias change =>
      cases change
      exact rest
    | annotation => exact rest

private theorem checkedRoot_bareName_eq {host : Host} (declines : DoesNotOfferConversions host)
    {first next : CutSource s decls} (move : (checkedScriptComputations host).moves first next) :
    first.bareName = next.bareName := by
  rcases move with (((((((principal | fusion) | endpoint) | frame) | identity) | bridge) | alias) | annotation)
  · exact principal.bareName_eq declines
  · cases fusion <;> rfl
  · obtain ⟨_, _, ⟨_, repair, initial⟩, changes, chosen⟩ := endpoint
    exact chosen.bareName_eq.symm.trans ((outerAscriptionPath_bareName_eq changes).symm.trans
      (initial.bareName_eq.symm.trans (originalEndpointRepair_bareName_eq repair)))
  · obtain ⟨_, repair, scripts⟩ := frame
    refine scripts.bareName_eq.symm.trans ?_
    cases repair with
    | type fusion _ =>
      cases fusion
      rfl
    | code fusion _ =>
      cases fusion
      rfl
  · exact (identity_ascription_absent declines identity).elim
  · cases bridge with
    | bridge erased _ => exact (identity_ascription_absent declines erased).elim
  · cases alias
    rfl
  · cases annotation.1 <;> rfl

theorem checkedScriptConversion_bareName_eq {host : Host} (declines : DoesNotOfferConversions host)
    {first next : ScriptClass s decls} (path : ScriptClassConversion (checkedScriptComputations host) first next) :
    scriptClassBareName first = scriptClassBareName next := by
  apply writtenConversion_preserves_bareName _ path
  intro first next move
  cases move
  case root edge => exact checkedRoot_bareName_eq declines edge
  all_goals rfl

/-- The actual written completion still distinguishes bare names
under a host that declines all written conversion queries. -/
theorem writtenCompletedJoin_bareName_eq {host : Host} (declines : DoesNotOfferConversions host)
    {first next : ScriptClass s decls}
    (joins : ReductionJoin (WrittenCompletedStep host) (completeWritten host first) (completeWritten host next)) :
    scriptClassBareName first = scriptClassBareName next :=
  checkedScriptConversion_bareName_eq declines (writtenCompleted_join_iff_writtenConversion.mp joins)

/-- A written name has no explicit cuts, so its exact native trace is
already the literal decorated proof returned by compilation. -/
theorem ExactNativeTrace.atProof_of_zeroCuts {reading : SurfaceReading s} {cuts : Nat}
    (trace : ExactNativeTrace reading cuts) (noCuts : cuts = 0) :
    trace.atProof = ofReading reading := by
  have terminal := (NativeJudgement.InnermostCut.terminal_iff trace.proof).mpr (trace.count.trans noCuts)
  have fixed := NativeJudgement.InnermostCut.eq_normal_of_terminal trace.proof terminal
  exact congrArg (NativeCutProof.mk reading.type reading.member) (fixed.trans (congrArg NativeJudgement.allowCuts trace.normal))

theorem NativeCutProof.completedJoin_preserves_inferredMember {first next : NativeCutProof s}
    (joins : ReductionJoin CompletedStep (completed first) (completed next)) :
    first.inferredMember = next.inferredMember := by
  obtain ⟨common, left, right⟩ := joins
  obtain ⟨_, rfl⟩ := Quotient.exists_rep common
  exact (completedPath_preserves_inferredMember left).trans (completedPath_preserves_inferredMember right).symm

namespace NamedReflection

open PresheafNat (terminal fibrantNat)

private abbrev naturalAt (c : Presheaf.{0}) : Small c :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def numeral {c : Presheaf.{0}} (label : Nat) : Section (naturalAt c) :=
  ⟨⟨fun point => ⟨point, label⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

def numeralRead (s : Telescope c n) (label : Nat) : SurfaceReading s :=
  .ofDecorated (.given (.given (naturalAt c)) (numeral label))

private def decoratedNumeral (s : Telescope c n) (label : Nat) : SurfaceReading s :=
  .ofDecorated (.convert (.given (naturalAt c)) (FibrantIso.identity (naturalAt c)) (numeralRead s label).term)

private def onlyNames
    (lookup : ∀ {c : Presheaf.{0}} {n : Nat} (s : Telescope c n), Nat → Option (SurfaceReading s)) : Host where
  lexical := {
    conversions := ⟨fun _ _ => none⟩
    typeName _ _ := none
    termName := lookup
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

/-- Every available bare written name denotes its numeric label. -/
def separatingHost : Host :=
  onlyNames (fun scope label => some (numeralRead scope label))

theorem numeralAccepted (label : Nat) :
    Derives separatingHost (.name label : CutSource s decls) (numeralRead s label) :=
  .name rfl

/-- At any actual cube, the native completed join reflects the
original principal/script conversion on this checked name fibre. -/
theorem completedNumeralNames_iff_written (point : c.At d) (first next : Nat) :
    ReductionJoin CompletedStep (completed (ofReading (numeralRead s first))) (completed (ofReading (numeralRead s next))) ↔
      ScriptClassConversion (principalRules separatingHost)
        (scriptClass (.name first : CutSource s decls)) (scriptClass (.name next : CutSource s decls)) := by
  constructor
  · intro joined
    have observed := NativeCutProof.completedJoin_preserves_inferredMember joined
    rw [NativeCutProof.ofReading_inferred_exact, NativeCutProof.ofReading_inferred_exact] at observed
    have memberEq : numeral (c := c) first = numeral (c := c) next :=
      eq_of_heq (InferredMember.mk.inj observed).2.1
    have same : first = next :=
      congrArg (fun member : Section (naturalAt c) => (member.member.apply point).2) memberEq
    subst next
    exact .refl _
  · intro written
    have label := principalScriptConversion_bareName_eq (host := separatingHost) (fun _ _ => rfl) written
    change some first = some next at label
    have same := Option.some.inj label
    subst next
    exact .refl _ _

/-- The separated numeric fibre is also reflected into the completed
written quotient, whose equations include the checked repairs. -/
theorem completedNumeralNames_iff_writtenCompleted (point : c.At d) (first next : Nat) :
    ReductionJoin CompletedStep (completed (ofReading (numeralRead s first))) (completed (ofReading (numeralRead s next))) ↔
      ReductionJoin (WrittenCompletedStep separatingHost)
        (completeWritten separatingHost (scriptClass (.name first : CutSource s decls)))
        (completeWritten separatingHost (scriptClass (.name next : CutSource s decls))) := by
  constructor
  · intro native
    have written := (completedNumeralNames_iff_written (decls := decls) point first next).mp native
    have label := principalScriptConversion_bareName_eq (host := separatingHost) (fun _ _ => rfl) written
    change some first = some next at label
    have equal := Option.some.inj label
    subst next
    exact .refl _ _
  · intro written
    have label := writtenCompletedJoin_bareName_eq (host := separatingHost) (fun _ _ => rfl) written
    change some first = some next at label
    have equal := Option.some.inj label
    subst next
    exact .refl _ _

/-- The two accepted written names are distinct. Their compiled proof
payloads also differ, by the explicit certified identity node carried
in the second name's presentation. -/
def identityPayloadHost : Host :=
  onlyNames (fun scope label =>
    if label = 0 then some (numeralRead scope 7)
    else if label = 1 then some (decoratedNumeral scope 7) else none)

theorem identityPayload_zero :
    Derives identityPayloadHost (.name 0 : CutSource s decls) (numeralRead s 7) :=
  .name rfl

theorem identityPayload_one :
    Derives identityPayloadHost (.name 1 : CutSource s decls) (decoratedNumeral s 7) :=
  .name rfl

theorem identityPayload_computedPath (position : BoundSides.Dimension s.dimensionCount) :
    PrincipalRoot identityPayloadHost (.pathApply (.pathAbstract (.name 0 : CutSource s.dimension decls.dimensionExtension)) position)
      (.cut (Lexical.SubstitutionContext.singleDimension decls position) (.name 0)) :=
  .path identityPayload_zero position

private def surfaceConversionCount : ParameterSurface s → Nat
  | .original _ => 0
  | .decorated term => term.read.allowCuts.conversionCount

/-- Literal compiler output equality is not the obstruction here.
The two accepted outputs are different proofs, and native identity
erasure makes them join. Their original written script classes have
no principal conversion, in any mixed telescope. -/
theorem completedNameJoin_not_writtenConversion (scope : Telescope c n)
    (declarations : VariableDeclarations scope) :
    (compile identityPayloadHost (.name 0 : CutSource scope declarations) ≠
      compile identityPayloadHost (.name 1 : CutSource scope declarations)) ∧
    ReductionJoin CompletedStep (completed (ofReading (numeralRead scope 7)))
      (completed (ofReading (decoratedNumeral scope 7))) ∧
    ¬ ScriptClassConversion (principalRules identityPayloadHost)
      (scriptClass (.name 0 : CutSource scope declarations)) (scriptClass (.name 1 : CutSource scope declarations)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro same
    have marker := congrArg (Option.map surfaceConversionCount) same
    change some 0 = some 1 at marker
    cases marker
  · apply NativeCutProof.completed_join_iff_nativeConversion.mpr
    have deletion : NativeCutProof.IdentityErasure (ofReading (decoratedNumeral scope 7))
        (ofReading (numeralRead scope 7)) := .erase (numeralRead scope 7).term.read.allowCuts
    exact .single (.inr (.inr deletion.contextual))
  · intro written
    have label := principalScriptConversion_bareName_eq (host := identityPayloadHost) (fun _ _ => rfl) written
    change some 0 = some 1 at label
    cases label

/-- Nonreflection persists in the completed written quotient with
all its checked rules. The primitive presentations are distinct,
and the written host admits an actual computed Path principal step. -/
theorem completedNameJoin_not_writtenCompletedJoin (scope : Telescope c n)
    (declarations : VariableDeclarations scope) :
    (compile identityPayloadHost (.name 0 : CutSource scope declarations) ≠
      compile identityPayloadHost (.name 1 : CutSource scope declarations)) ∧
    ReductionJoin CompletedStep (completed (ofReading (numeralRead scope 7)))
      (completed (ofReading (decoratedNumeral scope 7))) ∧
    ¬ ReductionJoin (WrittenCompletedStep identityPayloadHost)
      (completeWritten identityPayloadHost (scriptClass (.name 0 : CutSource scope declarations)))
      (completeWritten identityPayloadHost (scriptClass (.name 1 : CutSource scope declarations))) := by
  obtain ⟨compiled, native, _⟩ := completedNameJoin_not_writtenConversion scope declarations
  refine ⟨compiled, native, ?_⟩
  intro written
  have label := writtenCompletedJoin_bareName_eq (host := identityPayloadHost) (fun _ _ => rfl) written
  change some 0 = some 1 at label
  cases label

/-- Every choice of exact traces for the two distinct accepted names
reaches a common native completed terminal, while the completed written
classes have no common reduct. -/
theorem exactNameTraces_share_native_terminal_only (scope : Telescope c n)
    (declarations : VariableDeclarations scope) (first : ExactNativeTrace (numeralRead scope 7) 0)
    (next : ExactNativeTrace (decoratedNumeral scope 7) 0) :
    (∃ normal : SurfaceReading scope,
      ReductionPath CompletedStep (completed first.atProof) (completed (ofReading normal)) ∧
      ReductionPath CompletedStep (completed next.atProof) (completed (ofReading normal)) ∧
      (∀ target, ¬ CompletedStep (completed (ofReading normal)) target)) ∧
    ¬ ReductionJoin (WrittenCompletedStep identityPayloadHost)
      (completeWritten identityPayloadHost (scriptClass (.name 0 : CutSource scope declarations)))
      (completeWritten identityPayloadHost (scriptClass (.name 1 : CutSource scope declarations))) := by
  obtain ⟨_, ⟨joined, left, right⟩, noWritten⟩ := completedNameJoin_not_writtenCompletedJoin scope declarations
  obtain ⟨representative, rfl⟩ := Quotient.exists_rep joined
  obtain ⟨normal, tail, terminal, exactRead⟩ := NativeCutProof.completed_reaches_cutFree representative
  rw [first.atProof_of_zeroCuts rfl, next.atProof_of_zeroCuts rfl]
  exact ⟨⟨normal, left.trans tail, right.trans tail, terminal⟩, noWritten⟩

end NamedReflection

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
