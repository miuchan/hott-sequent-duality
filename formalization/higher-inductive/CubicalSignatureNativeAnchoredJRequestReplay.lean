import CubicalSignatureNativeAnchoredJCheckedRequests
import CubicalSignatureNativeRawTapeCompiler
import CubicalSignatureKaposiKovacsRecursiveTermReplay

namespace NatCubical.Glue.Sections.SignatureNativeAnchoredJRequestReplay

open BasedIdentity (PointedFamily)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Binder Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureKaposiKovacsScopedVariableReplay (Renaming)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads rechecks)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureFormedValueReplay (ValueChart)
open SignatureFormedCodeArgumentsReplay (codePointed)
open SignatureNativeInstalledCodePathSpines (LexicalPath)
open SignatureNativePrefixCodeJSource (Elimination codeJ_exact)
open SignatureNativeAnchoredJCheckedRequests (Written Checked argument upperTrace)
open SignatureNativeAnchoredJCoverDescent (Requests capUpper cap cap_reads)
open SignatureNativeResolvedCodeIdentityAnchoredJ (result)
open SignatureNativeAnchoredJReturnRoof (native native_evaluates)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized)
open SignatureNativeRawTapeCompiler (Tape)
open SignatureNativeWrittenBoundarySubstitution (SiteChange)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (endpoint)
open GuardedCarrierReflection

universe u

noncomputable section

def rename (addresses : Nat → Nat) (written : Written) : Written :=
  ⟨term addresses written.start, term (Renaming.underIndex addresses) written.motive,
    term addresses written.method, term addresses written.reached, term addresses written.proof, term addresses written.follow⟩

section Lexical

variable {source target : Host.{u}} {first later : Scope.{u}} (move : ScopeChange first later)
  {written : Written} (before : Checked source first written)

/-- Exact observations of the two independently inferred paths and the original J result. -/
structure Replayed where
  checked : Checked target later (rename move.rename.index written)
  start : checked.call.first.name = move.rename.change.thenMap before.call.first.name
  proof : checked.call.selected.line = before.call.selected.line.substitute move.rename.change
  follow : checked.next.line = before.next.line.substitute move.rename.change
  output : ValueChart move.rename.change before.call.output checked.call.output

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay source.identity target.identity) (kernel : Kernel source target Admits)
  (applications : ApplicationReads source target Admits) (admitted : Admits move.base)

include converts kernel applications admitted in
private theorem path_rechecks {written : RawTerm} (original : LexicalPath source first written) :
    ∃ next : LexicalPath target later (term move.rename.index written),
      next.line = original.line.substitute move.rename.change := by
  obtain ⟨_, accepted, reads⟩ := (rechecks converts kernel applications written move admitted).core
    (.codePath original.type original.path) original.checked
  cases reads with
  | line same => exact ⟨⟨_, _, accepted⟩, same⟩

include converts kernel applications admitted in
/-- Recheck the actual written request after renaming. The endpoint conversion is replayed from its original certificate. -/
theorem recheck : Nonempty (Replayed (target := target) move before) := by
  obtain ⟨value, checked, memberRead⟩ := rechecks converts kernel applications
    (.codeJ written.start written.motive written.method written.reached written.proof) move admitted _ before.call.checks
  obtain ⟨call, _, result⟩ := (codeJ_exact (host := target)).mp checked
  obtain ⟨_, startAt, startName⟩ := (rechecks converts kernel applications written.start move admitted).code _ before.call.startAt
  have start : call.first.name = move.rename.change.thenMap before.call.first.name :=
    (congrArg SignatureSurface.Term.name (Option.some.inj (call.startAt.symm.trans startAt))).trans startName
  obtain ⟨proof, readsProof⟩ := path_rechecks move converts kernel applications admitted
    (⟨before.call.selected.type, before.call.selected.path, before.call.selected_path_checked⟩ : LexicalPath source first written.proof)
  have whole : call.selected.line = before.call.selected.line.substitute move.rename.change :=
    (Option.some.inj (call.selected_path_checked.symm.trans proof.checked) |> congrArg (fun value =>
      match value with
      | .codePath type proof => some (SignatureLexical.largeLine type proof)
      | _ => none) |> Option.some.inj).trans readsProof
  obtain ⟨_, reachedAt, reachedChart⟩ := (rechecks converts kernel applications written.reached move admitted).core
    (.code before.call.selected.reached) before.call.selected_endpoint_checked
  obtain ⟨reached, selected, reachedName⟩ := reachedChart.code_name
  rw [selected] at reachedAt
  have reached : call.selected.reached.name = move.rename.change.thenMap before.call.selected.reached.name :=
    ((SignatureSurface.Synthesized.code.inj (Option.some.inj (call.selected_endpoint_checked.symm.trans reachedAt))) |>
      congrArg SignatureSurface.Term.name).trans reachedName
  obtain ⟨follow, readsFollow⟩ := path_rechecks move converts kernel applications admitted before.next
  have lower := congrArg (fun name => name.endpoint false) readsFollow
  have admissible := converts move.rename.change lower reached
    ((source.identity.conversion_exists _ _).mp ⟨before.connects, before.accepted⟩)
  obtain ⟨connection, connects⟩ := (target.identity.conversion_exists _ _).mpr admissible
  exact ⟨⟨⟨call, follow, connection, connects⟩, start, whole, readsFollow, result ▸ memberRead⟩⟩

variable (replayed : Replayed (target := target) move before)

abbrev pointed := codePointed move.rename.change replayed.start

/-- The complete lexical simultaneous substitution is unchanged after applying its actual pointed chart. -/
theorem proof_replays : replayed.checked.call.selected.arguments.identity.thenMap (pointed move before replayed).basedMap =
    move.rename.change.thenMap before.call.selected.arguments.identity := by
  apply Map.equal_of_apply_eq
  intro d p
  let previous := before.call.selected.arguments.identity.apply (move.rename.change.apply p)
  let next := replayed.checked.call.selected.arguments.identity.apply p
  have oldParameter := before.call.selected.arguments.parameter_at (move.rename.change.apply p)
  have newParameter := replayed.checked.call.selected.arguments.parameter_at p
  refine PointedFamily.Based.equal ((congrArg move.rename.change.apply newParameter).trans oldParameter.symm) (Sigma.ext ?_ ?_)
  · exact (congrArg move.rename.change.apply next.along).trans
      (((move.rename.change.natural next.parameter BoundSides.CubeSub.weaken).symm).trans
        ((congrArg (fun parameter => first.total.restrict parameter BoundSides.CubeSub.weaken)
          ((congrArg move.rename.change.apply newParameter).trans oldParameter.symm)).trans previous.along.symm))
  · exact heq_of_eq ((replayed.checked.call.selected.arguments_whole p).trans
      ((congrArg (fun l => l.value p) replayed.proof).trans
        (before.call.selected.arguments_whole (move.rename.change.apply p)).symm))

/-- Move only the ordinary context of the anchored request. Its two actual code paths keep every cubical coordinate. -/
def requestMap : Map (Requests replayed.checked.call.first.name) (Requests before.call.first.name) where
  apply p := ⟨((pointed move before replayed).basedMap.apply p.val.1, p.val.2), p.property⟩
  natural p sub := Subtype.ext (Prod.ext ((pointed move before replayed).basedMap.natural p.val.1 sub) rfl)

theorem argument_replays : (argument replayed.checked).thenMap (requestMap move before replayed) =
    move.rename.change.thenMap (argument before) :=
  Map.equal_of_apply_eq fun p => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply p) (proof_replays move before replayed))
    (congrArg (fun l => l.value p) replayed.follow))

end Lexical

section Tape

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {first later : Scope.{u}}
  {site : Site P.paths first} {finish : Site Q.paths later} {suffix : SignatureKaposiKovacsSyntax.RawSignature}
  (tape : Tape host site suffix finish) {written : Written} (before : Checked host first written)

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (kernel : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : Admits (Map.identityMap first.base))

include converts kernel applications identity in
/-- Recheck the two original calls after the actual compiler has installed any checked suffix. -/
theorem tape_rechecks : Nonempty (Replayed (target := host) tape.replay.move before) :=
  recheck tape.replay.move before converts kernel applications (tape.replay_admitted identity)

variable (replayed : Replayed (target := host) tape.replay.move before)
  (request : Morphism site.input (external P.paths (Requests before.call.first.name)))
  (reads : ∀ X, request.map X = (site.chart X).thenMap (argument before))

/-- An earlier strict request lifts through the actual tape's arity change, even when the later full lexical chart moves. -/
def retained : Morphism finish.input (external Q.paths (Requests before.call.first.name)) :=
  tape.replay.comparison.arity.thenMap (tape.replay.restriction.morphism request)

include reads in
theorem retained_reads (X : Q.models.Obj) : (retained tape before request).map X =
    ((finish.chart X).thenMap (argument replayed.checked)).thenMap (requestMap tape.replay.move before replayed) := by
  change (tape.replay.comparison.arity.map X).thenMap (request.map (tape.replay.restriction.functor.obj X)) = _
  rw [reads]
  exact (congrArg (fun map => map.thenMap (argument before)) (tape.replay.comparison.lexical X).symm).trans
    (congrArg (finish.chart X).thenMap (argument_replays tape.replay.move before replayed).symm)

/-- Evaluate the rechecked whole request through the retained motive of its original scope. -/
def retainedRoof : Roof finish.input (external Q.paths before.call.fixed.premises.data.family.family.total) :=
  native Q.paths (SignatureNativeAnchoredJCoverDescent.old before.call.first.name) (cap before.call.first.name) rfl
    (SignatureNativeAnchoredJCoverDescent.upper before.call.first.name) (cap_reads before.call.first.name)
    before.call.fixed.premises.data (retained tape before request)

include reads in
theorem retainedRoof_evaluates (X : Q.models.Obj) :
    (evaluateLocalized X).map (retainedRoof tape before request).localizedMap =
      Carrier.graph ((((finish.chart X).thenMap (argument replayed.checked)).thenMap (requestMap tape.replay.move before replayed)).thenMap
        ((result (SignatureNativeAnchoredJCoverDescent.old before.call.first.name) (cap before.call.first.name) rfl
          (SignatureNativeAnchoredJCoverDescent.upper before.call.first.name) (cap_reads before.call.first.name)
          before.call.fixed.premises.data).atEnd true).value) := by
  have accepted := native_evaluates Q.paths (SignatureNativeAnchoredJCoverDescent.old before.call.first.name)
    (cap before.call.first.name) rfl (SignatureNativeAnchoredJCoverDescent.upper before.call.first.name)
    (cap_reads before.call.first.name) before.call.fixed.premises.data (retained tape before request) X
  rw [retained_reads tape before replayed request reads X] at accepted
  exact accepted

include converts kernel applications identity in
/-- A check on the original cover gives a replay and its uniform return at the actual final site. -/
theorem covered_tape (cover : Resolution site.input) (chart : SignatureNativeAnchoredJCheckedRequests.CoveredChart cover) :
    ∃ replayed : Replayed (target := host) tape.replay.move before,
      ∀ X, (retained tape before (SignatureNativeAnchoredJCheckedRequests.descended before cover chart)).map X =
        ((finish.chart X).thenMap (argument replayed.checked)).thenMap (requestMap tape.replay.move before replayed) := by
  obtain ⟨replayed⟩ := tape_rechecks tape before converts kernel applications identity
  exact ⟨replayed, retained_reads tape before replayed _ (SignatureNativeAnchoredJCheckedRequests.descended_reads before cover chart)⟩

end Tape

end
end NatCubical.Glue.Sections.SignatureNativeAnchoredJRequestReplay
