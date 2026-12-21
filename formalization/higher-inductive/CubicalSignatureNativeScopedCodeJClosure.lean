import CubicalSignatureNativeLocalLexicalFrame
import CubicalSignatureNativeSupportedCodeJResolution
import CubicalSignatureNativeSequentialArgumentSpine

namespace NatCubical.Glue.Sections.SignatureNativeScopedCodeJClosure

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativeLocalLexicalFrame (Frame LocalMember)
open SignatureNativeResolvedCodeJMember (ResolvedMember)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativeCommonArgumentSpine (LocalPayload)
open SignatureNativeSequentialArgumentSpine (Refinement identitySelection)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeSupportedBasedCodeMotive (Universe Center opened chart actualAt_chart)
open SignatureNativeSupportedCodeJResolution (Body Prepared)
open SignatureNativePrefixRawCodeElimination (jCode jMember jErased)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : SignatureNativePrefixLexicalSites.Site P.paths scope}

/-- Preserve both the whole local interpretation in the actual current
    lexical scope and its original kernel value at the selected section. -/
structure ScopedResult (host : Host.{u}) (site : SignatureNativePrefixLexicalSites.Site P.paths scope) (source : RawTerm) where
  chosen : Selection site
  localValue : LocalMember chosen
  code : Map scope.total russellUniverse.{u}
  member : MemberAt code
  checked : (RawTerm.elaborate host scope source).bind Value.eraseCore = some (.member code member)
  observes : ∀ X, (chosen.select X).thenMap ((localValue.value.value.map X).thenMap
    (Russell.classifyTotal (localValue.value.family.family X)).value) = (site.chart X).thenMap (observeMember member)

def ofResolved {source : RawTerm} (result : ResolvedMember host site source) : ScopedResult host site source where
  chosen := result.chosen
  localValue := LocalMember.ofResolved result
  code := result.code
  member := result.member
  checked := result.checked
  observes X := (congrArg (result.chosen.select X).thenMap
    (LocalPayload.ofPayload_observes result.chosen.resolution.toArgument result.payload X)).trans (result.observations X)

/-- A represented ordinary method is a section on the initial arity.
    Its exact lexical code follows from the stored observation. -/
def ofMemberRead {source : RawTerm} (stored : MemberRead host site source) : ScopedResult host site source where
  chosen := identitySelection site
  localValue := {
    frame := ⟨scope, site.parameter, site.chart, site.over, [], id⟩
    code := Term.named stored.sectionRead.value.code
    value := ⟨stored.type.endpoint, stored.paths, stored.sectionRead.value.native, stored.sectionRead.sectionAt⟩
    names X := by
      apply Map.equal_of_apply_eq
      intro d point
      let read := stored.sectionRead.value
      let family := stored.type.endpoint.family X
      let interpreted := (read.native.map X).apply point
      let lexical := (site.chart X).apply point
      have placed : family.family.projection.apply interpreted = point :=
        congrArg (fun map => (map.map X).apply point) stored.sectionRead.sectionAt
      have observed := congrArg (fun map => Russell.decoded.projection.apply (map.apply point)) (read.observes X)
      exact (congrArg family.classify.apply placed.symm).trans
        (((Russell.classifyTotal family).over interpreted).symm.trans
          (observed.symm.trans (congrArg read.code.apply (read.member.atParameter lexical)))) }
  code := stored.sectionRead.value.code
  member := stored.sectionRead.value.member
  checked := by rw [stored.sectionRead.value.checked]; exact stored.sectionRead.value.erased
  observes X := (stored.sectionRead.value.observes X).symm

variable {chosen : Selection site} {lexicalHost : Host.{u}} (frame : Frame chosen)
  {start motive method reached proof : RawTerm}
  {found : Elimination lexicalHost frame.scope start motive method reached proof} {U : Universe P}
  {center : Center frame.supportedSite U found.first} {body : Body lexicalHost (opened center) motive}
  (prepared : Prepared found center body)
  {originalStart originalMotive originalMethod originalReached originalProof : RawTerm}
  (original : Elimination host scope originalStart originalMotive originalMethod originalReached originalProof)

abbrev next : Refinement chosen :=
  Refinement.ofSection chosen prepared.resolution prepared.supported prepared.select prepared.select_over

private theorem result_names
    (pathReads : ∀ X d (point : (chosen.resolution.arity.space X).At d), Prepared.PathObserved prepared X point)
    (X : P.models.Obj) :
    ((prepared.resultDisplay.family X).classify) = (frame.chart X).thenMap (jCode found) := by
  have atCall : (prepared.called.map X).thenMap (chart center X) = (frame.chart X).thenMap found.selected.arguments.identity :=
    Map.equal_of_apply_eq fun point => actualAt_chart found center prepared.path X point (pathReads X _ point)
  have name := congrArg Term.name (Option.some.inj (found.fixed.premises.codeAt.symm.trans body.checked))
  exact (classify_reindex _ _).trans
    ((congrArg (prepared.called.map X).thenMap (body.names X)).trans
      ((congrArg (fun map => map.thenMap body.code.name) atCall).trans
        (congrArg (frame.chart X).thenMap ((congrArg found.selected.arguments.identity.thenMap name.symm).trans found.result_code.symm))))

private abbrev localValue :=
  LocalPayload.ofResolved prepared.resultDisplay prepared.resultMotion prepared.resolution.toArgument prepared.roof.read prepared.roof_over

/-- An accepted later elimination retains its actual type in the
    rebound scope, so the result can itself be opened as another binder. -/
def close
    (pathReads : ∀ X d (point : (chosen.resolution.arity.space X).At d), Prepared.PathObserved prepared X point)
    (methodReads : ∀ X d (point : (chosen.resolution.arity.space X).At d), Prepared.MethodObserved prepared X point)
    (originalRead : ∀ X, (chosen.select X).thenMap ((frame.chart X).thenMap (observeMember (jMember found))) =
      (site.chart X).thenMap (observeMember (jMember original))) :
    ScopedResult host site (.codeJ originalStart originalMotive originalMethod originalReached originalProof) where
  chosen := (next frame prepared).selection
  localValue := ⟨frame.reindex (next frame prepared).selection prepared.resolution.toArgument,
    Term.named (jCode found), localValue frame prepared, fun X =>
      (classify_reindex _ _).trans (congrArg (prepared.resolution.toArgument.map X).thenMap (result_names frame prepared pathReads X))⟩
  code := jCode original
  member := jMember original
  checked := Option.bind_eq_some_iff.mpr ⟨original.output, original.checks, jErased original⟩
  observes X := by
    have folded := LocalPayload.ofResolved_observes prepared.resultDisplay prepared.resultMotion
      prepared.resolution.toArgument prepared.roof.read prepared.roof_over X
    refine (congrArg ((next frame prepared).selection.select X).thenMap folded).trans ?_
    apply Map.equal_of_apply_eq
    intro d point
    let atPrior := (chosen.select X).apply point
    exact (prepared.selected_observes X atPrior (pathReads X d atPrior) (methodReads X d atPrior)).trans
      (congrArg (fun map => map.apply point) (originalRead X))

end
end NatCubical.Glue.Sections.SignatureNativeScopedCodeJClosure
