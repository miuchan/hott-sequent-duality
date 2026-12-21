import CubicalSignatureNativeLineForcedGuardedResult
import CubicalSignatureNativeLineForcedInitialSeed

namespace NatCubical.Glue.Sections.SignatureNativeNonthinGuardedSuccessorTape

open SignatureKaposiKovacsSyntax (Host Scope RawSignature RawTerm checkSignature)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite freshUniverse)
open SignatureNativePrefixUniverseSource (reads_universe)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativePrefixGuardedEndpoints (Model)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRawTapeCompiler (Head Represented Resolver Tape Result compile)
open SignatureNativeLineForcedGuardedResult
  (base native arity linePrefix result resultMotions resultNames resultSupport resultTerminal resultEvidence resultSource geometry nonthinModel)
open SignatureNativeCheckedEndpointGeometry (Source)
open SignatureNativeGuardedHeadResolution (Checked)
open SignatureNativeGuardedRealizedAdmission (represented)
open SignatureNativeRealizedInitiality (Admitted)
open SignatureSimplicialRealization (Realization)
open SignatureCubicalElementRealization (canonical)
open PrincipalMatching (SortCategory)

universe v w

noncomputable section

private def nativeOpening : Site native.paths (Scope.empty base) where
  input := arity
  generated := .fixed _
  parameter := Morphism.id _
  chart _ := Map.identityMap _
  over _ := rfl

abbrev scope := (Scope.empty base).bind .universeType

/-- The last freely selected universe code keeps its original address
    and classifier when the actual unit-to-code line is installed. -/
def opening : Site linePrefix.paths scope where
  input := external linePrefix.paths base
  generated := .fixed _
  parameter := Morphism.id _
  chart X := (freshSite nativeOpening).chart X.old
  over X := (freshSite nativeOpening).over X.old

variable (host : Host.{0})

private def meaning : Meaning host opening (.variable 0) :=
  ⟨(freshUniverse host nativeOpening).code, (freshUniverse host nativeOpening).checked,
    Action.ofEndpoint opening result (fun X => (reads_universe nativeOpening X.old).symm)⟩

private theorem exactEndpoint : (meaning host).endpoint = result :=
  Action.ofEndpoint_exact opening result (fun X => (reads_universe nativeOpening X.old).symm)

private abbrev motion : Motions (meaning host).endpoint :=
  (exactEndpoint host).symm ▸ resultMotions

private def evidence : Certificate (P := linePrefix) (meaning host).endpoint (motion host) :=
  (show Certificate (P := linePrefix) result resultMotions from
    ⟨resultNames, resultSupport, resultTerminal⟩).changeEndpoint (exactEndpoint host).symm

private abbrev originalBoundary := Boundary.unconstrained (meaning host) (motion host)

private abbrev read : Read host opening (.variable 0) := Read.known (meaning host) (motion host)

private def slots : CodeSlots host opening where
  variableAt
    | 0 => some (read host)
    | _ + 1 => none

private def certifySlot {slot : Nat} (actual : Read host opening (.variable slot))
    (found : (slots host).variableAt slot = some actual) : Represented host opening (.variable slot) := by
  cases slot with
  | zero =>
    have same : read host = actual := Option.some.inj found
    subst actual
    exact ⟨(read host).tree, (read host).leaves, originalBoundary host,
      (evidence host).declaration (originalBoundary host)⟩
  | succ _ => cases found

/-- The seeded lexical read is the original code of the upper signed
    family. Its rule and untouched empty guard are installed by the
    same represented-head path. -/
def head : Represented host opening (.variable 0) := certifySlot host (read host) rfl

inductive State (host : Host.{0}) :
    ∀ {Q : SignatureNativeMixedPrefixes.Prefix base} {here : Scope.{0}}, Site Q.paths here → Type 3 where
  | ready : State host opening
  | advance (Q : SignatureNativeMixedPrefixes.Prefix base) {here : Scope.{0}} (location : Site Q.paths here) :
      State host location

def resolver : Resolver base host where
  State := State host
  queries _ := {
    positive := fun {_} _ {_ _} _ => none
    decoded := fun {_} _ {_ _} _ => none
    identity := fun {_} _ {_ _} _ => none }
  represented state code :=
    match state, code with
    | .ready, .variable slot =>
      ((slots host).variableAt slot).attach.map fun found => certifySlot host found.val found.property
    | _, _ => none
  codeLine _ _ _ := none
  advance _ found := .advance found.next found.bound

private theorem selected : (resolver host).represented .ready (.variable 0) = some (head host) := rfl

abbrev written : RawSignature := [.decode (.variable 0)]
private abbrev first := Head.represented (head host)
private abbrev tape := Tape.cons (first host) (Tape.nil (first host).bound)

private theorem resultEvidence : SignatureNativeGuardedResultSynthesis.Result (P := linePrefix) (meaning host).endpoint := (exactEndpoint host).symm ▸ SignatureNativeLineForcedGuardedResult.resultEvidence
private theorem source : Source geometry (meaning host).endpoint (motion host) :=
  SignatureNativeLineForcedGuardedResult.resultSource.transport (exactEndpoint host).symm

theorem headSource : Source geometry (head host).tree.evaluate.endpoint ((head host).tree.motions (head host).leaves) :=
  source host

theorem headResult : SignatureNativeGuardedResultSynthesis.Result (P := linePrefix) (head host).tree.evaluate.endpoint :=
  resultEvidence host

theorem headTerminal : (head host).tree.evaluate.endpoint.family linePrefix.terminal.obj =
    SignatureNativePointedRoofs.unitFamily (opening.input.space linePrefix.terminal.obj) :=
  (evidence host).terminal

/-- The line supplies the result filling at every target without
    literal uniqueness. The chosen field is the actual section at the
    unchanged parameter, with the original (unconstrained) guard. -/
def chosen (X : linePrefix.models.Obj) : Checked (head host).boundary.rule X := by
  let fills := (show SignatureNativeGuardedResultSynthesis.Result (P := linePrefix) (meaning host).endpoint from
    resultEvidence host)
  have source := source host
  let field : Model (head host).boundary.rule :=
    { old := X
      value := (fills.contracted X).centre
      over := Map.equal_of_apply_eq (fills.contracted X).sectionAt
      onBoundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim }
  exact SignatureNativeGuardedHeadResolution.represented (head host) field rfl
    (source.guardedComparison (head host).boundary.rule (.fixed _)
      (fun target => fills.contracted target.old))

theorem output_has_distinct_values :
    ∃ first next : ((head host).tree.evaluate.endpoint.family nonthinModel).family.total.At 0,
      ((head host).tree.evaluate.endpoint.family nonthinModel).family.projection.apply first =
        ((head host).tree.evaluate.endpoint.family nonthinModel).family.projection.apply next ∧ first ≠ next := by
  change ∃ first next : ((meaning host).endpoint.family nonthinModel).family.total.At 0, _ ∧ _
  exact (exactEndpoint host).symm ▸ SignatureNativeLineForcedGuardedResult.result_nonthin

variable {T : SortCategory.{v,w}} (eval : Realization.{1,v,w} T)

/-- This original raw successor installs the actual nonthin-capable
    upper family. Realized initiality propagates at the chosen model,
    uniformly for every target of that same installed prefix. -/
theorem compile_realized (prior : SignatureNativeRealizedInitiality.Model eval linePrefix) :
    ∃ state : (resolver host).State (first host).bound,
      compile (resolver host) opening .ready written =
        some ⟨(first host).next, _, (first host).bound, tape host, state⟩ ∧
      checkSignature host scope written = some (scope.bind (first host).formation) ∧
      ∃ final : SignatureNativeRealizedInitiality.Model eval (first host).next,
        (tape host).replay.restriction.functor.obj final.object = prior.object := by
  let admit := represented (canonical eval) (head host) (chosen host prior.object)
  let admitted : Admitted eval host (tape host) prior.object := .cons admit (.nil (first host).bound admit.field)
  have read : (tape host).Fits (resolver host) .ready := by
    exact ⟨SignatureNativeWrittenGuardedHead.raw_selects (resolver host) .ready (head host) (selected host), True.intro⟩
  exact ⟨(tape host).finalState (resolver host) .ready, (tape host).compile_replays (resolver host) .ready read,
    (tape host).checks, admitted.model eval prior.outgoing, (admitted.choices).retains⟩

/-- At the actual canonical seed of the named predecessor, no
    initiality hypothesis needs to be supplied by the user. The
    original raw guarded successor retains that seed. -/
theorem compile_from_native :
    ∃ state : (resolver host).State (first host).bound,
      compile (resolver host) opening .ready written =
        some ⟨(first host).next, _, (first host).bound, tape host, state⟩ ∧
      checkSignature host scope written = some (scope.bind (first host).formation) ∧
      ∃ final : SignatureNativeRealizedInitiality.Model eval (first host).next,
        (tape host).replay.restriction.functor.obj final.object =
          SignatureNativeLineForcedInitialSeed.selected (SignatureNativeMixedTelescopeInitiality.native base).object :=
  compile_realized host eval (SignatureNativeLineForcedInitialSeed.nativeSeed eval)

/-- Here the earlier model retained by the raw guarded successor
    itself has two distinct result values at a single index. -/
theorem compile_from_nonthin :
    ∃ state : (resolver host).State (first host).bound,
      compile (resolver host) opening .ready written =
        some ⟨(first host).next, _, (first host).bound, tape host, state⟩ ∧
      checkSignature host scope written = some (scope.bind (first host).formation) ∧
      ∃ final : SignatureNativeRealizedInitiality.Model eval (first host).next,
        (tape host).replay.restriction.functor.obj final.object = nonthinModel :=
  compile_realized host eval (SignatureNativeLineForcedInitialSeed.nonthinSeed eval)

end
end NatCubical.Glue.Sections.SignatureNativeNonthinGuardedSuccessorTape
