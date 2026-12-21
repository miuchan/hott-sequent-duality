import CubicalSignatureNativeNonthinGuardedSuccessorTape
import CubicalSignatureNativeRetainedGuardedGeometry

namespace NatCubical.Glue.Sections.SignatureNativeNonthinRepeatedGuardedTape

open SignatureKaposiKovacsSyntax (Host Scope RawSignature RawTerm checkSignature)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativePrefixGuardedFieldReference (retained retainedMotion freshRead freshRead_section)
open SignatureNativePrefixGuardedEndpoints (Model)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRawTapeCompiler (Head Represented Resolver Tape Result compile)
open SignatureNativeLineForcedGuardedResult (base linePrefix geometry nonthinModel)
open SignatureNativeNonthinGuardedSuccessorTape (scope opening head headSource headResult headTerminal chosen)
open SignatureNativeRetainedGuardedGeometry (geometryAfter sourceAfter resultAfter certificateAfter)
open SignatureNativeGuardedHeadResolution (Checked)
open SignatureNativeGuardedRealizedAdmission (represented)
open SignatureNativeRealizedInitiality (Admitted)
open SignatureSimplicialRealization (Realization)
open SignatureCubicalElementRealization (canonical)
open PrincipalMatching (SortCategory)

universe v w

noncomputable section

variable (host : Host.{0})

abbrev first := Head.represented (head host)
private abbrev firstDecl := (head host).declaration
private abbrev priorCode := retained (firstDecl host)
private abbrev priorMotion := retainedMotion (firstDecl host)
private abbrev priorRead := Read.known (priorCode host) (priorMotion host)
private abbrev secondBoundary := Boundary.unconstrained (priorCode host) (priorMotion host)

def slots : CodeSlots host (first host).bound where
  variableAt
    | 1 => some (priorRead host)
    | _ => none

private def certifySlot {slot : Nat} (actual : Read host (first host).bound (.variable slot))
    (found : (slots host).variableAt slot = some actual) : Represented host (first host).bound (.variable slot) := by
  cases slot with
  | zero => cases found
  | succ slot =>
    cases slot with
    | zero =>
      have same : priorRead host = actual := Option.some.inj found
      subst actual
      let certificate := certificateAfter (firstDecl host) (headTerminal host)
      exact ⟨(priorRead host).tree, (priorRead host).leaves, secondBoundary host,
        certificate.declaration (secondBoundary host)⟩
    | succ _ => cases found

/-- The second raw result looks up the same previously selected code at its
    shifted address and retains its exact native family and terminal support. -/
def nextHead : Represented host (first host).bound (.variable 1) :=
  certifySlot host (priorRead host) rfl

abbrev second := Head.represented (nextHead host)

inductive State (host : Host.{0}) :
    ∀ {Q : Prefix base} {here : Scope.{0}}, Site Q.paths here → Type 3 where
  | ready : State host opening
  | successor : State host (first host).bound
  | finished (Q : Prefix base) {here : Scope.{0}} (location : Site Q.paths here) : State host location

private def advance {Q : Prefix base} {here : Scope.{0}} {location : Site Q.paths here}
    {written : SignatureKaposiKovacsSyntax.RawType} (state : State host location) (selected : Head host location written) :
    State host selected.bound := by
  classical
  exact match state, selected with
    | .ready, .represented (code := .variable 0) found =>
      if same : head host = found then same ▸ State.successor
      else .finished (Head.represented found).next (Head.represented found).bound
    | _, selected => .finished selected.next selected.bound

def resolver : Resolver base host where
  State := State host
  queries _ := {
    positive := fun {_} _ {_ _} _ => none
    decoded := fun {_} _ {_ _} _ => none
    identity := fun {_} _ {_ _} _ => none }
  represented state code :=
    match state, code with
    | .ready, code => (SignatureNativeNonthinGuardedSuccessorTape.resolver host).represented .ready code
    | .successor, .variable slot =>
      ((slots host).variableAt slot).attach.map fun found => certifySlot host found.val found.property
    | _, _ => none
  codeLine _ _ _ := none
  advance := advance host

abbrev written : RawSignature := [.decode (.variable 0), .decode (.variable 1)]
def tape := Tape.cons (first host) (Tape.cons (second host) (Tape.nil (second host).bound))

private theorem fits : (tape host).Fits (resolver host) .ready := by
  have firstRead : (resolver host).represented .ready (.variable 0) = some (head host) := rfl
  have advanced : (resolver host).advance .ready (first host) = .successor := by
    change advance host .ready (.represented (head host)) = .successor
    exact dite_eq_left rfl
  have secondRead : (resolver host).represented .successor (.variable 1) = some (nextHead host) := rfl
  refine ⟨SignatureNativeWrittenGuardedHead.raw_selects (resolver host) .ready (head host) firstRead, ?_⟩
  change (Tape.cons (second host) (Tape.nil (second host).bound)).Fits (resolver host) ((resolver host).advance .ready (first host))
  rw [advanced]
  exact ⟨SignatureNativeWrittenGuardedHead.raw_selects (resolver host) .successor (nextHead host) secondRead, True.intro⟩

def nextChoice (X : (first host).next.models.Obj) : Checked (nextHead host).boundary.rule X := by
  let field : Model (nextHead host).boundary.rule :=
    { old := X
      value := (freshRead (firstDecl host)).native.map X
      over := congrArg (fun arrow => arrow.map X) (freshRead_section (firstDecl host))
      onBoundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim }
  exact SignatureNativeGuardedHeadResolution.represented (nextHead host) field rfl
    ((sourceAfter (firstDecl host) geometry (headSource host)).guardedComparison
      (nextHead host).boundary.rule (first host).bound.generated
      (fun target => (resultAfter (firstDecl host) (headResult host)).contracted target.old))

variable {T : SortCategory.{v,w}} (eval : Realization.{1,v,w} T)

/-- Both original guarded declarations replay in one raw compiler run.
    The second field reads the selected first field and inherits its
    geometric admission without selecting additional lifts at targets. -/
theorem compile_realized (prior : SignatureNativeRealizedInitiality.Model eval linePrefix) :
    ∃ state : (resolver host).State (second host).bound,
      compile (resolver host) opening .ready written =
        some ⟨(second host).next, _, (second host).bound, tape host, state⟩ ∧
      checkSignature host scope written = some ((scope.bind (first host).formation).bind (second host).formation) ∧
      ∃ final : SignatureNativeRealizedInitiality.Model eval (second host).next,
        (tape host).replay.restriction.functor.obj final.object = prior.object := by
  let firstAdmission := represented (canonical eval) (head host) (chosen host prior.object)
  let secondAdmission := represented (canonical eval) (nextHead host) (nextChoice host firstAdmission.field)
  let admitted : Admitted eval host (tape host) prior.object :=
    .cons firstAdmission (.cons secondAdmission (.nil (second host).bound secondAdmission.field))
  exact ⟨(tape host).finalState (resolver host) .ready, (tape host).compile_replays (resolver host) .ready (fits host),
    (tape host).checks, admitted.model eval prior.outgoing, admitted.choices.retains⟩

theorem compile_from_nonthin :
    ∃ state : (resolver host).State (second host).bound,
      compile (resolver host) opening .ready written =
        some ⟨(second host).next, _, (second host).bound, tape host, state⟩ ∧
      checkSignature host scope written = some ((scope.bind (first host).formation).bind (second host).formation) ∧
      ∃ final : SignatureNativeRealizedInitiality.Model eval (second host).next,
        (tape host).replay.restriction.functor.obj final.object = nonthinModel :=
  compile_realized host eval (SignatureNativeLineForcedInitialSeed.nonthinSeed eval)

end
end NatCubical.Glue.Sections.SignatureNativeNonthinRepeatedGuardedTape
