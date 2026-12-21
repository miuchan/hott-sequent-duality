import CubicalSignatureNativeClockedNonthinGuardedSource
import CubicalSignatureNativeWrittenGuardedHead
import CubicalSignatureNativeRetainedGuardedGeometry
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureNativeNonthinSignedGuardedTape

open SignatureKaposiKovacsSyntax (Host Scope RawSignature checkSignature)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixGuardedEndpointSource (freshCode)
open SignatureNativePrefixGuardedFieldReference (retained retainedMotion retained_name freshRead freshRead_section)
open SignatureNativePrefixGuardedEndpoints (Model)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePathInputRule (Clock)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeRawTapeCompiler (Head Represented Resolver Tape Result compile)
open SignatureNativeRawGuardedBoundaryFrontend (WrittenFace FaceResolver AtFace Compiled sectionOnFace checkFace_replays)
open SignatureNativePrefixCheckedEndpointBoundaries (Clause Evidence cover)
open SignatureNativePrefixResolutionDescent (enter enter_inclusion)
open SignatureNativeLineForcedGuardedResult (base linePrefix geometry nonthinModel)
open SignatureNativeClockedNonthinGuardedSource (scope opening head first certificate source evidence choice)
open SignatureNativeRetainedGuardedGeometry (sourceAfter resultAfter certificateAfter)
open SignatureNativeGuardedHeadResolution (Checked)
open SignatureNativeGuardedRealizedAdmission (represented)
open SignatureNativeRealizedInitiality (Admitted)
open SignatureNativeWrittenGuardedHead (install result motion)
open SignatureSimplicialRealization (Realization)
open SignatureCubicalElementRealization (canonical)
open RelativeMapHomotopy (endPosition)
open PrincipalMatching (SortCategory)

universe v w

noncomputable section

variable (host : Host.{0})

private abbrev firstDecl := (head host).declaration
private abbrev priorCode := retained (firstDecl host)
private abbrev priorMotion := retainedMotion (firstDecl host)
private abbrev read := Read.known (priorCode host) (priorMotion host)

private abbrev requirements : SignatureNativePrefixDecodedDeclarationCertificates.Requirements (read host).tree (read host).leaves :=
  let available := certificateAfter (firstDecl host) (certificate host).terminal
  ⟨available.naming, available.support, available.terminal⟩

/-- A genuinely signed face in the original external clock, with the
    already bound constructor written at its original local address. -/
def face : WrittenFace Clock.{0} := ⟨single false, .variable 0⟩

private def onFace : AtFace (motion := motion (read host)) (result (read host)) face :=
  sectionOnFace (priorCode host) (priorMotion host) face.guard
    (freshRead (firstDecl host)) (freshRead_section (firstDecl host))

private def reader : FaceResolver (motion := motion (read host)) (result (read host))
  | ⟨guard, .variable 0⟩ => some (sectionOnFace (priorCode host) (priorMotion host) guard
      (freshRead (firstDecl host)) (freshRead_section (firstDecl host)))
  | _ => none

private def corners (left right : Clause (result (read host)) (motion (read host))) : Option (Evidence left right) := none

variable (reflexive : ∀ {A : Presheaf.{1}} (code : Map A russellUniverse.{0}), host.identity.converts code code)

include reflexive in

private theorem converts : host.identity.converts (onFace host).read.code (result (read host)).code.name :=
  (retained_name (firstDecl host)).symm ▸ reflexive (freshCode (head host).tree.evaluate)

private def checkedSide : Clause (result (read host)) (motion (read host)) :=
  Clause.ofRead (target := result (read host)) face.guard (onFace host).read (converts host reflexive) (onFace host).index

private def compiled : Compiled (motion := motion (read host)) (result (read host)) [face] where
  checked := [checkedSide host reflexive]
  origins := .cons ⟨rfl, rfl⟩ .nil
  overlap := .cons (by intro _ found; cases found) .nil

private theorem checksFaces : SignatureNativeRawGuardedBoundaryFrontend.checkFaces (result (read host)) (reader host)
    [face] = some ⟨(compiled host reflexive).checked, (compiled host reflexive).origins⟩ := by
  have law := checkFace_replays (result (read host)) face (onFace host) (converts host reflexive)
  have reads : reader host face = some (onFace host) := rfl
  simp only [SignatureNativeRawGuardedBoundaryFrontend.checkFaces, reads, Option.bind_eq_bind, Option.bind_some, law]
  rfl

theorem compiles_faces : SignatureNativeRawGuardedBoundaryFrontend.compile (result (read host)) (reader host)
    (corners host) [face] = some (compiled host reflexive) :=
  SignatureNativeRawGuardedBoundaryFrontend.compile_replays (result (read host)) (reader host)
    (corners host) (compiled host reflexive) (checksFaces host reflexive)
    (.cons (by intro _ found; cases found) .nil)

def nextHead : Represented host (first host).bound (.variable 1) :=
  install (read host) (requirements host) (compiled host reflexive)

abbrev second := Head.represented (nextHead host reflexive)

private theorem full_agrees :
    (nextHead host reflexive).boundary.rule.includeGuard.thenMap (freshRead (firstDecl host)).native =
      (nextHead host reflexive).boundary.value := by
  let clauses := (compiled host reflexive).checked
  let covering := cover clauses
  apply SignatureNativePrefixResolutionDescent.ext (first host).bound.parameter covering
  intro i
  refine Eq.trans ?_ (SignatureNativeRawGuardedBoundaryFrontend.boundary_reads
    (priorCode host) (priorMotion host) (compiled host reflexive) i).symm
  have position : i = ⟨0, by change 0 < 1; decide⟩ := by
    apply Fin.ext
    change i.val = 0
    have bound := i.isLt
    change i.val < 1 at bound
    omega
  subst i
  apply Morphism.ext
  funext X
  exact Map.equal_of_apply_eq fun _ => rfl

def nextChoice (X : (first host).next.models.Obj) : Checked (nextHead host reflexive).boundary.rule X := by
  let field : Model (nextHead host reflexive).boundary.rule :=
    { old := X
      value := (freshRead (firstDecl host)).native.map X
      over := congrArg (fun arrow => arrow.map X) (freshRead_section (firstDecl host))
      onBoundary := congrArg (fun arrow => arrow.map X) (full_agrees host reflexive) }
  exact SignatureNativeGuardedHeadResolution.represented (nextHead host reflexive) field rfl
    ((sourceAfter (firstDecl host) geometry (source host)).guardedComparison
      (nextHead host reflexive).boundary.rule (first host).bound.generated
      (fun target => (resultAfter (firstDecl host) (evidence host)).contracted target.old))

/-- The installed field computes on the written negative signed face
    by reading the exact first selected constructor. -/
theorem reads_signed_face (X : (second host reflexive).next.models.Obj) {d : Nat}
    (point : ((first host).bound.input.space X.old).At d)
    (active : (single false).Holds point) :
    X.value.apply point = ((freshRead (firstDecl host)).native.map X.old).apply point :=
  SignatureNativeWrittenGuardedHead.reads_selected (read host) (requirements host) (compiled host reflexive) X
    ⟨0, by change 0 < 1; decide⟩ point active

/-- The actual checked guard includes the negative endpoint and
    excludes the positive endpoint. -/
theorem guard_is_proper :
    (nextHead host reflexive).boundary.face.Holds (⟨endPosition false⟩ : Clock.{0}.At 0) ∧
      ¬ (nextHead host reflexive).boundary.face.Holds (⟨endPosition true⟩ : Clock.{0}.At 0) := by
  let covered := cover (compiled host reflexive).checked
  constructor
  · exact (covered.visible _).mpr ⟨⟨0, by change 0 < 1; decide⟩, (single_holds false _).mpr rfl⟩
  · intro held
    obtain ⟨i, present⟩ := (covered.visible _).mp held
    have position : i = ⟨0, by change 0 < 1; decide⟩ := by
      apply Fin.ext
      change i.val = 0
      have bound := i.isLt
      change i.val < 1 at bound
      omega
    subst i
    have same := (single_holds false (⟨endPosition true⟩ : Clock.{0}.At 0)).mp present
    have signs := congrArg SignatureNativeClockEndpoints.readSign same
    exact Bool.noConfusion ((SignatureNativeClockEndpoints.readSign_end true).symm.trans
      (signs.trans (SignatureNativeClockEndpoints.readSign_end false)))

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

/-- At the second lexical site, the original face checker selects the
    result head from the written signed guard and its local member. -/
def resolver : Resolver base host where
  State := State host
  queries _ := {
    positive := fun {_} _ {_ _} _ => none
    decoded := fun {_} _ {_ _} _ => none
    identity := fun {_} _ {_ _} _ => none }
  represented state code :=
    match state, code with
    | .ready, .variable 0 => some (head host)
    | .successor, .variable 1 => SignatureNativeWrittenGuardedHead.compileHead (read host)
        (requirements host) (reader host) (corners host) [face]
    | _, _ => none
  codeLine _ _ _ := none
  advance := advance host

abbrev written : RawSignature := [.decode (.variable 0), .decode (.variable 1)]

def tape := Tape.cons (first host) (Tape.cons (second host reflexive) (Tape.nil (second host reflexive).bound))

private theorem second_accepted :
    (resolver host).represented .successor (.variable 1) = some (nextHead host reflexive) := by
  change Option.map (install (read host) (requirements host))
    (SignatureNativeRawGuardedBoundaryFrontend.compile (result (read host)) (reader host) (corners host) [face]) = _
  rw [compiles_faces host reflexive]
  rfl

private theorem fits : (tape host reflexive).Fits (resolver host) .ready := by
  have firstRead : (resolver host).represented .ready (.variable 0) = some (head host) := rfl
  have advanced : (resolver host).advance .ready (first host) = .successor := by
    change advance host .ready (.represented (head host)) = .successor
    exact dite_eq_left rfl
  refine ⟨SignatureNativeWrittenGuardedHead.raw_selects (resolver host) .ready (head host) firstRead, ?_⟩
  change (Tape.cons (second host reflexive) (Tape.nil (second host reflexive).bound)).Fits
    (resolver host) ((resolver host).advance .ready (first host))
  rw [advanced]
  exact ⟨SignatureNativeWrittenGuardedHead.raw_selects (resolver host) .successor
    (nextHead host reflexive) (second_accepted host reflexive), True.intro⟩

/-- The two checked types are installed using the ordinary signature
    compiler. The second declaration keeps the original negative face. -/
theorem compile_original :
    ∃ state : (resolver host).State (second host reflexive).bound,
      compile (resolver host) opening .ready written =
        some ⟨(second host reflexive).next, _, (second host reflexive).bound, tape host reflexive, state⟩ ∧
      checkSignature host scope written = some ((scope.bind (first host).formation).bind (second host reflexive).formation) :=
  ⟨(tape host reflexive).finalState (resolver host) .ready,
    (tape host reflexive).compile_replays (resolver host) .ready (fits host reflexive),
    (tape host reflexive).checks⟩

variable {T : SortCategory.{v,w}} (eval : Realization.{1,v,w} T)

/-- The installed model is realized-initial with the given realization
    and retains the actual nonthin predecessor under tape restriction. -/
theorem realized_from_nonthin :
    ∃ final : SignatureNativeRealizedInitiality.Model eval (second host reflexive).next,
      (tape host reflexive).replay.restriction.functor.obj final.object = nonthinModel := by
  let prior := SignatureNativeLineForcedInitialSeed.nonthinSeed eval
  let firstAdmission := represented (canonical eval) (head host) (choice host prior.object)
  let secondAdmission := represented (canonical eval) (nextHead host reflexive)
    (nextChoice host reflexive firstAdmission.field)
  let admitted : Admitted eval host (tape host reflexive) prior.object :=
    .cons firstAdmission (.cons secondAdmission (.nil (second host reflexive).bound secondAdmission.field))
  exact ⟨admitted.model eval prior.outgoing, admitted.choices.retains⟩

/-- The example uses ordinary equality of Russell names as conversion.
    Both terms in the tape are lexical, so no external lookup is needed. -/
def lexicalHost : Host.{0} where
  external := ⟨fun _ _ => none, fun _ _ => none⟩
  identity := ⟨fun _ _ => none, fun _ _ _ => False, by simp, Eq, fun _ _ => Classical.propDecidable _, id⟩
  smallProduct := fun _ _ => none

theorem lexicalReflexive {A : Presheaf.{1}} (code : Map A russellUniverse.{0}) :
    lexicalHost.identity.converts code code := rfl

/-- A closed compiler witness for this written contextual-clock guard. -/
theorem compile_lexical :
    ∃ state : (resolver lexicalHost).State (second lexicalHost lexicalReflexive).bound,
      compile (resolver lexicalHost) opening .ready written =
        some ⟨(second lexicalHost lexicalReflexive).next, _, (second lexicalHost lexicalReflexive).bound,
          tape lexicalHost lexicalReflexive, state⟩ :=
  ⟨(tape lexicalHost lexicalReflexive).finalState (resolver lexicalHost) .ready,
    (tape lexicalHost lexicalReflexive).compile_replays (resolver lexicalHost) .ready
      (fits lexicalHost lexicalReflexive)⟩

/-- The raw compiler and the concrete Kan realization witness the same
    installed model for the actual signed tape. -/
theorem compile_realized_lexical :
    ∃ state : (resolver lexicalHost).State (second lexicalHost lexicalReflexive).bound,
      compile (resolver lexicalHost) opening .ready written =
        some ⟨(second lexicalHost lexicalReflexive).next, _, (second lexicalHost lexicalReflexive).bound,
          tape lexicalHost lexicalReflexive, state⟩ ∧
      checkSignature lexicalHost scope written =
        some ((scope.bind (first lexicalHost).formation).bind (second lexicalHost lexicalReflexive).formation) ∧
      ∃ final : SignatureNativeRealizedInitiality.Model SignatureSimplicialFibrantReduction.nativeRealization.{1}
        (second lexicalHost lexicalReflexive).next,
        (tape lexicalHost lexicalReflexive).replay.restriction.functor.obj final.object = nonthinModel := by
  obtain ⟨state, compiled, checks⟩ := compile_original lexicalHost lexicalReflexive
  exact ⟨state, compiled, checks, realized_from_nonthin lexicalHost lexicalReflexive
    SignatureSimplicialFibrantReduction.nativeRealization⟩

end
end NatCubical.Glue.Sections.SignatureNativeNonthinSignedGuardedTape
