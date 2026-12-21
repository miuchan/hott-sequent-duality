import CubicalSignatureNativeWrittenGuardedHead
import CubicalSignatureNativePrefixGuardedFieldReference
import CubicalSignatureNativeCheckedPointedUniverse
import CubicalSignatureNativeCheckedTorus

namespace NatCubical.Glue.Sections.SignatureNativeWrittenSignedTapeExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope RawTerm RawType checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open SignatureNativePathInputRule (Clock)
open SignatureNativeCheckedTorus (equalityHost)
open SignatureNativePrefixGuardedFieldReference (retained retainedMotion retained_name retainedNaming retainedSupport retained_family freshRead freshRead_section)
open SignatureNativePrefixGuardedEndpointSource (freshCode)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativePrefixDecodedDeclarationCertificates (Requirements)
open SignatureNativeRawGuardedBoundaryFrontend (WrittenFace FaceResolver AtFace Compiled sectionOnFace checkFace_replays compile_replays)
open SignatureNativePrefixCheckedEndpointBoundaries (Clause Evidence Available same_written)
open SignatureNativeWrittenGuardedHead (install result motion reads_selected)
open SignatureNativeRawTapeCompiler (Head Resolver Tape compile readHead)
open RelativeMapHomotopy (endPosition)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} (site : Site P.paths (Scope.empty Clock.{u}))

private abbrev host := equalityHost.{u}
private abbrev point := SignatureNativeCheckedPointedUniverse.declaration site host
private abbrev pointed := SignatureNativeCheckedPointedUniverse.installed site host
private abbrev atPoint := SignatureNativeCheckedPointedUniverse.finish site host

private def codeRead : Read host (atPoint site) (.variable 1) :=
  Read.known (retained (point site)) (retainedMotion (point site))

private def requirements : Requirements (codeRead site).tree (codeRead site).leaves where
  naming := retainedNaming (point site)
  support := retainedSupport (point site)
  terminal := (retained_family (point site) (pointed site).terminal.obj).trans
    (SignatureNativePrefixDecodedDeclarationCertificates.fresh host site).terminal

private def side (selected : Bool) : WrittenFace Clock.{u} := ⟨single selected, .variable 0⟩
private def writtenFaces : List (WrittenFace Clock.{u}) := [side false, side true]

private def onSide (selected : Bool) : AtFace (motion := motion (codeRead site)) (result (codeRead site)) (side selected) :=
  sectionOnFace (retained (point site)) (retainedMotion (point site)) (single selected)
    (freshRead (point site)) (freshRead_section (point site))

private def reader : FaceResolver (motion := motion (codeRead site)) (result (codeRead site))
  | ⟨face, .variable 0⟩ => some (sectionOnFace (retained (point site)) (retainedMotion (point site)) face
      (freshRead (point site)) (freshRead_section (point site)))
  | _ => none

private def corners (left right : Clause (result (codeRead site)) (motion (codeRead site))) : Option (Evidence left right) := none

private theorem converts (selected : Bool) : host.identity.converts
    (onSide site selected).read.code (result (codeRead site)).code.name :=
  (retained_name (point site)).symm

private def checkedSide (selected : Bool) : Clause (result (codeRead site)) (motion (codeRead site)) :=
  Clause.ofRead (target := result (codeRead site)) (single selected) (onSide site selected).read
    (converts site selected) (onSide site selected).index

private def compiled : Compiled (motion := motion (codeRead site)) (result (codeRead site)) writtenFaces where
  checked := [checkedSide site false, checkedSide site true]
  origins := .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)
  overlap := .cons (by
      intro clause found
      cases found with
      | head => exact same_written (checkedSide site false) (checkedSide site true) rfl
      | tail _ later => cases later)
    (.cons (by intro _ found; cases found) .nil)

private theorem checks_faces : SignatureNativeRawGuardedBoundaryFrontend.checkFaces (result (codeRead site)) (reader site)
    writtenFaces = some ⟨(compiled site).checked, (compiled site).origins⟩ := by
  have lo := checkFace_replays (result (codeRead site)) (side false) (onSide site false) (converts site false)
  have hi := checkFace_replays (result (codeRead site)) (side true) (onSide site true) (converts site true)
  have lower : reader site (side false) = some (onSide site false) := rfl
  have upper : reader site (side true) = some (onSide site true) := rfl
  simp only [writtenFaces, SignatureNativeRawGuardedBoundaryFrontend.checkFaces, lower, upper,
    Option.bind_eq_bind, Option.bind_some, lo, hi]
  rfl

/-- The two written guards are accepted by the finite guard checker.
    The repeated original variable supplies its own corner equality. -/
theorem compiles_faces : SignatureNativeRawGuardedBoundaryFrontend.compile (result (codeRead site)) (reader site)
    (corners site) writtenFaces = some (compiled site) :=
  compile_replays (result (codeRead site)) (reader site) (corners site) (compiled site) (checks_faces site)
    (.cons (by intro clause found; cases found with | head => exact Or.inl rfl | tail _ later => cases later)
      (.cons (by intro _ found; cases found) .nil))

private abbrev installed := install (codeRead site) (requirements site) (compiled site)

inductive State (start : Site P.paths (Scope.empty Clock.{u})) :
    (Q : Prefix B) → {scope : Scope.{u}} → Site Q.paths scope → Type (u+3) where
  | ready : State start (pointed start) (atPoint start)
  | terminal (Q : Prefix B) {scope : Scope.{u}} (site : Site Q.paths scope) : State start Q site

private def resolver : Resolver B host where
  State {_ _} site' := State site _ site'
  queries _ := {
    positive := fun {_} _ {_ _} _ => none
    decoded := fun {_} _ {_ _} _ => none
    identity := fun {_} _ {_ _} _ => none }
  represented state code :=
    match state, code with
    | .ready, .variable 1 => SignatureNativeWrittenGuardedHead.compileHead (codeRead site) (requirements site)
      (reader site) (corners site) writtenFaces
    | _, _ => none
  codeLine _ _ _ := none
  advance _ head := .terminal head.next head.bound

private abbrev head : Head host (atPoint site) (.decode (.variable 1)) := .represented (installed site)
private abbrev tape := Tape.cons (head site) (.nil (head site).bound)

/-- The ordinary raw signature entry returns the actual head with the
    checker-generated boundary and its exact terminal lexical site. -/
theorem compiled_tape_exact : compile (resolver site) (atPoint site) .ready [.decode (.variable 1)] =
    some ⟨(head site).next, _, (head site).bound, tape site, .terminal (head site).next (head site).bound⟩ := by
  have chosen : readHead (resolver site) (site := atPoint site) .ready (.decode (.variable 1)) = some (head site) := by
    have read : (resolver site).represented (site := atPoint site) .ready (.variable 1) = some (installed site) := by
      exact congrArg (Option.map (install (codeRead site) (requirements site))) (compiles_faces site)
    exact SignatureNativeWrittenGuardedHead.raw_selects (resolver site) .ready (installed site) read
  exact (tape site).compile_replays (resolver site) .ready ⟨chosen, True.intro⟩

theorem compiles_head : (compile (resolver site) (atPoint site) .ready [.decode (.variable 1)]).isSome := by
  rw [compiled_tape_exact site]
  rfl

/-- The two guards constrain the actual installed dependent value to
    the original selected point, on every generalized cube. -/
theorem reads_signed_face (selected : Bool) (X : (head site).next.models.Obj) {d : Nat}
    (probe : ((atPoint site).input.space X.old).At d)
    (active : (single selected).Holds (((atPoint site).parameter.map X.old).apply probe)) :
    X.value.apply probe = ((freshRead (point site)).native.map X.old).apply probe := by
  cases selected with
  | false => exact reads_selected (codeRead site) (requirements site) (compiled site) X ⟨0, by change 0 < 2; decide⟩ probe active
  | true => exact reads_selected (codeRead site) (requirements site) (compiled site) X ⟨1, by change 1 < 2; decide⟩ probe active

def clockSite : Site (Prefix.native Clock.{u}).paths (Scope.empty Clock.{u}) where
  input := external (Prefix.native Clock.{u}).paths Clock.{u}
  generated := .fixed _
  parameter := Morphism.id _
  chart _ := Map.identityMap _
  over _ := rfl

/-- Both prescribed signs are active at actual probes of the installed
    field, including the terminal model of this concrete prefix. -/
theorem inhabited_signed_face (selected : Bool) :
    let model := (head clockSite).next.terminal.obj
    ∃ probe : ((atPoint clockSite).input.space model.old).At 0,
      (single selected).Holds (((atPoint clockSite).parameter.map model.old).apply probe) :=
  ⟨⟨endPosition selected⟩, (single_holds selected ⟨endPosition selected⟩).mpr rfl⟩

end
end NatCubical.Glue.Sections.SignatureNativeWrittenSignedTapeExample
