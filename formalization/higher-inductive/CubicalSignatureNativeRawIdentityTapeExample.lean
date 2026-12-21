import CubicalSignatureNativeRawReflexivity
import CubicalSignatureNativeRawApplicationFrontend
import CubicalSignatureNativeCheckedPointedLoop
import CubicalSignatureNativeCheckedTorus

namespace NatCubical.Glue.Sections.SignatureNativeRawIdentityTapeExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedTorus (equalityHost)
open SignatureNativePrefixGuardedFieldReference (retained retainedMotion retainedNaming retainedSupport retainedThin selected freshRead freshRead_section)
open SignatureNativePrefixMemberIdentityPathNames (meaningPaths)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativeRawCodeFrontend (Read CodeSlots)
open SignatureNativeRawMemberIdentity (SectionRead readFrom represented)
open SignatureNativeRawTapeCompiler (Represented Resolver Head Tape compile readHead)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)

private abbrev host := equalityHost.{u}
private abbrev point := SignatureNativeCheckedPointedUniverse.declaration site host
private abbrev pointed := SignatureNativeCheckedPointedUniverse.installed site host
private abbrev atPoint := SignatureNativeCheckedPointedUniverse.finish site host

private abbrev code := retained (point site)
private abbrev motion := retainedMotion (point site)
private abbrev source := RawTerm.memberIdentity (.variable 1) (.variable 0) (.variable 0)

def earlierPoint : SectionRead (code site) (motion site) (.variable 0) :=
  ⟨freshRead (point site), freshRead_section (point site)⟩

private abbrev actual := selected (point site) rfl

/-- The result of the raw identity check uses the original fresh point
    and its shifted type. Both occurrences go through host conversion. -/
theorem identity_read : (readFrom (code site) (motion site) (earlierPoint site) (earlierPoint site)).isSome := by
  have ordinary : (host.atMember (code site).code (earlierPoint site).value.lexical).isSome := by
    have reached := (actual site).selected
    change host.atMember (code site).code (earlierPoint site).value.lexical = some (actual site).member at reached
    rw [reached]
    rfl
  obtain ⟨member, found⟩ := Option.isSome_iff_exists.mp ((earlierPoint site).select_exact.mpr ordinary)
  unfold readFrom
  rw [found]
  rfl

private abbrev outputType := SignatureNativePrefixMemberIdentitySemantics.meaning (code site) (motion site) (actual site) (actual site)
private abbrev outputMotion := (meaningPaths (code site) (motion site) (actual site) (actual site) (retainedNaming (point site))).1

private def installed : Represented host (atPoint site) source :=
  represented (code site) (motion site) (actual site) (actual site) (retainedNaming (point site))
    (retainedSupport (point site)) (retainedThin (point site)) (Boundary.unconstrained (outputType site) (outputMotion site))

/-- The written reflexivity proof of this point is a strict native
    member at the automatically formed identity, including its whole cube. -/
def reflexivePoint := SignatureNativeRawReflexivity.interpreted (code site) (motion site) (actual site)

private inductive State (beginning : Site P.paths scope) :
    (Q : Prefix B) → {atScope : Scope.{u}} → Site Q.paths atScope → Type (u+3) where
  | ready : State beginning (pointed beginning) (atPoint beginning)
  | terminal (Q : Prefix B) {atScope : Scope.{u}} (site : Site Q.paths atScope) : State beginning Q site

private def resolver : Resolver B host where
  State {_ _} next := State site _ next
  queries _ := {
    positive := fun {_} _ {_ _} _ => none
    decoded := fun {_} _ {_ _} _ => none
    identity := fun {_} _ {_ _} _ => none }
  represented state code :=
    match state, code with
    | .ready, .memberIdentity (.variable 1) (.variable 0) (.variable 0) => some (installed site)
    | _, _ => none
  codeLine _ _ _ := none
  advance _ head := .terminal head.next head.bound

private abbrev head : Head host (atPoint site) (.decode source) := .represented (installed site)

/-- The ordinary signature compiler installs the universe-and-point
    loop declaration from its raw identity rather than an annotated head. -/
theorem raw_loop_compiles : (compile (resolver site) (atPoint site) .ready [.decode source]).isSome := by
  let tape := Tape.cons (head site) (.nil (head site).bound)
  have selected : readHead (resolver site) (site := atPoint site) .ready (.decode source) = some (head site) := rfl
  rw [tape.compile_replays (resolver site) .ready ⟨selected, True.intro⟩]
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeRawIdentityTapeExample
