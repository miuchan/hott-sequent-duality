import CubicalSignatureNativeExpandedAttachmentIdentitySupport

namespace NatCubical.Glue.Sections.SignatureNativeExpandedEndpointIdentity

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead installed)
open SignatureNativeExpandedAttachmentSite (memberSite memberScope expandedMeaning expandedMeaning_motion)
open SignatureNativeExpandedAttachmentIdentitySupport (naming matching thin)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember meaning)
open SignatureNativePrefixMemberIdentityPathNames (meaningPaths)
open SignatureNativePrefixGuardedEndpointSource (Boundary)
open SignatureNativeRawMemberIdentity (represented)
open SignatureNativeRawTapeCompiler (Represented Resolver Result Head Tape compile readHead)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)
  {first last : RawTerm}
  (lower : SelectedMember (expandedMeaning head) (expandedMeaning_motion head) first)
  (upper : SelectedMember (expandedMeaning head) (expandedMeaning_motion head) last)

abbrev identitySource (first last : RawTerm) := RawTerm.memberIdentity (.variable 1) first last

abbrev identity := meaning (expandedMeaning head) (expandedMeaning_motion head) lower upper

abbrev identityMotion :=
  (meaningPaths (expandedMeaning head) (expandedMeaning_motion head) lower upper (naming head)).1

variable (supported : P.Supported head.result)

/-- Both original endpoint readings are installed in the actual
    expanded display. Neither reading is forced to be the selected point. -/
def declaration : Represented host (memberSite head) (identitySource first last) :=
  represented (expandedMeaning head) (expandedMeaning_motion head) lower upper (naming head)
    (matching head supported) (thin head) (Boundary.unconstrained (identity head lower upper) (identityMotion head lower upper))

abbrev rawHead : Head host (memberSite head) (.decode (identitySource first last)) :=
  .represented (declaration head lower upper supported)

abbrev next := (rawHead head lower upper supported).next
abbrev continuation := (rawHead head lower upper supported).bound

variable (source : RawTerm) in
private def lookup : Option (Represented host (memberSite head) source) := by
  classical
  exact if same : identitySource first last = source then some (same ▸ declaration head lower upper supported) else none

private theorem lookup_exact :
    lookup head lower upper supported (identitySource first last) = some (declaration head lower upper supported) := by
  simp [lookup]

private inductive State (prior : Site (installed head).paths (memberScope head)) :
    (Q : Prefix B) → {atScope : Scope.{u}} → Site Q.paths atScope → Type (u+3) where
  | ready : State prior (installed head) prior
  | terminal (Q : Prefix B) {atScope : Scope.{u}} (start : Site Q.paths atScope) : State prior Q start

def resolver : Resolver B host where
  State {_ _} start := State head (memberSite head) _ start
  queries _ := {
    positive := fun {_} _ {_ _} _ => none
    decoded := fun {_} _ {_ _} _ => none
    identity := fun {_} _ {_ _} _ => none }
  represented state source :=
    match state with
    | .ready => lookup head lower upper supported source
    | .terminal _ _ => none
  codeLine _ _ _ := none
  advance _ result := .terminal result.next result.bound

abbrev start : (resolver head lower upper supported).State (memberSite head) := .ready

private def tape : Tape host (memberSite head) [.decode (identitySource first last)] (continuation head lower upper supported) :=
  Tape.cons (rawHead head lower upper supported) (.nil (continuation head lower upper supported))

/-- The ordinary driver checks the original written identity with
    its two independent operands and reaches the literal next site. -/
def compiled : Result (resolver head lower upper supported) (memberSite head) [.decode (identitySource first last)] where
  finalPrefix := next head lower upper supported
  finalScope := (memberScope head).bind (rawHead head lower upper supported).formation
  finalSite := continuation head lower upper supported
  tape := tape head lower upper supported
  state := (tape head lower upper supported).finalState (resolver head lower upper supported) (start head lower upper supported)

theorem compiles :
    compile (resolver head lower upper supported) (memberSite head) (start head lower upper supported)
      [.decode (identitySource first last)] = some (compiled head lower upper supported) :=
  (tape head lower upper supported).compile_replays (resolver head lower upper supported) (start head lower upper supported)
    ⟨by simp [readHead, resolver, lookup_exact, start, identitySource], True.intro⟩

end
end NatCubical.Glue.Sections.SignatureNativeExpandedEndpointIdentity
