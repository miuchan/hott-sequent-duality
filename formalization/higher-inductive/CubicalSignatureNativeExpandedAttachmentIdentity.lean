import CubicalSignatureNativeExpandedAttachmentIdentitySupport

namespace NatCubical.Glue.Sections.SignatureNativeExpandedAttachmentIdentity

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixExpressions (Morphism)
open SignatureLexicalChartReindex (observeMember)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (CheckedHead installed)
open SignatureNativeExpandedAttachmentSite (memberSite expandedMeaning expandedMeaning_motion)
open SignatureNativeExpandedAttachmentDownstream (Reflexive identitySource selectedMember reflexivityValue)
open SignatureNativeExpandedAttachmentIdentitySupport (naming matching thin)
open SignatureNativePrefixMemberIdentitySemantics (meaning)
open SignatureNativePrefixMemberIdentityPathNames (meaningPaths)
open SignatureNativePrefixGuardedEndpointSource (Boundary fresh fresh_reads)
open SignatureNativeRawMemberIdentity (represented)
open SignatureNativeRawTapeCompiler (Represented Resolver Head Tape compile readHead)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)
  (reflexive : Reflexive host)

private abbrev operand := expandedMeaning head
private abbrev motion := expandedMeaning_motion head
private abbrev point := selectedMember head reflexive

abbrev identity := meaning (operand head) (motion head) (point head reflexive) (point head reflexive)
abbrev identityMotion :=
  (meaningPaths (operand head) (motion head) (point head reflexive) (point head reflexive) (naming head)).1

variable (supported : P.Supported head.result)

/-- The next checked declaration builds its native prefix from the
    actual enlarged attachment rather than the previous seed family. -/
def declaration : Represented host (memberSite head) identitySource :=
  represented (operand head) (motion head) (point head reflexive) (point head reflexive) (naming head)
    (matching head supported) (thin head) (Boundary.unconstrained (identity head reflexive) (identityMotion head reflexive))

abbrev rawHead : Head host (memberSite head) (.decode identitySource) := .represented (declaration head reflexive supported)

abbrev next := (rawHead head reflexive supported).next
abbrev continuation := (rawHead head reflexive supported).bound

private inductive State (prior : Site (installed head).paths (SignatureNativeExpandedAttachmentSite.memberScope head)) :
    (Q : Prefix B) → {atScope : Scope.{u}} → Site Q.paths atScope → Type (u+3) where
  | ready : State prior (installed head) prior
  | terminal (Q : Prefix B) {atScope : Scope.{u}} (start : Site Q.paths atScope) : State prior Q start

def resolver : Resolver B host where
  State {_ _} start := State head (memberSite head) _ start
  queries _ := {
    positive := fun {_} _ {_ _} _ => none
    decoded := fun {_} _ {_ _} _ => none
    identity := fun {_} _ {_ _} _ => none }
  represented state code :=
    match state, code with
    | .ready, .memberIdentity (.variable 1) (.variable 0) (.variable 0) => some (declaration head reflexive supported)
    | _, _ => none
  codeLine _ _ _ := none
  advance _ result := .terminal result.next result.bound

abbrev start : (resolver head reflexive supported).State (memberSite head) := .ready

/-- The ordinary raw driver runs on the exact newly opened lexical
    scope and reaches the next native prefix and all its chosen charts. -/
theorem compiles :
    (compile (resolver head reflexive supported) (memberSite head) (start head reflexive supported)
      [.decode identitySource]).isSome := by
  let tape := Tape.cons (rawHead head reflexive supported) (.nil (continuation head reflexive supported))
  have selected : readHead (resolver head reflexive supported) (site := memberSite head) .ready
      (.decode identitySource) = some (rawHead head reflexive supported) := rfl
  rw [tape.compile_replays (resolver head reflexive supported) .ready ⟨selected, True.intro⟩]
  rfl

private abbrev reflexiveSection := (reflexivityValue head reflexive).value.native

/-- Every actual installed model has its reflexive extension at the
    newly written identity, with no point chosen in the previous code. -/
def atReflexivity (X : (installed head).models.Obj) : (next head reflexive supported).models.Obj where
  old := X
  value := (reflexiveSection head reflexive).map X
  over := congrArg (fun map : Morphism (memberSite head).input (memberSite head).input => map.map X)
    (reflexivityValue head reflexive).sectionAt
  onBoundary := Map.equal_of_apply_eq fun argument => (Extent.empty_elim argument.property).elim

/-- The fresh variable at the actual native next site observes the
    entire original reflexivity proof, including the underlying cube. -/
theorem reads_reflexivity (X : (installed head).models.Obj) :
    ((continuation head reflexive supported).chart (atReflexivity head reflexive supported X)).thenMap
      (observeMember (fresh (identity head reflexive))) =
      ((memberSite head).chart X).thenMap (observeMember (reflexivityValue head reflexive).value.member) :=
  (fresh_reads (declaration head reflexive supported).declaration (atReflexivity head reflexive supported X)).trans
    ((reflexivityValue head reflexive).value.observes X).symm

end
end NatCubical.Glue.Sections.SignatureNativeExpandedAttachmentIdentity
