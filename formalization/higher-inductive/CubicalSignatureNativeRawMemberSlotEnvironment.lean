import CubicalSignatureNativeRawMemberSlotTransport
import CubicalSignatureNativeDecodedBinderReplay
import CubicalSignatureNativeDecodedProofContinuation

namespace NatCubical.Glue.Sections.SignatureNativeRawMemberSlotEnvironment

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawSignature)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativeRawTapeCompiler (Tape Head Represented)
open SignatureNativeRawMemberSlotTransport (MemberRead afterTape)
open SignatureNativeDecodedProofContinuation (retained retainedMotion freshSection)
open SignatureNativeDecodedBinderReplay (codes shift)
open SignatureNativeExpandedIntervalProofContinuation (weakeningRenaming)

universe u

noncomputable section

/-- The member side of the native lexical environment at a reached site. -/
structure Slots {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
    (host : Host.{u}) (site : Site P.paths scope) where
  memberAt : (slot : Nat) → Option (MemberRead host site (.variable slot))

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : Admits (Map.identityMap scope.base))

def empty {K : Context.{u}} (site : Site P.paths (Scope.empty K)) : Slots host site :=
  ⟨fun _ => none⟩

section External

variable (domain : Fibrant.{u+1,u} scope.base)

private def externalChange : ScopeChange scope (scope.underExternal domain) where
  base := domain.family.projection
  rename := weakeningRenaming (ScopeWeakening.external scope domain)
  parameters := Map.equal_of_apply_eq fun point => (domain.family.reindexFamilyMap scope.parameters).over point

private def externalSubstitution : Substitution (site.externalBinder domain) site :=
  ⟨oldInput site.parameter domain, (domain.reindex scope.parameters).family.projection, site.external_chart_old domain⟩

private def carriedExternal {slot : Nat} (prior : MemberRead host site (.variable slot))
    (admitted : Admits domain.family.projection) : MemberRead host (site.externalBinder domain) (.variable slot) :=
  SignatureNativeRawMemberSlotTransport.reindex prior (externalChange domain) (externalSubstitution domain) rfl
    converts external applications admitted

/-- An external product keeps the original member addresses. The
    retained readings use the actual external and native projections. -/
def externalBinder (slots : Slots host site) (admitted : Admits domain.family.projection) :
    Slots host (site.externalBinder domain) :=
  ⟨fun slot => (slots.memberAt slot).map (fun prior => carriedExternal converts external applications domain prior admitted)⟩

theorem externalBinder_replays (slots : Slots host site) (admitted : Admits domain.family.projection)
    {slot : Nat} {prior : MemberRead host site (.variable slot)} (found : slots.memberAt slot = some prior) :
    (externalBinder converts external applications domain slots admitted).memberAt slot =
      some (carriedExternal converts external applications domain prior admitted) :=
  congrArg (Option.map (fun prior => carriedExternal converts external applications domain prior admitted)) found

end External

section Step

variable {written : SignatureKaposiKovacsSyntax.RawType} (head : Head host site written)

private def single : Tape host site [written] head.bound :=
  .cons head (.nil _)

private def carry {slot : Nat} (prior : MemberRead host site (.variable slot)) :
    MemberRead host head.bound (.variable (slot + 1)) :=
  afterTape (single head) prior converts external applications identity

variable {source : RawTerm} (accepted : Represented host site source)

private abbrev fieldReplay :=
  codes host (.decoded accepted.tree.evaluate.code) converts external applications identity source

/-- The actual guarded installation provides variable zero using its
    own whole constructor value. The written code read is synthesized
    in the reached scope by structural weakening. -/
def fresh : MemberRead host (Head.represented accepted).bound (.variable 0) where
  typeSource := shift source
  type := retained accepted.declaration (fieldReplay converts external applications identity accepted)
  paths := retainedMotion accepted.declaration (fieldReplay converts external applications identity accepted)
  sectionRead := freshSection accepted.declaration (fieldReplay converts external applications identity accepted)

variable (slots : Slots host site)

/-- An installed represented declaration contributes its actual fresh
    member. Every earlier interpreted member moves to its successor
    address along the real one-step tape. -/
def advance : Slots host head.bound where
  memberAt
    | 0 =>
      match head with
      | .represented accepted => some (fresh converts external applications identity accepted)
      | _ => none
    | slot + 1 =>
      (slots.memberAt slot).map (carry converts external applications identity head)

theorem advance_older (slot : Nat) :
    (advance converts external applications identity head slots).memberAt (slot + 1) =
      (slots.memberAt slot).map (carry converts external applications identity head) := rfl

theorem advance_fresh :
    (advance converts external applications identity (Head.represented accepted) slots).memberAt 0 =
      some (fresh converts external applications identity accepted) := rfl

end Step

section Tape

variable {Q : Prefix B} {final : Scope.{u}} {finish : Site Q.paths final} {written : RawSignature}

/-- Build the entire member table from an actual installed telescope,
    preserving the semantic scope carried by the original tape. -/
def run : {P Q : Prefix B} → {scope final : Scope.{u}} → {site : Site P.paths scope} →
    {finish : Site Q.paths final} → {written : RawSignature} → Tape host site written finish →
    Admits (Map.identityMap scope.base) → Slots host site → Slots host finish
  | _, _, _, _, _, _, _, .nil _, _, table => table
  | _, _, _, _, _, _, _, .cons installed tail, admissible, table =>
    run tail admissible (advance converts external applications admissible installed table)
termination_by structural _ _ _ _ _ _ _ tape _ _ => tape

theorem run_older (tape : Tape host site written finish) (slots : Slots host site)
    {slot : Nat} {before : MemberRead host site (.variable slot)} (present : slots.memberAt slot = some before) :
    ((run converts external applications tape identity slots).memberAt (slot + written.length)).isSome := by
  induction tape generalizing slot with
  | nil _ => simp only [run, List.length_nil, Nat.add_zero, present, Option.isSome_some]
  | @cons _ _ _ _ _ _ _ tail installed _ rest =>
    have address : slot + (tail.length + 1) = (slot + 1) + tail.length :=
      (Nat.add_assoc slot tail.length 1).symm.trans (Nat.add_right_comm slot tail.length 1)
    rw [List.length_cons, address]
    exact rest identity (advance converts external applications identity installed slots)
      (slot := slot + 1) (before := carry converts external applications identity installed before)
      (by simp only [advance_older, present, Option.map_some])

/-- A guarded field introduced anywhere in the prefix remains available
    at its exact later index through every installed suffix. -/
theorem run_fresh {source : RawTerm} {accepted : Represented host site source}
    (tail : Tape host (Head.represented accepted).bound written finish) (slots : Slots host site) :
    ((run converts external applications (.cons (.represented accepted) tail) identity slots).memberAt written.length).isSome := by
  let table := advance converts external applications identity (Head.represented accepted) slots
  let first := fresh converts external applications identity accepted
  have found : table.memberAt 0 = some first := rfl
  have result := run_older (site := (Head.represented accepted).bound)
    converts external applications identity tail table (slot := 0) (before := first) found
  change ((run converts external applications tail identity table).memberAt written.length).isSome
  exact (congrArg (fun index => ((run converts external applications tail identity table).memberAt index).isSome)
    (Nat.zero_add written.length)).symm.trans result

end Tape

end
end NatCubical.Glue.Sections.SignatureNativeRawMemberSlotEnvironment
