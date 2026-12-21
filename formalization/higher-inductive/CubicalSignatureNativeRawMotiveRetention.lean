import CubicalSignatureNativeRawMemberElimination
import CubicalSignatureNativeDecodedBinderReplay

namespace NatCubical.Glue.Sections.SignatureNativeRawMotiveRetention

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads rechecks)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixBasedMotiveSite (binder opened prior refl chart_old start_index)
open SignatureNativePrefixBasedContext (reflexivity_argument)
open SignatureNativePrefixExpressions (Morphism projection)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativeExpandedIntervalProofContinuation (weakeningRenaming)
open SignatureNativeRawMemberElimination (AtMotive readMotive readMotive_replays)

universe u

noncomputable section
set_option maxHeartbeats 1100000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {domain first earlier : RawTerm}
  (type : CodeRead host site domain) (start : Endpoint type first)

/-- The two local slots are those chosen by the original member-J
    checker. Their projection keeps the same external base. -/
def scopeChange : ScopeChange scope (scope.underMotive (binder type start)) where
  base := Map.identityMap scope.base
  rename := weakeningRenaming (ScopeWeakening.motive scope (binder type start))
  parameters := rfl

abbrev shift (source : RawTerm) := term (fun index => index + 2) source

variable (body : CodeRead host site earlier)
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits) (identity : Admits (Map.identityMap scope.base))

include converts external applications identity in
private theorem rechecked :
    ∃ moved : Term (scope.underMotive (binder type start)).total russellUniverse.{u},
      RawTerm.code host (scope.underMotive (binder type start)) (shift earlier) = some moved ∧
        moved.name = (binder type start).forget.thenMap body.code.name :=
  (rechecks converts external applications earlier (scopeChange type start) identity).code _ body.checked

private abbrev found := Classical.choose_spec (rechecked type start body converts external applications identity)

/-- Read an arbitrary previously interpreted native code under the
    endpoint and proof binders. Its native index moves along the
    actual opened arity projection. -/
def retained : CodeRead host (opened type start) (shift earlier) where
  code := Classical.choose (rechecked type start body converts external applications identity)
  checked := (found type start body converts external applications identity).1
  index := (prior type start).thenMap body.index
  agrees X :=
    (congrArg ((opened type start).chart X).thenMap (found type start body converts external applications identity).2).trans
      ((congrArg (fun map => map.thenMap body.code.name) (chart_old type start X)).trans
        (congrArg ((prior type start).map X).thenMap (body.agrees X)))

theorem retained_name :
    (retained type start body converts external applications identity).code.name =
      (binder type start).forget.thenMap body.code.name :=
  (found type start body converts external applications identity).2

/-- Substituting the original reflexive proof into the retained motive
    retains the entire earlier native result index. -/
theorem at_reflexivity :
    (refl type start).thenMap (retained type start body converts external applications identity).index = body.index := by
  calc
    _ = ((refl type start).thenMap (prior type start)).thenMap body.index :=
      Morphism.ext (funext fun _ => rfl)
    _ = (Morphism.id site.input).thenMap body.index :=
      congrArg (fun map => map.thenMap body.index)
        (reflexivity_argument (projection P.paths) type.index start.value (start_index type start))
    _ = _ := Morphism.ext (funext fun _ => rfl)

variable {method : RawTerm} (value : Member host site method) (same : value.index = body.index)

/-- The existing method is checked at the native reflexivity
    substitution of the actual retained motive. -/
def prepared : AtMotive (motive := shift earlier) (method := method) type start :=
  ⟨retained type start body converts external applications identity, value,
    same.trans (at_reflexivity type start body converts external applications identity).symm⟩

theorem prepared_replays :
    readMotive type start (retained type start body converts external applications identity) value =
      some (prepared type start body converts external applications identity value same) :=
  readMotive_replays type start (prepared type start body converts external applications identity value same)

end
end NatCubical.Glue.Sections.SignatureNativeRawMotiveRetention
