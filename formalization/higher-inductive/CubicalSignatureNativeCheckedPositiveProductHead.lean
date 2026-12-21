import CubicalSignatureNativeCheckedMixedTelescope
import CubicalSignatureNativePrefixProductBinderSections

namespace NatCubical.Glue.Sections.SignatureNativeCheckedPositiveProductHead

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm RawSignature checkSignature)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedTelescope (Telescope)
open SignatureNativeCheckedMixedTelescope (Checked)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration next weakenSite freshValue)
open SignatureNativePrefixGuardedEndpoints (weakenMap weakenMotions weakenEndpoint)
open SignatureNativePrefixDecodedMemberSites (lexicalDisplay)
open SignatureNativePrefixProductBinderSections (positiveSite bindPositive positive_checked checked_head)
open SignatureNativePrefixExpressions (Morphism)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {scope : Scope.{u}} {host : Host.{u}}
  {site : Site old.paths scope} {domainSource bodySource : RawTerm}
  (domain : CodeRead host site domainSource)
  {code : Meaning host (positiveSite domain) bodySource} {motion : Motions code.endpoint}
  {boundary : Boundary code motion} (chosen : Declaration code motion boundary)

abbrev earlier := weakenSite chosen site

/-- The decoded positive argument is the original selected member of the
    old carrier, identified along the guard-prefix forgetful map. -/
def retainedDomain : CodeRead host (earlier domain chosen) domainSource where
  code := domain.code
  checked := domain.checked
  index := weakenMap boundary.rule chosen.naming domain.index
  agrees X := domain.agrees X.old

abbrev bodyType := TypeForm.decoded code.code

abbrev formation := TypeForm.inductiveProduct domain.code (bodyType domain (code := code))

abbrev finish := scope.bind (formation domain (code := code))

/-- Evaluation is the actual selected guarded value and the original
    decoded lexical projection at the positively opened argument. -/
def selectedBody (X : (next chosen).models.Obj) :
    Graph (bodyType domain (code := code)) ((positiveSite (retainedDomain domain chosen)).chart X) where
  value := X.value.thenMap (lexicalDisplay code X.old).value
  over := Map.equal_of_apply_eq fun point =>
    ((lexicalDisplay code X.old).over (X.value.apply point)).trans
      (congrArg ((positiveSite domain).chart X.old).apply (congrArg (fun map => map.apply point) X.over))

/-- Curry the actual installed body at its original positive-domain
    chart into the fresh positive-product slot of the written declaration. -/
def bind : Site (next chosen).paths (finish domain (code := code)) :=
  bindPositive (retainedDomain domain chosen) (bodyType domain (code := code)) (selectedBody domain chosen)

/-- The native evaluation of carried arguments is the original chosen
    field, including on the entire moving positive argument. -/
abbrev evaluate := freshValue chosen

theorem evaluate_natural {X Y : (next chosen).models.Obj} (f : (next chosen).models.Hom X Y) :
    ((evaluate domain chosen).map X).thenMap
      ((SignatureNativePrefixEndpointTotals.total (weakenEndpoint boundary.rule chosen.naming code.endpoint)
        (weakenMotions boundary.rule chosen.naming motion)).change f) =
      ((positiveSite (retainedDomain domain chosen)).input.change f).thenMap
        ((evaluate domain chosen).map Y) :=
  (evaluate domain chosen).natural f

theorem evaluate_motion {X Y : (next chosen).models.Obj} (f : (next chosen).models.Hom X Y) :
    ((evaluate domain chosen).map ((next chosen).paths f).apex).thenMap
      ((weakenMotions boundary.rule chosen.naming motion).value f) =
      ((positiveSite (retainedDomain domain chosen)).input.motion f).thenMap
        (applyPaths ((evaluate domain chosen).map Y)) :=
  (evaluate domain chosen).preserves f

/-- One actual guarded layer interprets the positive product of
    decoded bodies at every positively opened argument. -/
def modelHead : Telescope old (next chosen) :=
  .endpointGuard boundary.rule chosen.naming chosen.fibres (old.generated_supported (positiveSite domain).generated)
    chosen.support (.endAt _)

theorem modelHead_length : (modelHead domain chosen).length = 1 := rfl

theorem formation_checked :
    RawType.Derives host scope (.positiveProduct domainSource (.decode bodySource)) (formation domain (code := code)) :=
  positive_checked domain (bodyType domain (code := code)) (.decode code.checked)

section Tail

variable {terminal : Prefix B} {endScope : Scope.{u}} {destination : Site terminal.paths endScope}
  {rest : RawSignature} (tail : Checked host (bind domain chosen) rest destination)

def models : Telescope old terminal := (modelHead domain chosen).append tail.models

theorem models_length :
    (models domain chosen tail).length = (.positiveProduct domainSource (.decode bodySource) :: rest).length := by
  change tail.models.length + 1 = rest.length + 1
  rw [tail.length]

include tail in
theorem replay : checkSignature host scope (.positiveProduct domainSource (.decode bodySource) :: rest) = some endScope :=
  (checked_head (formation_checked domain (code := code)) rest).trans tail.checks

end Tail
end
end NatCubical.Glue.Sections.SignatureNativeCheckedPositiveProductHead
