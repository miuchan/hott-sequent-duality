import CubicalSignatureNativeScopedCodeJClosure
import CubicalSignatureNativeReboundProductLexical

namespace NatCubical.Glue.Sections.SignatureNativeScopedReboundProductCut

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativeLocalLexicalFrame (LocalMember)
open SignatureNativeScopedCodeJClosure (ScopedResult)
open SignatureNativeReboundProductLexical (Origin)
open SignatureNativeReboundInfinitaryMember (Generic)
open SignatureNativeRawSmallApplicationRead (Selected)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host lexicalHost : Host.{u}} {scope : Scope.{u}}
  {site : SignatureNativePrefixLexicalSites.Site P.paths scope} {chosen : Selection site}
  (bound : LocalMember chosen) (written : RawTerm) (translate : RawTerm → RawTerm)
  {source : RawTerm} (origin : Origin lexicalHost bound.frame.scope source bound.code)
  {token : Nat} (original : Selected host scope written token)

private abbrev rebound := bound.bind written translate

/-- Keep the actual checker that accepted the fresh cut, together with
    its comparison to the original written cut at the root selection. -/
structure Read where
  fresh : Origin.Native (site := (rebound bound written translate).supportedSite) origin token
  same : ∀ X, (chosen.select X).thenMap (((rebound bound written translate).chart X).thenMap
    (observeMember fresh.cut.selected.member)) = (site.chart X).thenMap (observeMember original.member)

namespace Read

variable {bound written translate origin original} (read : Read bound written translate origin original)

private theorem type_name (X : P.models.Obj) : (read.fresh.value.family.family X).classify =
    ((rebound bound written translate).chart X).thenMap read.fresh.cut.selected.code := by
  apply Map.equal_of_apply_eq
  intro d point
  let family := read.fresh.value.family.family X
  let value := (read.fresh.value.value.map X).apply point
  let lexical := ((rebound bound written translate).chart X).apply point
  let member := read.fresh.cut.selected.member
  have indexed : family.family.projection.apply value = point :=
    congrArg (fun map => (map.map X).apply point) read.fresh.value.over
  have observed := congrArg (fun map => Russell.decoded.projection.apply (map.apply point)) (read.fresh.observes X)
  exact (congrArg family.classify.apply indexed.symm).trans
    (((Russell.classifyTotal family).over value).symm.trans
      (observed.trans (congrArg read.fresh.cut.selected.code.apply (member.atParameter lexical))))

/-- Close at the original occurrence while retaining the application
    value and type in the new frame, without a further resolution. -/
def close : ScopedResult host site (.infinitaryApply written token) where
  chosen := chosen
  localValue := ⟨rebound bound written translate, Term.named read.fresh.cut.selected.code,
    read.fresh.value, read.type_name⟩
  code := original.code
  member := original.member
  checked := by rw [original.checked]; rfl
  observes X := (congrArg (chosen.select X).thenMap (read.fresh.observes X)).trans (read.same X)

end Read

def read (packet : Generic bound.frame.supportedSite) : Option (Read bound written translate origin original) := by
  classical
  exact (origin.readNative (packet.bind written translate) token).bind fun fresh =>
    if same : ∀ X, (chosen.select X).thenMap (((rebound bound written translate).chart X).thenMap
        (observeMember fresh.cut.selected.member)) = (site.chart X).thenMap (observeMember original.member) then
      some ⟨fresh, same⟩
    else none

theorem read_replays (packet : Generic bound.frame.supportedSite)
    {fresh : Origin.Native (site := (rebound bound written translate).supportedSite) origin token}
    (checked : origin.readNative (packet.bind written translate) token = some fresh)
    (same : ∀ X, (chosen.select X).thenMap (((rebound bound written translate).chart X).thenMap
        (observeMember fresh.cut.selected.member)) = (site.chart X).thenMap (observeMember original.member)) :
    read bound written translate origin original packet = some ⟨fresh, same⟩ := by
  classical
  rw [read, checked, Option.bind_some, dite_eq_left same]

end
end NatCubical.Glue.Sections.SignatureNativeScopedReboundProductCut
