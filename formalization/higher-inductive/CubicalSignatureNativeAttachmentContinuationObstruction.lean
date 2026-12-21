import CubicalSignatureNativeAttachmentLexicalContinuation

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentContinuationObstruction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedGuardedTelescope (Stage CheckedHead Continuation rule installed)
open SignatureNativePrefixProductSpineSections (applyGraph)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u v

noncomputable section

variable {B : Context.{u}} (stage : Stage (B := B)) {scope : Scope.{u}}
  (site : Site stage.old.paths scope) {host : Host.{u}} {written : RawType} {formed : TypeForm scope.total}
  (head : CheckedHead.{u,v} host site written formed) (continuation : Continuation stage site head)
  (X : (installed head).models.Obj)
  (keep : Map (site.input.space X.old) (continuation.site.input.space X))
  (reads : keep.thenMap (continuation.arguments.map X) = Map.identityMap _)

private abbrev retained := keep.thenMap (continuation.site.chart X)
private abbrev fresh := Section.fresh (original := scope) formed

private theorem fresh_over :
    (fresh (scope := scope) (formed := formed)).term.name.thenMap formed.formed.projection =
      baseProjection (scope := scope) formed :=
  Map.equal_of_apply_eq (fresh (scope := scope) (formed := formed)).over

private def chosen : Graph formed (site.chart X.old) where
  value := (retained stage site head continuation X keep).thenMap (fresh (scope := scope) (formed := formed)).term.name
  over :=
    (congrArg (retained stage site head continuation X keep).thenMap (fresh_over (scope := scope) (formed := formed))).trans
      ((congrArg keep.thenMap (continuation.lexical X)).trans
        (congrArg (fun map => map.thenMap (site.chart X.old)) reads))

private abbrev kernel := Russell.decodeFibrant head.named.code.name
private abbrev chart := head.terminalSite.chart X.old

private abbrev checkedValue := applyGraph head.opened X.old (chosen stage site head continuation X keep reads)

private theorem family_eq :
    (kernel stage site head).reindex (chart stage site head X) = (head.seed.family X.old).reindex ((rule head).result.map X.old) :=
  (Russell.decodeFibrant_reindex _ _).trans (head.named.decoded X.old)

private theorem retype_over {A : Context.{u}} {P Q : Fibrant.{u+1,u} A} (same : P = Q) {d : Nat}
    (point : P.family.total.At d) : Q.family.projection.apply ((readSame same.symm).apply point) = P.family.projection.apply point := by
  cases same
  rfl

/-- A continuation retaining every original root argument necessarily
    supplies an earlier seed member at every actual terminal probe.
    This holds even when arbitrary products precede the decoded result. -/
def terminalMember {d : Nat} (probe : ((rule head).input.space X.old).At d) :
    {value : (head.seed.family X.old).family.total.At d //
      (head.seed.family X.old).family.projection.apply value = ((rule head).result.map X.old).apply probe} := by
  let opening := checkedValue stage site head continuation X keep reads
  let lexical := (kernel stage site head).family.reindexLift (chart stage site head X)
  let named := lexical.lift probe (opening.value.apply probe)
    (congrArg (fun map => map.apply probe) opening.over)
  let changed := (readSame (family_eq stage site head X).symm).apply named
  let wider := (head.seed.family X.old).family.reindexFamilyMap ((rule head).result.map X.old)
  exact ⟨wider.value.apply changed, (wider.over changed).trans
    (congrArg ((rule head).result.map X.old).apply
      ((retype_over (family_eq stage site head X) named).trans (lexical.lift_parameter _ _ _)))⟩

include continuation keep reads in
/-- A newly selected value in an enlarged display cannot be read by
    the unchanged lexical code at any reached empty earlier fibre. -/
theorem empty_fibre {d : Nat} (probe : ((rule head).input.space X.old).At d)
    (empty : ∀ value : (head.seed.family X.old).family.total.At d,
      (head.seed.family X.old).family.projection.apply value = ((rule head).result.map X.old).apply probe → False) :
    False :=
  let selected := terminalMember stage site head continuation X keep reads probe
  empty selected.val selected.property

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentContinuationObstruction
