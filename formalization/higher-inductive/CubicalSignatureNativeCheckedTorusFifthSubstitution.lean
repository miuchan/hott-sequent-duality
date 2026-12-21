import CubicalSignatureNativeCheckedTorusFifthLocal

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthSubstitution

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive)
open SignatureNativeCheckedTorusProofNames (RawSectionAt reconstructAt squaresFromRawAt nameAt_reads)
open SignatureNativeTorusSquareDecode (identity)
open SignatureNativeTorusActualMotive (checked_composition)
open SignatureNativeCheckedTorusFifthLocal (interpret)
open SignatureLexicalChartReindex (observeMember decodedMap_observe MemberChart)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {S T : Context.{u}} (reader : PrefixRead host scope)
  (site : Map T scope.total) (change : Map S T) (raw : RawSectionAt reader site)
  (converts : Reflexive host)

/-- Restrict an actual raw torus section along a natural map of
    evaluated arities, keeping all signed and exterior data. -/
def pull : RawSectionAt reader (change.thenMap site) :=
  ⟨change.thenMap raw.value, fun point => raw.over (change.apply point)⟩

/-- The original code is the actual check of the same written fifth
    declaration, regardless of the chosen probe of the model. -/
theorem original_code :
    (reconstructAt reader (change.thenMap site) (pull reader site change raw) converts).1 =
      (reconstructAt reader site raw converts).1 := rfl

private abbrev selected (side : Bool) := Classical.choice (checked_composition reader side converts)

private abbrev code := (identity reader (selected reader converts false).output (selected reader converts true).output).code

/-- Reconstructing the fifth member commutes with exterior change
    on its entire lexical payload. -/
theorem named_payload :
    (reconstructAt reader (change.thenMap site) (pull reader site change raw) converts).2.val.term.name.thenMap
      (SignatureLexical.decodedMap (change.thenMap site) (code reader converts)).value =
    change.thenMap ((reconstructAt reader site raw converts).2.val.term.name.thenMap
      (SignatureLexical.decodedMap site (code reader converts)).value) := by
  apply Map.equal_of_apply_eq
  intro d probe
  let low := selected reader converts false
  let high := selected reader converts true
  let first := squaresFromRawAt reader site raw converts low high
  let next := squaresFromRawAt reader (change.thenMap site) (pull reader site change raw) converts low high
  exact (nameAt_reads reader low.output high.output _ next probe).trans
    (nameAt_reads reader low.output high.output site first (change.apply probe)).symm

/-- The actual independently rechecked fifth declaration gives the
    same complete Russell member along the new arity. -/
theorem original_member :
    MemberChart change
      (interpret site reader converts raw).originalProof
      (interpret (change.thenMap site) reader converts (pull reader site change raw)).originalProof := by
  refine ⟨rfl, ?_⟩
  let old := (reconstructAt reader site raw converts).2.val
  let moved := (reconstructAt reader (change.thenMap site) (pull reader site change raw) converts).2.val
  let code := code reader converts
  change observeMember moved = change.thenMap (observeMember old)
  exact (congrArg moved.term.name.thenMap (decodedMap_observe (change.thenMap site) code)).symm.trans
    ((congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap code).value)
      (named_payload reader site change raw converts)).trans
      (congrArg (fun name => (change.thenMap old.term.name).thenMap name) (decodedMap_observe site code)))

private theorem cast_observes {A : Context.{u}} {first next : Map A russellUniverse.{u}}
    (same : first = next) (member : SignatureSurface.MemberAt first) :
    observeMember (show SignatureSurface.MemberAt next from same ▸ member) = observeMember member := by
  cases same
  rfl

/-- Both resulting values use their independently checked local
    fifth codes. The comparison keeps their whole Russell readings. -/
theorem local_member :
    MemberChart change
      (interpret site reader converts raw).proof
      (interpret (change.thenMap site) reader converts (pull reader site change raw)).proof := by
  let before := interpret site reader converts raw
  let after := interpret (change.thenMap site) reader converts (pull reader site change raw)
  have compare := original_member reader site change raw converts
  exact ⟨after.code_name.trans (compare.code_exact.trans (congrArg change.thenMap before.code_name.symm)),
    (cast_observes after.code_name.symm after.originalProof).trans
      (compare.observed.trans (congrArg change.thenMap (cast_observes before.code_name.symm before.originalProof).symm))⟩

section ActualFourArrow

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedTorus (prefixRead)
open SignatureNativeCheckedTorusPrefix (installed checkedSite)
open SignatureNativeCheckedTorusReachedSite (chart)

variable {B : Context.{u}} {P : Prefix B} {initial : Scope.{u}}
  (initialSite : Site P.paths initial) (host : Host.{u}) (accepted : Reflexive host)
  {X Y : (installed initialSite host accepted).models.Obj}
  (f : (installed initialSite host accepted).models.Hom X Y)
  (rawTarget : RawSectionAt (prefixRead initial host) (chart initialSite host accepted Y))

/-- Observe the target's actual fifth checked member at the arity
    probes selected by an original four-declaration model arrow. -/
abbrev arityMap := (checkedSite initialSite host accepted).input.change f

abbrev restrictTarget := pull (prefixRead initial host) (chart initialSite host accepted Y)
  (arityMap initialSite host accepted f) rawTarget

abbrev checked_target_at_source :=
  local_member (prefixRead initial host) (chart initialSite host accepted Y)
    (arityMap initialSite host accepted f) rawTarget accepted

end ActualFourArrow

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthSubstitution
