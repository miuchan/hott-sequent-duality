import CubicalSignatureNativeTorusCheckedFillers
import CubicalSignatureNativeAlgebraTelescope

namespace NatCubical.Glue.Sections.SignatureNativeTorusMotiveName

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeAlgebraTelescope (CheckedMemberIdentity)
open SignatureLexicalChartReindex (observeMember observe_lift eraseCore_weaken_member decodedMap_observe)
open SignaturePositiveApplicationRecheck (observed_conversion)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive loopIndex)
open SignatureNativeTorusCheckedFillers (data loop loop_end)
open SignatureNativeTorusMotiveFiller (line)

universe u

noncomputable section

private theorem observed_atMember {host : Host.{u}} {scope : Scope.{u}} {raw : RawTerm}
    {before : Map scope.total russellUniverse.{u}} {type : Term scope.total russellUniverse.{u}}
    {old : MemberAt before} {next : MemberAt type.name}
    (core : (RawTerm.elaborate host scope raw).bind Value.eraseCore = some (.member before old))
    (read : (RawTerm.elaborate host scope raw).bind (host.atMember type) = some next) :
    observeMember next = observeMember old := by
  obtain ⟨value, found, erased⟩ := Option.bind_eq_some_iff.mp core
  rw [found] at read
  change host.atMember type value = some next at read
  unfold Host.atMember at read
  rw [erased] at read
  exact observed_conversion host.identity read

private theorem line_ext {P C F : Presheaf.{u}} {over : Map F C} {first next : PathLine P over}
    (sameLine : @first.line = @next.line) (sameEnds : first.endpoint = next.endpoint) : first = next := by
  cases first
  cases next
  cases sameLine
  cases sameEnds
  rfl

variable {host : Host.{u}} {scope : Scope.{u}} (prefixRead : PrefixRead host scope)
variable {code : Term prefixRead.binder.scope russellUniverse.{u}}
variable (checked : CheckedMemberIdentity host prefixRead.opened (.variable 5) (.variable 4) (.variable 1) code)

theorem domain_name : checked.domain.name = prefixRead.binder.forget.thenMap prefixRead.domain.name := by
  obtain ⟨shifted, found, names⟩ := (ScopeWeakening.motive scope prefixRead.binder).variable_code prefixRead.domainAt
  exact (congrArg Term.name (Option.some.inj (checked.annotationRead.symm.trans found))).trans names

private theorem lower_observation : observeMember checked.lower =
    prefixRead.binder.forget.thenMap (observeMember prefixRead.point) := by
  obtain ⟨value, found, observed⟩ := Option.bind_eq_some_iff.mp prefixRead.pointAt
  obtain ⟨_, next, erased, chart⟩ := eraseCore_weaken_member prefixRead.binder.forget observed
  have older : RawTerm.elaborate host prefixRead.opened (.variable 4) = some (value.weaken prefixRead.binder.forget) := by
    change scope.locals[2]? = some value at found
    change prefixRead.opened.locals[2 + 2]? = _
    rw [scope.underMotive_local, found]
    rfl
  exact (observed_atMember (Option.bind_eq_some_iff.mpr ⟨_, older, erased⟩) checked.lowerRead).trans chart.observed

private theorem upper_observation (converts : Reflexive host) : observeMember checked.upper =
    prefixRead.binder.endpoint.thenMap (Russell.decoded.reindexFamilyMap prefixRead.domain.name).value := by
  let center := prefixRead.center converts
  exact (observed_atMember center.endpoint_slot checked.upperRead).trans
    (observe_lift center.binder.forget center.code.name center.binder.endpoint center.binder.endpoint_over)

abbrev originalFamily := Russell.decodeFibrant prefixRead.domain.name

theorem ambient_name :
    (originalFamily prefixRead).reindex prefixRead.binder.forget = checked.meaning.ambient :=
  (Russell.decodeFibrant_reindex _ _).trans (congrArg Russell.decodeFibrant (domain_name prefixRead checked).symm)

private abbrev ambientMap :=
  (originalFamily prefixRead).family.realizedMap prefixRead.binder.forget
    (congrArg Fibrant.family (ambient_name prefixRead checked))

private abbrev ambientLift :=
  (originalFamily prefixRead).family.realizedLift prefixRead.binder.forget
    (congrArg Fibrant.family (ambient_name prefixRead checked))

private theorem ambient_reads :
    (ambientMap prefixRead checked).value.thenMap (Russell.decoded.reindexFamilyMap prefixRead.domain.name).value =
      (Russell.decoded.reindexFamilyMap checked.domain.name).value := by
  let change := prefixRead.binder.forget
  let prior := prefixRead.domain.name
  let next := checked.domain.name
  have compare (name : Map prefixRead.opened.total russellUniverse.{u}) (equal : name = change.thenMap prior) :
      ((Russell.decodeFibrant prior).family.realizedMap change (congrArg Fibrant.family
        ((Russell.decodeFibrant_reindex prior change).trans (congrArg Russell.decodeFibrant equal.symm)))).value.thenMap
          (Russell.decoded.reindexFamilyMap prior).value = (Russell.decoded.reindexFamilyMap name).value := by
    subst name
    exact decodedMap_observe change prior
  exact compare next (domain_name prefixRead checked)

private theorem member_projects (member : MemberAt checked.domain.name)
    (named : Map prefixRead.binder.scope (originalFamily prefixRead).family.total)
    (over : ∀ {d} (point : prefixRead.binder.scope.At d),
      (originalFamily prefixRead).family.projection.apply (named.apply point) = prefixRead.binder.forget.apply point)
    (observed : observeMember member = named.thenMap (Russell.decoded.reindexFamilyMap prefixRead.domain.name).value) :
    member.term.name.thenMap (ambientMap prefixRead checked).value = named := by
  apply Map.equal_of_apply_eq
  intro d point
  apply (Russell.decoded.reindexLift prefixRead.domain.name).ext
  · exact ((ambientMap prefixRead checked).over (member.term.name.apply point)).trans
      ((congrArg prefixRead.binder.forget.apply (member.atParameter point)).trans (over point).symm)
  · exact (congrArg (fun map => map.apply (member.term.name.apply point)) (ambient_reads prefixRead checked)).trans
      (congrArg (fun map => map.apply point) observed)

theorem lower_projects :
    checked.lower.term.name.thenMap (ambientMap prefixRead checked).value =
      prefixRead.binder.forget.thenMap prefixRead.point.term.name :=
  member_projects prefixRead checked checked.lower _ (fun point => prefixRead.point.atParameter (prefixRead.binder.forget.apply point))
    (lower_observation prefixRead checked)

theorem upper_projects (converts : Reflexive host) :
    checked.upper.term.name.thenMap (ambientMap prefixRead checked).value = prefixRead.binder.endpoint :=
  member_projects prefixRead checked checked.upper _ prefixRead.binder.endpoint_over
    (upper_observation prefixRead checked converts)

variable (side : Bool)

abbrev canonical := line (data prefixRead) (loop prefixRead side)

def pulledShape : PathLine.LinePull (canonical prefixRead side) (Map.identityMap prefixRead.binder.scope)
    prefixRead.binder.forget where
  line point := prefixRead.binder.scope.restrict point CubeSub.weaken
  natural point sub := restrict_weaken_lift prefixRead.binder.scope point sub
  over _point := rfl

abbrev lifted := StrictSmallDisplayedPaths.namedLine (originalFamily prefixRead) (canonical prefixRead side)
  (Map.identityMap prefixRead.binder.scope) prefixRead.binder.forget (pulledShape prefixRead side)
  (ambient_name prefixRead checked)

theorem actual_line (converts : Reflexive host) : lifted prefixRead checked side = checked.meaning.line := by
  apply line_ext (first := lifted prefixRead checked side) (next := checked.meaning.line) rfl
  funext endSign
  apply Map.equal_of_apply_eq
  intro d point
  apply (ambientLift prefixRead checked).ext
  · exact ((lifted prefixRead checked side).endpoint_at endSign point).trans
      (checked.meaning.line.endpoint_at endSign point).symm
  · have reads := (pulledShape prefixRead side).endpoint_maps (ambientMap prefixRead checked)
      (ambientLift prefixRead checked) endSign point
    cases endSign with
    | false =>
      have start : ((loop prefixRead side).atEnd false).value = prefixRead.point.term.name := loop_end prefixRead side false
      exact reads.trans ((congrArg (fun map => map.apply (prefixRead.binder.forget.apply point)) start).trans
        (congrArg (fun map => map.apply point) (lower_projects prefixRead checked)).symm)
    | true => exact reads.trans (congrArg (fun map => map.apply point) (upper_projects prefixRead checked converts)).symm

include checked in
/-- The actual written motive code is the chosen compact Russell code
    of the canonical path family used in the cubical comparison. -/
theorem code_name (converts : Reflexive host) :
    code.name = SmallDisplayedPaths.code (originalFamily prefixRead) (canonical prefixRead side) :=
  (congrArg Term.name checked.code_exact).trans
    ((congrArg (SmallDisplayedPaths.code checked.meaning.ambient) (actual_line prefixRead checked side converts).symm).trans
      (StrictSmallDisplayedPaths.reindex_named_code (originalFamily prefixRead) (canonical prefixRead side)
        (Map.identityMap prefixRead.binder.scope) prefixRead.binder.forget (pulledShape prefixRead side)
        (ambient_name prefixRead checked)))

variable (converts : Reflexive host)
  (call : JRead host scope (prefixRead.center converts).start SignatureNativeTorusCompositeSource.motive
    (.variable (loopIndex side)) (.variable 2) (.variable (loopIndex (!side))))

theorem prepared_code :
    (prefixRead.original converts side call).fixed.premises.data.code =
      SmallDisplayedPaths.code (originalFamily prefixRead) (canonical prefixRead side) := by
  let chosen := (prefixRead.original converts side call).fixed.premises
  let identity : CheckedMemberIdentity host prefixRead.opened (.variable 5) (.variable 4) (.variable 1) chosen.code :=
    CheckedMemberIdentity.ofRead chosen.codeAt
  exact chosen.code_exact.trans (code_name prefixRead identity side converts)

end
end NatCubical.Glue.Sections.SignatureNativeTorusMotiveName
