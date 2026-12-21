import CubicalSignatureNativeCheckedIdentityMotive
import CubicalSignatureNativeTorusSquareDecode

namespace NatCubical.Glue.Sections.SignatureNativeCheckedInverseLoop

open BoundSides (CubeSub)
open SquareAxes
open SignatureIdentityCompiler (Context Arguments)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureSurface.Binding (memberMeaning motive_succeeds)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead)
open SignatureKaposiKovacsDeclarativeFormations (memberReflexivity memberRefl_exact)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureNativePrefixMemberJSource (Elimination)
open SignatureNativeAlgebraTelescope (CheckedMemberIdentity)
open SignatureBasedJReplay (KernelResult kernelCheck kernel_member_arguments)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive member_reflexive atMember_of_core)
open SignatureLexicalChartReindex (MemberChart observeMember decodedMap_observe)
open SignatureFormedIdentityReplay (memberMeaning_code_along)
open SignatureNativeTorusMotiveName (domain_name ambient_name lower_projects upper_projects)

universe u

noncomputable section

def motive : RawTerm := .memberIdentity (.variable 5) (.variable 1) (.variable 4)

def method : RawTerm := .memberRefl (.variable 3) (.variable 2)

def written : RawTerm := .memberJ (.variable 3) (.variable 2) motive method (.variable 2) (.variable 0)

variable {host : Host.{u}} {scope : Scope.{u}} (prefixRead : PrefixRead host scope)
variable (converts : Reflexive host)

private theorem observed_projected {X Y : Context.{u}} (change : Map Y X)
    {first : Map X russellUniverse.{u}} {next : Map Y russellUniverse.{u}} (name : next = change.thenMap first) :
    let agreement := (Russell.decodeFibrant_reindex first change).trans (congrArg Russell.decodeFibrant name.symm)
    ((Russell.decodeFibrant first).family.realizedMap change (congrArg Fibrant.family agreement)).value.thenMap
        (Russell.decoded.reindexFamilyMap first).value = (Russell.decoded.reindexFamilyMap next).value := by
  subst next
  exact decodedMap_observe change first

private theorem reflexive_chart {code : Term prefixRead.binder.scope russellUniverse.{u}}
    (old : CheckedMemberIdentity host prefixRead.opened (.variable 5) (.variable 4) (.variable 1) code)
    (endpoint : MemberAt old.domain.name)
    (named : Map prefixRead.binder.scope (Russell.decodeFibrant prefixRead.domain.name).family.total)
    (projects : endpoint.term.name.thenMap
      ((Russell.decodeFibrant prefixRead.domain.name).family.realizedMap prefixRead.binder.forget
        (congrArg Fibrant.family (ambient_name prefixRead old))).value = named)
    (returns : prefixRead.binder.refl.thenMap named = prefixRead.point.term.name) :
    MemberChart prefixRead.binder.refl endpoint prefixRead.point := by
  have reverts : prefixRead.binder.refl.thenMap prefixRead.binder.forget = Map.identityMap scope.total :=
    Map.equal_of_apply_eq prefixRead.binder.refl_over
  have observe : observeMember endpoint = named.thenMap (Russell.decoded.reindexFamilyMap prefixRead.domain.name).value :=
    (congrArg endpoint.term.name.thenMap (observed_projected prefixRead.binder.forget (domain_name prefixRead old))).symm.trans
      (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap prefixRead.domain.name).value) projects)
  exact ⟨(congrArg (fun map => map.thenMap prefixRead.domain.name) reverts).symm.trans
      (congrArg prefixRead.binder.refl.thenMap (domain_name prefixRead old)).symm,
    ((congrArg prefixRead.binder.refl.thenMap observe).trans
      (congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap prefixRead.domain.name).value) returns)).symm⟩

include converts in
private theorem reverse_motive_read :
    ∃ code : Term prefixRead.binder.scope russellUniverse.{u},
      RawTerm.code host prefixRead.opened motive = some code ∧
      prefixRead.binder.refl.thenMap code.name = prefixRead.loopCode := by
  obtain ⟨named, reads, _⟩ := prefixRead.motive_reads converts
  let old : CheckedMemberIdentity host prefixRead.opened (.variable 5) (.variable 4) (.variable 1) named :=
    CheckedMemberIdentity.ofRead reads
  let body := Term.named (memberMeaning old.upper old.lower).code
  have check := (RawTerm.member_identity_iff host prefixRead.opened _ _ _ (.core (.code body))).mpr
    ⟨old.domain, old.annotationRead, old.upper, old.lower, old.upperRead, old.lowerRead, rfl⟩
  have lowerChart := reflexive_chart prefixRead old old.upper _ (upper_projects prefixRead old converts)
    (Map.equal_of_apply_eq prefixRead.binder.refl_endpoint)
  have upperChart := reflexive_chart prefixRead old old.lower _ (lower_projects prefixRead old)
    (Map.equal_of_apply_eq fun _ => rfl)
  exact ⟨body, code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_, check, rfl⟩),
    (memberMeaning_code_along lowerChart upperChart).symm⟩

/-- A written inverse loop has a checked varying lower endpoint, the
    retained point as upper endpoint, and the actual reflexivity method. -/
structure Inverse (prefixRead : PrefixRead host scope) (converts : Reflexive host) where
  based : BasedRead host scope prefixRead.binder motive method
  result : KernelResult based.data
  found : kernelCheck host.identity (prefixRead.center converts).start rfl based.data based.body based.converted
    (.member prefixRead.domain.name prefixRead.point) (.member prefixRead.loopCode (prefixRead.loop true)) = some result

theorem inverse_exists : Nonempty (Inverse prefixRead converts) := by
  obtain ⟨body, bodyAt, specialization⟩ := reverse_motive_read prefixRead converts
  let origin := memberReflexivity prefixRead.point
  obtain ⟨refl, shows⟩ : ∃ member : MemberAt prefixRead.loopCode, origin =
      .core (.member prefixRead.loopCode member) := ⟨_, rfl⟩
  have methodRead := (memberRefl_exact host scope).mpr
    ⟨prefixRead.domain, prefixRead.point, prefixRead.domainAt, atMember_of_core converts prefixRead.pointAt, rfl⟩
  change RawTerm.elaborate host scope method = some origin at methodRead
  have methodAt : (RawTerm.elaborate host scope method).bind Value.eraseCore =
      some (.member prefixRead.loopCode refl) := by
    rw [methodRead, shows]
    rfl
  obtain ⟨prepared, admitted⟩ := (motive_succeeds host.identity prefixRead.binder body (.member prefixRead.loopCode refl)).mpr
    (show host.identity.converts prefixRead.loopCode (prefixRead.binder.refl.thenMap body.name) from
      specialization.symm ▸ converts prefixRead.loopCode)
  let based : BasedRead host scope prefixRead.binder motive method :=
    ⟨body, bodyAt, _, methodAt, prepared.1, prepared.2.1, prepared.2.2, admitted⟩
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp
    ((SignatureNativeOccurrenceChecks.kernel_accepts_iff host.identity (prefixRead.center converts).start rfl
      prepared.1 prepared.2.1 prepared.2.2 (.member prefixRead.domain.name prefixRead.point)
      (.member prefixRead.loopCode (prefixRead.loop true))).mpr
      (SignatureNativeOccurrenceChecks.member_conversions prefixRead.point (prefixRead.loop true) host.identity
        prefixRead.point (prefixRead.loop true) (member_reflexive converts prefixRead.point)
        (member_reflexive converts (prefixRead.loop true))))
  exact ⟨⟨based, result, found⟩⟩

namespace Inverse

variable {prefixRead converts} (read : Inverse prefixRead converts)

def elimination : Elimination host scope (.variable 3) (.variable 2) motive method (.variable 2) (.variable 0) :=
  ⟨prefixRead.center converts, prefixRead.binder, rfl, read.based, _, prefixRead.pointAt,
    _, prefixRead.loopAt true, read.result, read.found⟩

theorem checks : RawTerm.elaborate host scope written = some read.elimination.output :=
  read.elimination.checks

abbrev identity := SignatureNativeCheckedIdentityMotive.checked read.based

private def forwards : CheckedMemberIdentity host prefixRead.opened (.variable 5) (.variable 4) (.variable 1)
    (Term.named (memberMeaning read.identity.upper read.identity.lower).code) :=
  ⟨read.identity.domain, read.identity.annotationRead, read.identity.upper, read.identity.lower,
    read.identity.upperRead, read.identity.lowerRead, rfl⟩

private abbrev project :=
  (Russell.decodeFibrant prefixRead.domain.name).family.realizedMap prefixRead.binder.forget
    (congrArg Fibrant.family (ambient_name prefixRead read.forwards))

abbrev square {d : Nat} (parameter : scope.total.At d) :=
  SignatureNativeCheckedIdentityMotive.square read.based (read.result.arguments.identity.apply parameter)

private theorem arguments_exact :
    read.result.arguments = prefixRead.writtenArguments false :=
  kernel_member_arguments host.identity prefixRead.point read.based.data read.based.body read.based.converted
    prefixRead.point (prefixRead.loop true) prefixRead.point (member_reflexive converts prefixRead.point)
    (prefixRead.loop true) (member_reflexive converts (prefixRead.loop true)) read.found

/-- The lower endpoint of the actual written inverse motive is the
    moving argument, and its whole side reads the actual stored path. -/
theorem moving_lower {d : Nat} (parameter : scope.total.At d) :
    read.project.value.apply (read.identity.meaning.ambient.family.total.restrict (read.square parameter) (closeJ d false)) =
      (SignatureNativeTorusCheckedFillers.loop prefixRead true).line parameter := by
  let argument := read.result.arguments.identity.apply parameter
  have actual := SignatureNativeCheckedIdentityMotive.square_side read.based argument false
  have projected := (congrArg read.project.value.apply actual).trans
    (congrArg (fun map => map.apply (prefixRead.binder.pointed.contraction argument))
      (upper_projects prefixRead read.forwards converts))
  have contraction : prefixRead.binder.endpoint.apply (prefixRead.binder.pointed.contraction argument) = argument.path := by
    change prefixRead.binder.pointed.total.restrict
      (prefixRead.binder.pointed.total.restrict argument.path (Connection.diagonal d)) (CubeSub.close true) = _
    rw [prefixRead.binder.pointed.total.compose]
    exact (prefixRead.binder.pointed.total.congruent argument.path Connection.diagonal_upper).trans
      (prefixRead.binder.pointed.total.identity argument.path)
  have expected := congrArg (fun args => args.identity.apply parameter) read.arguments_exact
  exact projected.trans (contraction.trans
    ((congrArg BasedIdentity.PointedFamily.Based.path expected).trans
      (congrArg BasedIdentity.PointedFamily.Based.path
        (SignatureNativeTorusCheckedFillers.argument_from_source prefixRead false parameter))))

end Inverse

/-- The regression uses the actual generic declarations of the
    previously checked prefix, with no supplied lexical variables. -/
theorem actual_prefix {initial : Scope.{u}} (host : Host.{u}) (converts : Reflexive host) :
    Nonempty (Inverse (SignatureNativeCheckedTorus.prefixRead initial host) converts) :=
  inverse_exists (SignatureNativeCheckedTorus.prefixRead initial host) converts

end
end NatCubical.Glue.Sections.SignatureNativeCheckedInverseLoop
