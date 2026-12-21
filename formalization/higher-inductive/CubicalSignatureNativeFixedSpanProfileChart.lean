import CubicalSignatureNativeMappingPathUniformReflection

namespace NatCubical.Glue.Sections.SignatureNativeFixedSpanProfileChart

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category joint_commutes)
open SignatureNativeEndpointSpanReedyReplacement (endpointPair endpointProjection joint joint_coordinate)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove)
open SignatureNativeDependentSortDisplays (ofDisplay sigmaIso unpack pack unpack_projection pack_unpack unpack_pack)
open SignatureNativeFixedSpanRelativeEquivalence (profile relativeModel family read)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u
noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} {X Y : ReedySpan ends} (f : Arrow (family X) (family Y))

private def raw : Arrow X.span.apex Y.span.apex where
  value := (pack (relativeModel X)).thenMap (f.value.thenMap (unpack (relativeModel Y)))
  over point := (congrArg Sigma.fst (f.over ((pack (relativeModel X)).apply point))).trans ((joint X.span).over point)

private theorem raw_profile : (raw f).thenFamily (joint Y.span) = joint X.span :=
  FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun map => map.apply (f.value.apply ((pack (relativeModel X)).apply point))) (unpack_projection (relativeModel Y))).trans
      (f.over ((pack (relativeModel X)).apply point))

/-- Every map of the fixed relative endpoint display reinstalls to a
    strict original span refinement with both signed maps. -/
def write : (category ends).Hom X Y where
  value := raw f
  commutes side := (congrArg (raw f).thenFamily (joint_coordinate Y.span side)).symm.trans
    ((congrArg (fun whole => whole.thenFamily (endpointProjection side)) (raw_profile f)).trans (joint_coordinate X.span side))

theorem read_write : read (write f) = f := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let readX := unpack (relativeModel X)
  let nameX := pack (relativeModel X)
  let readY := unpack (relativeModel Y)
  let nameY := pack (relativeModel Y)
  exact (pack_unpack (relativeModel Y) (f.value.apply (nameX.apply (readX.apply point)))).trans
    (congrArg f.value.apply (pack_unpack (relativeModel X) point))

theorem write_read (map : (category ends).Hom X Y) : write (read map) = map := by
  apply SpanMove.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (unpack_pack (relativeModel Y) (map.value.value.apply ((unpack (relativeModel X)).apply
    ((pack (relativeModel X)).apply point)))).trans
    (congrArg map.value.value.apply (unpack_pack (relativeModel X) point))

theorem read_injective : Function.Injective (fun map : (category ends).Hom X Y => read map) :=
  fun {_ _} same => (write_read _).symm.trans ((congrArg write same).trans (write_read _))

/-- A uniform map in the profile chart is marked on the original span. -/
theorem write_marked (uniform : UniformFillers (over := f.value) Cofibrations.original) : Marked (write f).value :=
  ⟨UniformFillers.retract {
    intoDomain := pack (relativeModel X)
    backDomain := unpack (relativeModel X)
    intoBase := pack (relativeModel Y)
    backBase := unpack (relativeModel Y)
    intoSquare point := (pack_unpack (relativeModel Y) (f.value.apply ((pack (relativeModel X)).apply point))).symm
    backSquare point := congrArg (fun cube => (unpack (relativeModel Y)).apply (f.value.apply cube))
      (pack_unpack (relativeModel X) point)
    domainCancel := unpack_pack (relativeModel X)
    baseCancel := unpack_pack (relativeModel Y) } uniform⟩

variable (Q : Fibrant.{u+1,u} (profile ends)) (cover : Arrow Q (family Y))
  (uniform : UniformFillers (over := cover.value) Cofibrations.original)

private abbrev decoded := ofDisplay (endpointPair ends) Q
private abbrev chart := sigmaIso (endpointPair ends) Q

private def nativeCover : Arrow (decoded Q).total Y.span.apex :=
  ⟨(chart Q).backward.thenMap (cover.value.thenMap (unpack (relativeModel Y))),
    fun point => congrArg Sigma.fst (cover.over ((chart Q).backward.apply point))⟩

private theorem nativeCover_profile : (nativeCover Q cover).thenFamily (joint Y.span) = (decoded Q).projection :=
  FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun map => map.apply (cover.value.apply ((chart Q).backward.apply point)))
      (unpack_projection (relativeModel Y))).trans (cover.over ((chart Q).backward.apply point))

private def nativeCoverUniform : UniformFillers (over := (nativeCover Q cover).value) Cofibrations.original :=
  UniformFillers.retract {
    intoDomain := (chart Q).backward
    backDomain := (chart Q).forward
    intoBase := pack (relativeModel Y)
    backBase := unpack (relativeModel Y)
    intoSquare point := (pack_unpack (relativeModel Y) (cover.value.apply ((chart Q).backward.apply point))).symm
    backSquare point := congrArg (fun cube => (unpack (relativeModel Y)).apply (cover.value.apply cube))
      ((chart Q).backward_forward point)
    domainCancel := (chart Q).forward_backward
    baseCancel := unpack_pack (relativeModel Y) } uniform

private def installedSpan : EndpointSpan ends where
  apex := (decoded Q).total
  leg side := (nativeCover Q cover).thenFamily (Y.span.leg side)
  cover side := Marked.thenMap ⟨nativeCoverUniform Q cover uniform⟩ (Y.span.cover side)

private def installedCoverRaw : SpanMove ends (installedSpan Q cover uniform) Y.span :=
  ⟨nativeCover Q cover, fun _ => rfl⟩

private theorem jointInstalled : joint (installedSpan Q cover uniform) = (decoded Q).projection :=
  (joint_commutes (installedCoverRaw Q cover uniform)).symm.trans (nativeCover_profile Q cover)

/-- A display over the full fixed endpoint profile is a native span
    when a chosen uniform map into an actual original span supplies its legs. -/
def install : ReedySpan ends where
  span := installedSpan Q cover uniform
  kan := (congrArg FamilyMap.value (jointInstalled Q cover uniform)).symm ▸ (decoded Q).kan

def installedCover : (category ends).Hom (install Q cover uniform) Y :=
  installedCoverRaw Q cover uniform

theorem installedCover_marked : Marked (installedCover Q cover uniform).value :=
  ⟨nativeCoverUniform Q cover uniform⟩

def readInstalled : Arrow (family (install Q cover uniform)) Q where
  value := (unpack (relativeModel (install Q cover uniform))).thenMap (chart Q).backward
  over point := (congrArg (fun map => map.value.apply ((unpack (relativeModel (install Q cover uniform))).apply point))
    (jointInstalled Q cover uniform)).symm.trans point.2.property

def nameInstalled : Arrow Q (family (install Q cover uniform)) where
  value := (chart Q).forward.thenMap (pack (relativeModel (install Q cover uniform)))
  over point := (congrArg (fun map => map.value.apply ((chart Q).forward.apply point))
    (jointInstalled Q cover uniform)).trans rfl

theorem read_name_installed :
    (nameInstalled Q cover uniform).thenFamily (readInstalled Q cover uniform) = FamilyMap.identityFamily Q.family.projection :=
  FamilyMap.equal_of_value_eq fun point =>
    (congrArg (chart Q).backward.apply
      (unpack_pack (relativeModel (install Q cover uniform)) ((chart Q).forward.apply point))).trans
      ((chart Q).backward_forward point)

theorem name_read_installed :
    (readInstalled Q cover uniform).thenFamily (nameInstalled Q cover uniform) =
      FamilyMap.identityFamily (family (install Q cover uniform)).family.projection :=
  FamilyMap.equal_of_value_eq fun point =>
    (congrArg (pack (relativeModel (install Q cover uniform))).apply
      ((chart Q).forward_backward ((unpack (relativeModel (install Q cover uniform))).apply point))).trans
      (pack_unpack _ point)

theorem installedCover_reads :
    read (installedCover Q cover uniform) = (readInstalled Q cover uniform).thenFamily cover :=
  FamilyMap.equal_of_value_eq fun point =>
    pack_unpack (relativeModel Y) (cover.value.apply ((readInstalled Q cover uniform).value.apply point))

end
end NatCubical.Glue.Sections.SignatureNativeFixedSpanProfileChart
