import CubicalSignatureNativeRigidProfileModels
import CubicalSignatureNativeVaryingRigidProfileLines

namespace NatCubical.Glue.Sections.SignatureNativeRigidProfileLines

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Model Arrow)
open SignatureNativeCodeLineFixedFibre (fixedEnds read install installedInclude installMove installMove_marked_iff)
open SignatureNativeFixedCodeLineTransport (transportSpan)
open SignatureNativeVaryingReedySpans (transport)
open SignatureNativeVaryingSpanFixedComparison (readSpan readSpan_install install_transport)
open SignatureNativeRigidProfileModels (RigidEndpoints Object evaluated fromSpans)
open SignatureNativeRigidTransportProfiles (Profile profile)
open SignatureNativeVaryingRigidProfileLines (profileLine collapseLine collapseLine_marked line_profile)
open SignatureNativeVaryingRigidProfileLines (action action_identity action_chain action_signed collapseLine_square)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (E : RigidEndpoints S)

private abbrev ends := evaluated E
private abbrev lines := SignatureNativePrefixCodeLineModels.category (ends E)
private abbrev Profiles := SignatureNativeRigidProfileModels.category E
private abbrev fromSpan := fromSpans E

private abbrev measure (X : Model (ends E)) : Profile (fixedEnds (ends E) X.old) :=
  profile (transportSpan _ (read (ends E) X)) (E.rigid X.old)

private theorem read_span_heq {X Y : SignatureNativeVaryingSignedSpanCategory.Span (ends E)}
    (same : X = Y) : HEq (readSpan (ends E) X) (readSpan (ends E) Y) := by
  cases same
  rfl

private theorem measure_exact (X : Model (ends E)) :
    measure E X = ((fromSpan E).obj ((transport (ends E)).obj X)).profile := by
  rcases X with ⟨⟨old, family⟩, ending⟩
  let X : Model (ends E) := ⟨⟨old, family⟩, ending⟩
  let line := read (ends E) X
  let fixed := transportSpan (SignatureNativeCodeLineFixedFibre.fixedEnds (ends E) old) line
  have same := install_transport (P := P) (S := S) (ends E) old line
  change SignatureNativeVaryingSpanFixedComparison.install (ends E) old fixed = ((transport (ends E)).obj X).span at same
  have readback : readSpan (ends E) (SignatureNativeVaryingSpanFixedComparison.install (ends E) old fixed) =
      readSpan (ends E) ((transport (ends E)).obj X).span :=
    eq_of_heq (read_span_heq E same)
  exact congrArg (fun span => profile span (E.rigid old))
    ((readSpan_install (P := P) (S := S) (ends E) old fixed).symm.trans readback)

/-- Read the exact discrete transport isomorphism of each whole original code
line. The old arrow remains the literal earlier substitution. -/
def fromLines : Functor (lines E) (Profiles E) where
  obj X := ⟨X.old, measure E X⟩
  map {X Y} f := ⟨f.native.old, by
    have law := ((fromSpan E).map ((transport (ends E)).map f)).square
    exact (congrArg (fun p : Profile (fixedEnds (ends E) X.old) => p.val.value.thenMap (E.change true f.native.old).value)
      (measure_exact E X)).trans
      (law.trans (congrArg (fun p : Profile (fixedEnds (ends E) Y.old) => (E.change false f.native.old).value.thenMap p.val.value)
        (measure_exact E Y)).symm)⟩
  map_id _ := SignatureNativeRigidProfileModels.Move.ext E rfl
  map_comp _ _ := SignatureNativeRigidProfileModels.Move.ext E rfl

private abbrev line (X : Object E) : Model (ends E) :=
  install (ends E) X.old (profileLine X.profile)

private def lineMap {X Y : Object E} (f : (Profiles E).Hom X Y) : Arrow (line E X) (line E Y) where
  native := ⟨f.old, action (S.change f.old) (E.change false f.old) X.profile Y.profile⟩
  atEnd side := by
    let map := (action (S.change f.old) (E.change false f.old) X.profile Y.profile).value
    have fits : X.profile.val.thenFamily (E.change true f.old) =
        (E.change false f.old).thenFamily Y.profile.val :=
      FamilyMap.equal_of_value_eq (fun p => congrArg (fun m => m.apply p) f.square)
    have equation := action_signed (S.change f.old) (E.change false f.old) (E.change true f.old)
      X.profile Y.profile fits side
    refine (congrArg (fun a => a.thenMap map) (installedInclude (ends E) X.old (profileLine X.profile) side)).trans ?_
    cases side
    · exact equation.trans (congrArg (E.change false f.old).value.thenMap
        (installedInclude (ends E) Y.old (profileLine Y.profile) false)).symm
    · exact equation.trans (congrArg (E.change true f.old).value.thenMap
        (installedInclude (ends E) Y.old (profileLine Y.profile) true)).symm

/-- Realize each profile by the actual signed realignment of its
constant lower cylinder, keeping whole maps over arbitrary old arrows. -/
def intoLines : Functor (Profiles E) (lines E) where
  obj := line E
  map := lineMap E
  map_id X := Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext rfl
    (action_identity (ends := fixedEnds (ends E) X.old)
      (S.change (P.models.id X.old)) (E.change false (P.models.id X.old)) X.profile
      (S.change_id X.old) (E.change_id false X.old)))
  map_comp {X Y Z} f g := Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext rfl
    (action_chain (ends := fixedEnds (ends E) X.old) (target := fixedEnds (ends E) Y.old)
      (last := fixedEnds (ends E) Z.old) (S.change f.old) (E.change false f.old) X.profile Y.profile (S.change g.old)
      (S.change (P.models.thenDo f.old g.old)) (E.change false g.old) (E.change false (P.models.thenDo f.old g.old))
      Z.profile (S.change_comp f.old g.old).symm (E.change_comp false f.old g.old).symm).symm)

private def lineCollapse (X : Model (ends E)) : Arrow X ((intoLines E).obj ((fromLines E).obj X)) :=
  (installMove (P := P) (S := S) (ends := ends E) (old := X.old) (collapseLine (read (ends E) X) (E.rigid X.old))).val

/-- The actual radial collapse gives a strict natural comparison
on every varying line. Its arrow has the original whole matching
mark over the earlier identity. -/
def lineUnit : Transformation (Nerve.identity (lines E)) ((fromLines E).comp (intoLines E)) where
  component := lineCollapse E
  natural {X Y} f := by
    apply Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext
      ((P.models.then_id f.native.old).trans (P.models.id_then f.native.old).symm) ?_)
    have lower : ((read (ends E) X).include false).value.thenMap f.native.value.value =
        (E.change false f.native.old).value.thenMap ((read (ends E) Y).include false).value :=
      (congrArg (fun a => a.thenMap f.native.value.value) (installedInclude (ends E) X.old (read (ends E) X) false)).symm.trans
        ((f.atEnd false).trans (congrArg (E.change false f.native.old).value.thenMap
          (installedInclude (ends E) Y.old (read (ends E) Y) false)))
    exact (congrArg FamilyMap.value
      (collapseLine_square (ends := fixedEnds (ends E) X.old) (target := fixedEnds (ends E) Y.old)
        (S.change f.native.old) (E.change false f.native.old)
        (read (ends E) X) (read (ends E) Y) (E.rigid X.old) (E.rigid Y.old) f.native.value lower)).symm

theorem lineUnit_marked (X : Model (ends E)) :
    SignatureNativeMixedCodeLineExtension.Marked P (ends E) ((lineUnit E).component X) :=
  (installMove_marked_iff (P := P) (S := S) (ends := ends E) (old := X.old)
    (collapseLine (read (ends E) X) (E.rigid X.old))).mpr (collapseLine_marked (read (ends E) X) (E.rigid X.old))

private theorem line_reads (X : Object E) : (fromLines E).obj ((intoLines E).obj X) = X := by
  cases X with
  | mk old value =>
    apply congrArg (Object.mk old)
    exact (congrArg (fun X => profile (transportSpan _ X) (E.rigid old))
      (SignatureNativeCodeLineFixedFibre.read_install (P := P) (S := S) (ends E) old (profileLine value))).trans
      (line_profile (E.rigid old) value)

theorem line_round : (intoLines E).comp (fromLines E) = Nerve.identity (Profiles E) := by
  refine Functor.ext_pointwise (line_reads E) ?_
  intro X Y f
  exact moveHeq (line_reads E X) (line_reads E Y) HEq.rfl
where
  moveHeq {X Y X' Y' : Object E} (source : X = X') (target : Y = Y')
      {f : (Profiles E).Hom X Y} {g : (Profiles E).Hom X' Y'} (same : HEq f.old g.old) : HEq f g := by
    cases source
    cases target
    exact heq_of_eq (SignatureNativeRigidProfileModels.Move.ext E (eq_of_heq same))

/-- Reading profiles commutes with transport on the actual varying
categories. This uses both old-arrow and whole-span readback. -/
theorem throughSpans : (transport (ends E)).comp (fromSpan E) = fromLines E := by
  have objects (X : Model (ends E)) : ((transport (ends E)).comp (fromSpan E)).obj X = (fromLines E).obj X :=
    congrArg (Object.mk X.old) (measure_exact E X).symm
  refine Functor.ext_pointwise objects ?_
  intro X Y f
  exact moves (objects X) (objects Y) HEq.rfl
where
  moves {X Y X' Y' : Object E} (left : X = X') (right : Y = Y')
      {f : (Profiles E).Hom X Y} {g : (Profiles E).Hom X' Y'} (same : HEq f.old g.old) : HEq f g := by
    cases left
    cases right
    exact heq_of_eq (SignatureNativeRigidProfileModels.Move.ext E (eq_of_heq same))

end
end NatCubical.Glue.Sections.SignatureNativeRigidProfileLines
