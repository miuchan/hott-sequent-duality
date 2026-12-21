import CubicalSignatureNativeForwardPathFusion
import CubicalSignatureNativeLinePathSpans
import CubicalSignatureNativeDependentSortDisplays

namespace NatCubical.Glue.Sections.SignatureNativeSquareLiftDisplays

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeRelativePathLiftSpan (squareLifts)
open SignatureNativeLinePathSpans (trajectory nameMap nameMap_trajectory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths)
open BrownMappingPathFibration (relativeEnds relativeEndsMap RelativeEnds)
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u
noncomputable section

variable {K S : Context.{u}} (Z : Model K)

/-- Small complete paths over the actual named relative endpoints. -/
def endLine : PathLine (relativeEnds Z.family.projection) Z.family.projection where
  line x := x.named
  natural _ _ := rfl
  endpoint side := ⟨fun x => x.point side, fun _ _ => rfl⟩
  endpoint_at side x := x.atEnd side

abbrev pathFamily : Model (relativeEnds Z.family.projection) :=
  SmallDisplayedPaths.fibrant Z (endLine Z)

private def toLarge : Map (paths Z.family.total) (endLine Z).displayed.total where
  apply w := ⟨(relativeEndsMap Z.family.projection).apply w, ⟨w, rfl, fun _ => rfl⟩⟩
  natural w sub := Sigma.ext ((relativeEndsMap Z.family.projection).natural w sub)
    (PathLine.Member.heq_value ((relativeEndsMap Z.family.projection).natural w sub) rfl)

private def fromLarge : Map (endLine Z).displayed.total (paths Z.family.total) :=
  ⟨fun x => x.2.value, fun _ _ => rfl⟩

/-- The small native path model reads the same whole paths and both
    actual endpoints of each successive request. -/
def pathChart : Iso (paths Z.family.total) (pathFamily Z).family.total where
  forward := (toLarge Z).thenMap (SmallDisplayedPaths.decodeMap Z (endLine Z))
  backward := (SmallDisplayedPaths.encodeMap Z (endLine Z)).thenMap (fromLarge Z)
  backward_forward x := congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode ((toLarge Z).apply x).2)
  forward_backward x := by
    let old := (SmallDisplayedPaths.encodeMap Z (endLine Z)).apply x
    have same : (relativeEndsMap Z.family.projection).apply old.2.value = old.1 :=
      RelativeEnds.ext Z.family.projection old.2.atLine (funext old.2.endpoint)
    exact Sigma.ext same ((SmallDisplayedPaths.Member.decode_heq same
      (PathLine.Member.heq_value same rfl)).trans (heq_of_eq (SmallDisplayedPaths.Member.decode_encode x.2)))

theorem pathForward_reads {d : Nat} (w : (paths Z.family.total).At d) :
    ((pathChart Z).forward.apply w).1 = (relativeEndsMap Z.family.projection).apply w := rfl

theorem pathBackward_reads {d : Nat} (w : (pathFamily Z).family.total.At d) :
    (relativeEndsMap Z.family.projection).apply ((pathChart Z).backward.apply w) = w.1 :=
  congrArg Sigma.fst ((pathChart Z).forward_backward w)

variable (sides : Map S (paths (relativeEnds Z.family.projection)))

def names : NaturalTypeLine S (relativeEnds Z.family.projection) :=
  ⟨sides.apply, sides.natural⟩

/-- Native small square display over the unchanged parameter presheaf. -/
abbrev model : Model S := SignatureNativeLinePathSpans.model (names Z sides) (pathFamily Z)

private abbrev raw := squareLifts Z.family.projection sides
private abbrev rawBase : Map (raw Z sides) S := (applyPaths (relativeEndsMap Z.family.projection)).pullbackProjection sides

private def pathOnRaw : Map (raw Z sides) (paths (pathFamily Z).family.total) :=
  ((applyPaths (relativeEndsMap Z.family.projection)).pullbackForget sides).thenMap
    (applyPaths (pathChart Z).forward)

private def encode : Map (raw Z sides) (model Z sides).family.total :=
  (SignatureNativeLinePathSpans.nameMap (names Z sides) (pathFamily Z) (rawBase Z sides) (pathOnRaw Z sides) (fun p => p.property)).value

private def decode : Map (model Z sides).family.total (raw Z sides) where
  apply p := ⟨(p.1, (pathChart Z).backward.apply ((trajectory (names Z sides) (pathFamily Z)).apply p)),
    pathBackward_reads Z _⟩
  natural p sub := Subtype.ext (Prod.ext rfl
    (((pathChart Z).backward.natural ((trajectory (names Z sides) (pathFamily Z)).apply p) sub.lift).trans
      (congrArg (pathChart Z).backward.apply ((trajectory (names Z sides) (pathFamily Z)).natural p sub))))

/-- Both names are inverse on the literal whole square and on the
    original parameter at every exterior degree. -/
def chart : Iso (model Z sides).family.total (raw Z sides) where
  forward := decode Z sides
  backward := encode Z sides
  backward_forward p := SignatureNativeLinePathSpans.ext (names Z sides) (pathFamily Z) rfl
    ((nameMap_trajectory (names Z sides) (pathFamily Z) (rawBase Z sides)
      (pathOnRaw Z sides) (fun q => q.property) ((decode Z sides).apply p)).trans ((pathChart Z).forward_backward _))
  forward_backward p := Subtype.ext (Prod.ext rfl
    ((congrArg (pathChart Z).backward.apply (nameMap_trajectory (names Z sides) (pathFamily Z) (rawBase Z sides)
       (pathOnRaw Z sides) (fun q => q.property) p)).trans ((pathChart Z).backward_forward _)))

theorem chart_parameter {d : Nat} (p : (model Z sides).family.total.At d) :
    ((chart Z sides).forward.apply p).val.1 = p.1 := rfl

end
end NatCubical.Glue.Sections.SignatureNativeSquareLiftDisplays
