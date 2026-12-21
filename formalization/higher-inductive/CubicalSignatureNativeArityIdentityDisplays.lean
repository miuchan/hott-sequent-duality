import CubicalSignatureNativeArityRelativeIdentities
import CubicalSignatureNativeDependentSortDisplays
import CubicalSmallDisplayedPaths

namespace NatCubical.Glue.Sections.SignatureNativeArityIdentityDisplays

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativeArityMotions (Shape Morphism indices totals)
open SignatureNativeArityRelativeIdentities (identityArity read write)
open SignatureNativeDependentSortDisplays (fibrant pack unpack pack_projection unpack_projection pack_unpack unpack_pack)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps
  (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {S : Shape B} (X : Model B)
  (index : Morphism S (indices B)) (ends : Bool → Morphism S (totals B))
  (typed : ∀ side, ((ends side).map X).thenMap X.projection.value = index.map X)

abbrev relatives := (identityArity (SignatureNativeArityMotions.projection B) index ends).space X

/-- This is the actual displayed identity of the two named members in the chosen index fibre. -/
def line : PathLine (S.space X) (fibrant X).family.projection where
  line point := X.index.family.total.restrict ((index.map X).apply point) CubeSub.weaken
  natural point sub :=
    (restrict_weaken_lift X.index.family.total ((index.map X).apply point) sub).trans
      (congrArg (fun value => X.index.family.total.restrict value CubeSub.weaken) ((index.map X).natural point sub))
  endpoint side := ((ends side).map X).thenMap (pack X)
  endpoint_at side point :=
    (congrArg (fun map => map.apply (((ends side).map X).apply point)) (pack_projection X)).trans
      ((congrArg (fun map => map.apply point) (typed side)).trans
        (restrict_weaken_close X.index.family.total ((index.map X).apply point) side).symm)

private def toWide : Map (relatives X index ends) (line X index ends typed).displayed.total where
  apply point :=
    let old := read (SignatureNativeArityMotions.projection B) index ends point
    ⟨old.parameter, {
      value := (pack X).apply old.line
      atLine := (congrArg (fun map => map.apply old.line) (pack_projection X)).trans old.projects
      endpoint side := ((pack X).natural old.line (CubeSub.close side)).trans
        (congrArg (pack X).apply (old.endpoint side)) }⟩
  natural point sub := by
    apply Sigma.ext
    · rfl
    apply PathLine.Member.heq_value rfl
    exact (pack X).natural (read (SignatureNativeArityMotions.projection B) index ends point).line sub.lift

private def fromWide : Map (line X index ends typed).displayed.total (relatives X index ends) where
  apply point := write (SignatureNativeArityMotions.projection B) index ends {
    parameter := point.1
    line := (unpack X).apply point.2.value
    endpoint side := ((unpack X).natural point.2.value (CubeSub.close side)).trans
      ((congrArg (unpack X).apply (point.2.endpoint side)).trans
        (unpack_pack X (((ends side).map X).apply point.1)))
    projects := (congrArg (fun map => map.apply point.2.value) (unpack_projection X)).trans point.2.atLine }
  natural point sub := Subtype.ext (Prod.ext rfl ((unpack X).natural point.2.value sub.lift))

private theorem from_to {d : Nat} (point : (relatives X index ends).At d) :
    (fromWide X index ends typed).apply ((toWide X index ends typed).apply point) = point :=
  Subtype.ext (Prod.ext rfl (unpack_pack X (read (SignatureNativeArityMotions.projection B) index ends point).line))

private theorem to_from {d : Nat} (point : (line X index ends typed).displayed.total.At d) :
    (toWide X index ends typed).apply ((fromWide X index ends typed).apply point) = point :=
  Sigma.ext rfl (PathLine.Member.heq_value rfl (pack_unpack X point.2.value))

abbrev family := SmallDisplayedPaths.fibrant (fibrant X) (line X index ends typed)

/-- The generated relative identity is the literal small Russell path display. -/
def literalIso : Iso (relatives X index ends) (family X index ends typed).family.total where
  forward := (toWide X index ends typed).thenMap (SmallDisplayedPaths.decodeMap (fibrant X) (line X index ends typed))
  backward := (SmallDisplayedPaths.encodeMap (fibrant X) (line X index ends typed)).thenMap (fromWide X index ends typed)
  backward_forward point := by
    let wide := (toWide X index ends typed).apply point
    have same : (SmallDisplayedPaths.encodeMap (fibrant X) (line X index ends typed)).apply
        ((SmallDisplayedPaths.decodeMap (fibrant X) (line X index ends typed)).apply wide) = wide :=
      Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.encode_decode wide.2))
    exact (congrArg (fromWide X index ends typed).apply same).trans (from_to X index ends typed point)
  forward_backward point := by
    let encode := SmallDisplayedPaths.encodeMap (fibrant X) (line X index ends typed)
    let decode := SmallDisplayedPaths.decodeMap (fibrant X) (line X index ends typed)
    exact (congrArg decode.apply (to_from X index ends typed (encode.apply point))).trans
      (Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.decode_encode point.2)))

def code : Map (S.space X) russellUniverse.{u} :=
  SmallDisplayedPaths.code (fibrant X) (line X index ends typed)

theorem code_reads : Russell.decodeFibrant (code X index ends typed) = family X index ends typed :=
  SmallDisplayedPaths.decode_code (fibrant X) (line X index ends typed)

theorem reads_parameter {d : Nat} (point : (relatives X index ends).At d) :
    (family X index ends typed).family.projection.apply ((literalIso X index ends typed).forward.apply point) =
      (read (SignatureNativeArityMotions.projection B) index ends point).parameter :=
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeArityIdentityDisplays
