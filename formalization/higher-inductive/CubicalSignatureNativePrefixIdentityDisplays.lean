import CubicalSignatureNativePrefixIdentityInputs
import CubicalSignatureNativeDependentSortDisplays
import CubicalSmallDisplayedPaths

namespace NatCubical.Glue.Sections.SignatureNativePrefixIdentityDisplays

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism indices totals projection)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open SignatureNativePrefixIdentityInputs (identityArity read write parameter)
open SignatureNativeDependentSortDisplays (fibrant pack unpack pack_projection unpack_projection pack_unpack unpack_pack)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps
  (Iso)

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths constant)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (X : C.Obj)
  (index : Morphism S (indices P)) (ends : Bool → Morphism S (totals P))
  (typed : ∀ side, ((ends side).map X).thenMap (carrier.obj X).projection.value = index.map X)

abbrev relatives := (identityArity (projection P) index ends).space X

/-- This is the actual displayed identity of the two named members in the chosen index fibre. -/
def line : PathLine (S.space X) (fibrant (carrier.obj X)).family.projection where
  line point := (carrier.obj X).index.family.total.restrict ((index.map X).apply point) CubeSub.weaken
  natural point sub :=
    (restrict_weaken_lift (carrier.obj X).index.family.total ((index.map X).apply point) sub).trans
      (congrArg (fun value => (carrier.obj X).index.family.total.restrict value CubeSub.weaken) ((index.map X).natural point sub))
  endpoint side := ((ends side).map X).thenMap (pack (carrier.obj X))
  endpoint_at side point :=
    (congrArg (fun map => map.apply (((ends side).map X).apply point)) (pack_projection (carrier.obj X))).trans
      ((congrArg (fun map => map.apply point) (typed side)).trans
        (restrict_weaken_close (carrier.obj X).index.family.total ((index.map X).apply point) side).symm)

private def toWide : Map (relatives X index ends) (line X index ends typed).displayed.total where
  apply point :=
    let old := read (projection P) index ends point
    ⟨old.parameter, {
      value := (pack (carrier.obj X)).apply old.line
      atLine := (congrArg (fun map => map.apply old.line) (pack_projection (carrier.obj X))).trans old.projects
      endpoint side := ((pack (carrier.obj X)).natural old.line (CubeSub.close side)).trans
        (congrArg (pack (carrier.obj X)).apply (old.endpoint side)) }⟩
  natural point sub := by
    apply Sigma.ext
    · rfl
    apply PathLine.Member.heq_value rfl
    exact (pack (carrier.obj X)).natural (read (projection P) index ends point).line sub.lift

private def fromWide : Map (line X index ends typed).displayed.total (relatives X index ends) where
  apply point := write (projection P) index ends {
    parameter := point.1
    line := (unpack (carrier.obj X)).apply point.2.value
    endpoint side := ((unpack (carrier.obj X)).natural point.2.value (CubeSub.close side)).trans
      ((congrArg (unpack (carrier.obj X)).apply (point.2.endpoint side)).trans
        (unpack_pack (carrier.obj X) (((ends side).map X).apply point.1)))
    projects := (congrArg (fun map => map.apply point.2.value) (unpack_projection (carrier.obj X))).trans point.2.atLine }
  natural point sub := Subtype.ext (Prod.ext rfl ((unpack (carrier.obj X)).natural point.2.value sub.lift))

private theorem from_to {d : Nat} (point : (relatives X index ends).At d) :
    (fromWide X index ends typed).apply ((toWide X index ends typed).apply point) = point :=
  Subtype.ext (Prod.ext rfl (unpack_pack (carrier.obj X) (read (projection P) index ends point).line))

private theorem to_from {d : Nat} (point : (line X index ends typed).displayed.total.At d) :
    (toWide X index ends typed).apply ((fromWide X index ends typed).apply point) = point :=
  Sigma.ext rfl (PathLine.Member.heq_value rfl (pack_unpack (carrier.obj X) point.2.value))

abbrev family := SmallDisplayedPaths.fibrant (fibrant (carrier.obj X)) (line X index ends typed)

/-- The generated relative identity is the literal small Russell path display. -/
def literalIso : Iso (relatives X index ends) (family X index ends typed).family.total where
  forward := (toWide X index ends typed).thenMap (SmallDisplayedPaths.decodeMap (fibrant (carrier.obj X)) (line X index ends typed))
  backward := (SmallDisplayedPaths.encodeMap (fibrant (carrier.obj X)) (line X index ends typed)).thenMap (fromWide X index ends typed)
  backward_forward point := by
    let wide := (toWide X index ends typed).apply point
    have same : (SmallDisplayedPaths.encodeMap (fibrant (carrier.obj X)) (line X index ends typed)).apply
        ((SmallDisplayedPaths.decodeMap (fibrant (carrier.obj X)) (line X index ends typed)).apply wide) = wide :=
      Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.encode_decode wide.2))
    exact (congrArg (fromWide X index ends typed).apply same).trans (from_to X index ends typed point)
  forward_backward point := by
    let encode := SmallDisplayedPaths.encodeMap (fibrant (carrier.obj X)) (line X index ends typed)
    let decode := SmallDisplayedPaths.decodeMap (fibrant (carrier.obj X)) (line X index ends typed)
    exact (congrArg decode.apply (to_from X index ends typed (encode.apply point))).trans
      (Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.decode_encode point.2)))

def code : Map (S.space X) russellUniverse.{u} :=
  SmallDisplayedPaths.code (fibrant (carrier.obj X)) (line X index ends typed)

theorem code_reads : Russell.decodeFibrant (code X index ends typed) = family X index ends typed :=
  SmallDisplayedPaths.decode_code (fibrant (carrier.obj X)) (line X index ends typed)

theorem reads_parameter {d : Nat} (point : (relatives X index ends).At d) :
    (family X index ends typed).family.projection.apply ((literalIso X index ends typed).forward.apply point) =
      (read (projection P) index ends point).parameter :=
  rfl

theorem reads_projection :
    (literalIso X index ends typed).forward.thenMap (family X index ends typed).family.projection =
      (parameter (projection P) index ends).map X :=
  Map.equal_of_apply_eq fun point => reads_parameter X index ends typed point

private def wideProof : Map (line X index ends typed).displayed.total (paths (carrier.obj X).total.family.total) where
  apply point := (unpack (carrier.obj X)).apply point.2.value
  natural point sub := (unpack (carrier.obj X)).natural point.2.value sub.lift

/-- Read the complete line in the original native total carrier. -/
def proofLine : Map (family X index ends typed).family.total (paths (carrier.obj X).total.family.total) :=
  (SmallDisplayedPaths.encodeMap (fibrant (carrier.obj X)) (line X index ends typed)).thenMap
    (wideProof X index ends typed)

theorem reads_proof {d : Nat} (point : (relatives X index ends).At d) :
    (proofLine X index ends typed).apply ((literalIso X index ends typed).forward.apply point) =
      (read (projection P) index ends point).line := by
  let wide := (toWide X index ends typed).apply point
  let encode := SmallDisplayedPaths.encodeMap (fibrant (carrier.obj X)) (line X index ends typed)
  let decode := SmallDisplayedPaths.decodeMap (fibrant (carrier.obj X)) (line X index ends typed)
  have same : encode.apply (decode.apply wide) = wide :=
    Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.encode_decode wide.2))
  exact (congrArg (wideProof X index ends typed).apply same).trans
    (unpack_pack (carrier.obj X) (read (projection P) index ends point).line)

theorem reads_line :
    (literalIso X index ends typed).forward.thenMap (proofLine X index ends typed) =
      (SignatureNativePrefixIdentityInputs.line (projection P) index ends).map X :=
  Map.equal_of_apply_eq fun point => reads_proof X index ends typed point

theorem names_parameter {d : Nat} (point : (family X index ends typed).family.total.At d) :
    (read (projection P) index ends ((literalIso X index ends typed).backward.apply point)).parameter = point.1 :=
  rfl

theorem names_proof {d : Nat} (point : (family X index ends typed).family.total.At d) :
    (read (projection P) index ends ((literalIso X index ends typed).backward.apply point)).line =
      (proofLine X index ends typed).apply point :=
  rfl

theorem proof_endpoint (side : Bool) :
    (proofLine X index ends typed).thenMap (endpoint (carrier.obj X).total.family.total side) =
      (family X index ends typed).family.projection.thenMap ((ends side).map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  let wide := (SmallDisplayedPaths.encodeMap (fibrant (carrier.obj X)) (line X index ends typed)).apply point
  exact ((unpack (carrier.obj X)).natural wide.2.value (CubeSub.close side)).trans
    ((congrArg (unpack (carrier.obj X)).apply (wide.2.endpoint side)).trans
      (unpack_pack (carrier.obj X) (((ends side).map X).apply point.1)))

theorem proof_projects :
    (proofLine X index ends typed).thenMap (applyPaths (carrier.obj X).projection.value) =
      ((family X index ends typed).family.projection.thenMap (index.map X)).thenMap (constant (carrier.obj X).index.family.total) :=
  Map.equal_of_apply_eq fun point => by
    let wide := (SmallDisplayedPaths.encodeMap (fibrant (carrier.obj X)) (line X index ends typed)).apply point
    exact (congrArg (fun map => map.apply wide.2.value) (unpack_projection (carrier.obj X))).trans wide.2.atLine

end
end NatCubical.Glue.Sections.SignatureNativePrefixIdentityDisplays
