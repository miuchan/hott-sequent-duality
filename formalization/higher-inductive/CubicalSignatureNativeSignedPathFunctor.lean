import CubicalSignatureNativeSignedMappingPathFactor
import CubicalSignatureNativeRelativeMappingPathContraction

namespace NatCubical.Glue.Sections.SignatureNativeSignedPathFunctor

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeFixedCodeLineTransport (Line Move category)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeUniverseMappingPaths (literal triples pack unpack pack_unpack unpack_pack graph first last trajectory_last)
open SignatureNativeSignedMappingPathFactor (middle read left right graphMove nameMove nameMove_reads read_injective
  read_signed left_marked markedFactor graphMove_reads)
open SignatureNativeRelativeMappingPathContraction (QuasiInverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor Transformation)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A}

private abbrev C := category ends

abbrev identity (X : Line ends) := (category ends).id X

private abbrev k (X : Line ends) := (identity X).whole

abbrev pathLine (X : Line ends) := middle (identity X)

abbrev lower (X : Line ends) := left (identity X)

abbrev upper (X : Line ends) := right (identity X)

abbrev constant (X : Line ends) := graphMove (identity X)

theorem lower_marked (X : Line ends) : Marked (lower X).whole := left_marked (identity X)

theorem upper_marked (X : Line ends) : Marked (upper X).whole :=
  (markedFactor (identity X)
    ((QuasiInverse.ofUniform (f := k X) (UniformFillers.identity X.whole.family.total _)).lastUniform)).right_marked

variable {X Y Z : Line ends} (f : Move ends X Y)

private def literalMap : Map (literal (k X)) (literal (k Y)) where
  apply point := ⟨(f.whole.value.apply point.val.1, f.whole.value.apply point.val.2), Subtype.ext (Prod.ext
    ((f.whole.value.natural point.val.2 (CubeSub.close false)).trans
      (congrArg f.whole.value.apply (congrArg (fun data => data.val.1) point.property)))
    ((f.whole.over point.val.2).trans
      ((congrArg (fun data => data.val.2) point.property).trans
        (congrArg ((Cylinder A).restrict · CubeSub.weaken) (f.whole.over point.val.1)).symm)))⟩
  natural point sub := Subtype.ext (Prod.ext (f.whole.value.natural point.val.1 sub) (f.whole.value.natural point.val.2 sub.lift))

/-- Postcompose both the starting point and the whole path by the same
    strict refinement of the original line. -/
def mapTriples : Arrow (triples (k X)) (triples (k Y)) :=
  ⟨(pack (k X)).thenMap ((literalMap f).thenMap (unpack (k Y))), fun point =>
    f.whole.over ((first (k X)).value.apply point)⟩

private theorem map_packed {d : Nat} (point : (triples (k X)).family.total.At d) :
    (pack (k Y)).apply ((mapTriples f).value.apply point) = (literalMap f).apply ((pack (k X)).apply point) :=
  pack_unpack (k Y) _

theorem mapTriples_first : (mapTriples f).thenFamily (first (k Y)) = (first (k X)).thenFamily f.whole :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun data => data.val.1) (map_packed f point)

private theorem pack_last {d : Nat} (V : Line ends) (point : (triples (k V)).family.total.At d) :
    V.whole.family.total.restrict ((pack (k V)).apply point).val.2 (CubeSub.close true) = (last (k V)).value.apply point :=
  congrArg (fun map => map.value.apply point) (trajectory_last (k V))

theorem mapTriples_last : (mapTriples f).thenFamily (last (k Y)) = (last (k X)).thenFamily f.whole := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (pack_last Y _).symm.trans
    ((congrArg (fun data : (literal (k Y)).At d => Y.whole.family.total.restrict data.val.2 (CubeSub.close true))
      (map_packed f point)).trans
      ((f.whole.value.natural ((pack (k X)).apply point).val.2 (CubeSub.close true)).trans
        (congrArg f.whole.value.apply (pack_last X point))))

private theorem graph_packed {d : Nat} (V : Line ends) (point : V.whole.family.total.At d) :
    ((pack (k V)).apply ((graph (k V)).value.apply point)).val.2 = V.whole.family.total.restrict point CubeSub.weaken := by
  change ((SmallDisplayedPaths.Member.decode (family := V.whole) (line := SignatureNativeUniverseMappingPaths.line (k V))
    _).encode).value = _
  exact congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode _)

theorem mapTriples_graph : (graph (k X)).thenFamily (mapTriples f) = f.whole.thenFamily (graph (k Y)) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let before := (mapTriples f).value.apply ((graph (k X)).value.apply point)
  let after := (graph (k Y)).value.apply (f.whole.value.apply point)
  have payload : (pack (k Y)).apply before = (pack (k Y)).apply after :=
    (map_packed f _).trans (Subtype.ext (Prod.ext rfl
      ((congrArg f.whole.value.apply (graph_packed X point)).trans
        ((f.whole.value.natural point CubeSub.weaken).symm.trans (graph_packed Y (f.whole.value.apply point)).symm))))
  exact (unpack_pack (k Y) before).symm.trans ((congrArg (unpack (k Y)).apply payload).trans (unpack_pack (k Y) after))

theorem mapTriples_id (X : Line ends) : mapTriples (identity X) =
    (SignatureNativeUniverseRoofs.category (Cylinder A)).id (triples (k X)) :=
  FamilyMap.equal_of_value_eq fun point => unpack_pack (k X) point

theorem mapTriples_comp (g : Move ends Y Z) :
    mapTriples ((C (ends := ends)).thenDo f g) = (mapTriples f).thenFamily (mapTriples g) :=
  FamilyMap.equal_of_value_eq fun point => (congrArg (fun payload => (unpack (k Z)).apply ((literalMap g).apply payload))
    (map_packed f point)).symm

private abbrev whole := (read (identity X)).thenFamily (mapTriples f)

private theorem signed (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (whole f).value.apply (((pathLine X).include side).value.apply point) =
      (SignatureNativeSignedMappingPathFactor.signed (identity Y) side).value.apply point :=
  (congrArg (mapTriples f).value.apply (read_signed (identity X) side point)).trans
    ((congrArg (fun map => map.value.apply ((X.include side).value.apply point)) (mapTriples_graph f)).trans
      (congrArg (graph (k Y)).value.apply (congrArg (fun map => map.apply point) (f.signed side))))

def map : Move ends (pathLine X) (pathLine Y) := nameMove (identity Y) (whole f) (signed f)

theorem map_reads : (map f).whole.thenFamily (read (identity Y)) = whole f :=
  nameMove_reads (identity Y) (whole f) (signed f)

theorem map_id (X : Line ends) : map (identity X) = (C (ends := ends)).id (pathLine X) := by
  apply Move.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply read_injective (identity X)
  exact (congrArg (fun arrow => arrow.value.apply point) (map_reads (identity X))).trans
    (congrArg (fun arrow => arrow.value.apply ((read (identity X)).value.apply point)) (mapTriples_id X))

theorem map_comp (g : Move ends Y Z) : map ((C (ends := ends)).thenDo f g) = (C (ends := ends)).thenDo (map f) (map g) := by
  apply Move.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply read_injective (identity Z)
  exact (congrArg (fun arrow => arrow.value.apply point) (map_reads ((C (ends := ends)).thenDo f g))).trans
    ((congrArg (fun arrow => arrow.value.apply ((read (identity X)).value.apply point)) (mapTriples_comp f g)).trans
      ((congrArg (mapTriples g).value.apply (congrArg (fun arrow => arrow.value.apply point) (map_reads f)).symm).trans
        (congrArg (fun arrow => arrow.value.apply ((map f).whole.value.apply point)) (map_reads g)).symm))

/-- Actual signed path objects form a strict functor on fixed-endpoint
    lines, with no preservation of chosen Kan operations required. -/
def paths (ends : Bool → Model A) : Functor (category ends) (category ends) where
  obj := pathLine
  map := map
  map_id := map_id
  map_comp := map_comp

theorem lower_natural : (C (ends := ends)).thenDo (map f) (lower Y) = (C (ends := ends)).thenDo (lower X) f :=
  Move.ext ends ((congrArg (fun arrow => arrow.thenFamily (first (k Y))) (map_reads f)).trans
    (congrArg (read (identity X)).thenFamily (mapTriples_first f)))

theorem upper_natural : (C (ends := ends)).thenDo (map f) (upper Y) = (C (ends := ends)).thenDo (upper X) f :=
  Move.ext ends ((congrArg (fun arrow => arrow.thenFamily (last (k Y))) (map_reads f)).trans
    (congrArg (read (identity X)).thenFamily (mapTriples_last f)))

theorem constant_natural : (C (ends := ends)).thenDo (constant X) (map f) = (C (ends := ends)).thenDo f (constant Y) := by
  apply Move.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply read_injective (identity Y)
  exact (congrArg (fun arrow => arrow.value.apply ((constant X).whole.value.apply point)) (map_reads f)).trans
    ((congrArg (mapTriples f).value.apply (congrArg (fun arrow => arrow.value.apply point) (graphMove_reads (identity X)))).trans
      ((congrArg (fun arrow => arrow.value.apply point) (mapTriples_graph f)).trans
        (congrArg (fun arrow => arrow.value.apply (f.whole.value.apply point)) (graphMove_reads (identity Y))).symm))

def lowerTransformation (ends : Bool → Model A) : Transformation (paths ends) (RoofNerves.Nerve.identity (category ends)) where
  component := lower
  natural := lower_natural

def upperTransformation (ends : Bool → Model A) : Transformation (paths ends) (RoofNerves.Nerve.identity (category ends)) where
  component := upper
  natural := upper_natural

def constantTransformation (ends : Bool → Model A) : Transformation (RoofNerves.Nerve.identity (category ends)) (paths ends) where
  component := constant
  natural arrow := (constant_natural arrow).symm

end
end NatCubical.Glue.Sections.SignatureNativeSignedPathFunctor
