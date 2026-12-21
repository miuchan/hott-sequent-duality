import CubicalSignatureNativePrefixCodeLineSignedTables
import CubicalSignatureNativePrefixProductBinderSections

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineTableMaps

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open SignatureNativePrefixCodeLineSignedTables (domain parameter value table name name_coordinate)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativePrefixProductBinderSections (curryMap)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SmallDisplayedProducts (encodeMap decodeMap)
open DependentProduct (Section evaluate evaluate_eq)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (source : Model ends) {Y : P.models.Obj} (f : P.models.Hom source.old Y) (side : Bool)

private abbrev slotDomain := domain (S.space Y) side
private abbrev targetValue := (value (S.space Y) side ((ends side).family Y)).family
private abbrev baseChange := (cylinder S).change f
private abbrev base := source.native.projection.thenMap (baseChange source f)

abbrev Input := (slotDomain (S := S) (Y := Y) side).projection.pullback (base source f)

private abbrev inputSlot := (slotDomain (S := S) (Y := Y) side).projection.pullbackForget (base source f)

private theorem signed_source {d : Nat} (point : (Input source f side).At d) :
    source.native.projection.apply point.val.1 =
      ((signed S side).map source.old).apply (source.native.projection.apply point.val.1).1 :=
  Prod.ext rfl ((congrArg Prod.snd point.property).symm.trans point.val.2.2.down)

/-- Read the actual source value at a pulled signed slot. The older
    arrow transports its arity and leaves the interval coordinate fixed. -/
def readSource : Map (Input source f side) ((ends side).family source.old).family.total where
  apply point := (source.includeEnd_lift side).lift (source.native.projection.apply point.val.1).1
    point.val.1 (signed_source source f side point)
  natural point sub := by
    let incl := source.includeEnd_lift side
    let here := (source.native.projection.apply point.val.1).1
    let there := (source.native.projection.apply (source.native.total.restrict point.val.1 sub)).1
    let read := incl.lift here point.val.1 (signed_source source f side point)
    let moved := (Input source f side).restrict point sub
    apply incl.ext
    · exact ((ends side).family source.old).family.projection.natural read sub |>.trans
        ((congrArg ((S.space source.old).restrict · sub) (incl.lift_parameter here point.val.1 _)).trans
          ((congrArg Prod.fst (source.native.projection.natural point.val.1 sub)).symm.trans
            (incl.lift_parameter there moved.val.1 _).symm))
    · exact ((source.includeEnd side).value.natural read sub).symm.trans
        ((congrArg (source.native.total.restrict · sub) (incl.lift_value here point.val.1 _)).trans
          (incl.lift_value there moved.val.1 _).symm)

theorem readSource_base {d : Nat} (point : (Input source f side).At d) :
    ((ends side).family source.old).family.projection.apply ((readSource source f side).apply point) =
      (source.native.projection.apply point.val.1).1 :=
  (source.includeEnd_lift side).lift_parameter _ _ _

theorem readSource_include {d : Nat} (point : (Input source f side).At d) :
    (source.includeEnd side).value.apply ((readSource source f side).apply point) = point.val.1 :=
  (source.includeEnd_lift side).lift_value _ _ _

private abbrev transported := (readSource source f side).thenMap ((ends side).change f).value

private theorem transported_base {d : Nat} (point : (Input source f side).At d) :
    ((ends side).family Y).family.projection.apply ((transported source f side).apply point) =
      (parameter (S.space Y) side).apply ((inputSlot source f side).apply point) :=
  (((ends side).change f).over ((readSource source f side).apply point)).trans
    ((congrArg (S.change f).apply (readSource_base source f side point)).trans
      (congrArg Prod.fst point.property).symm)

private abbrev targetChart := ((ends side).family Y).family.reindexFamilyMap (parameter (S.space Y) side)
private abbrev targetLift := ((ends side).family Y).family.reindexLift (parameter (S.space Y) side)

/-- The body reads the prescribed endpoint and then the actual change of
    that endpoint along the earlier arrow. -/
def body : Map (Input source f side) (targetValue (ends := ends) (Y := Y) side).total :=
  liftMap (targetLift (ends := ends) (Y := Y) side) (inputSlot source f side) (transported source f side)
    (transported_base source f side)

theorem body_slot : (body source f side).thenMap (targetValue (ends := ends) (Y := Y) side).projection = inputSlot source f side :=
  Map.equal_of_apply_eq fun point => (targetLift (ends := ends) (Y := Y) side).lift_parameter _ _ (transported_base source f side point)

theorem body_reads {d : Nat} (point : (Input source f side).At d) :
    (targetChart (ends := ends) (Y := Y) side).value.apply ((body source f side).apply point) =
      ((ends side).change f).value.apply ((readSource source f side).apply point) :=
  (targetLift (ends := ends) (Y := Y) side).lift_value _ _ (transported_base source f side point)

/-- Curry the actual body in the small signed table. -/
def map : FamilyMap source.native.projection (table (S.space Y) side ((ends side).family Y)).projection
    (baseChange source f) :=
  ⟨(curryMap (slotDomain (S := S) (Y := Y) side).projection (targetValue (ends := ends) (Y := Y) side).projection
    (base source f) (body source f side) (body_slot source f side)).thenMap
    (decodeMap (slotDomain (S := S) (Y := Y) side) (targetValue (ends := ends) (Y := Y) side)), fun _ => rfl⟩

private abbrev encode := encodeMap (slotDomain (S := S) (Y := Y) side) (targetValue (ends := ends) (Y := Y) side)

abbrev Slot := (slotDomain (S := S) (Y := Y) side).total

def probe {d e : Nat} (point : source.native.total.At d) (sub : CubeSub d e)
    (slot : (Slot (S := S) (Y := Y) side).At e)
    (named : slot.1 = (Cylinder (S.space Y)).restrict
      ((base source f).apply point) sub) : (Input source f side).At e :=
  ⟨(source.native.total.restrict point sub, slot), named.trans ((base source f).natural point sub)⟩

theorem map_coordinate {d e : Nat} (point : source.native.total.At d) (sub : CubeSub d e)
    (slot : (Slot (S := S) (Y := Y) side).At e)
    (named : slot.1 = (Cylinder (S.space Y)).restrict
      ((base source f).apply point) sub) :
    ((encode (ends := ends) (Y := Y) side).apply ((map source f side).value.apply point)).2.apply sub slot named =
      (body source f side).apply (probe source f side point sub slot named) := by
  change (SmallDisplayedProducts.Member.encode (SmallDisplayedProducts.Member.decode
    ((curryMap (slotDomain (S := S) (Y := Y) side).projection (targetValue (ends := ends) (Y := Y) side).projection
      (base source f) (body source f side) (body_slot source f side)).apply point).2)).apply sub slot named = _
  let curried := ((curryMap (slotDomain (S := S) (Y := Y) side).projection
    (targetValue (ends := ends) (Y := Y) side).projection
    (base source f) (body source f side) (body_slot source f side)).apply point).2
  exact congrArg (fun chosen => chosen.apply sub slot named) (SmallDisplayedProducts.Member.encode_decode curried)

private theorem readSource_of_include {d : Nat} (point : (Input source f side).At d)
    (value : ((ends side).family source.old).family.total.At d)
    (reads : point.val.1 = (source.includeEnd side).value.apply value) :
    (readSource source f side).apply point = value := by
  apply (source.includeEnd_lift side).ext
  · exact (readSource_base source f side point).trans
      ((congrArg (fun cube => (source.native.projection.apply cube).1) reads).trans
        (congrArg Prod.fst ((source.includeEnd side).over value)))
  · exact (readSource_include source f side point).trans reads

/-- On the given sign the map names the actual transported old endpoint
    value. Both equations retain the original signed inclusion. -/
theorem map_signed : (source.includeEnd side).value.thenMap (map source f side).value =
    ((ends side).change f).value.thenMap (name (S.space Y) side ((ends side).family Y)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let original := (source.includeEnd side).value.apply point
  let transported := ((ends side).change f).value.apply point
  let first := (map source f side).value.apply original
  let next := (name (S.space Y) side ((ends side).family Y)).apply transported
  let decode := decodeMap (slotDomain (S := S) (Y := Y) side) (targetValue (ends := ends) (Y := Y) side)
  let encode := encode (ends := ends) (Y := Y) side
  have bases : first.1 = next.1 :=
    ((map source f side).over original).trans
      ((congrArg (baseChange source f).apply ((source.includeEnd side).over point)).trans
        ((congrArg (fun m => m.apply point.1) ((signed S side).natural f)).trans
          (congrArg ((signed S side).map Y).apply (((ends side).change f).over point).symm)))
  have tables : encode.apply first = encode.apply next := by
    refine Sigma.ext bases (Section.dependent_ext bases ?_)
    intro e sub slot before after
    let l := (encode.apply first).2
    let r := (encode.apply next).2
    have agrees : slot.1 = (Cylinder (S.space Y)).restrict ((base source f).apply original) sub :=
      before.trans (congrArg (fun cube => (Cylinder (S.space Y)).restrict cube sub)
        ((map source f side).over original))
    let pulled := probe source f side original sub slot agrees
    apply (targetLift (ends := ends) (Y := Y) side).ext
    · exact (l.atArgument sub slot before).trans (r.atArgument sub slot after).symm
    · refine (congrArg (targetChart (ends := ends) (Y := Y) side).value.apply
        (map_coordinate source f side original sub slot agrees)).trans ?_
      refine (body_reads source f side pulled).trans ?_
      have readSame : (readSource source f side).apply pulled = ((ends side).family source.old).family.total.restrict point sub :=
        readSource_of_include source f side pulled _ ((source.includeEnd side).value.natural point sub)
      exact (congrArg ((ends side).change f).value.apply readSame).trans
        ((((ends side).change f).value.natural point sub).symm.trans
          (name_coordinate (S.space Y) side ((ends side).family Y) transported sub slot after).symm)
  exact (SmallDisplayedProducts.decodeMap_encodeMap _ _ first).symm.trans
    ((congrArg decode.apply tables).trans (SmallDisplayedProducts.decodeMap_encodeMap _ _ next))

private abbrev ToTable := FamilyMap source.native.projection
  (table (S.space Y) side ((ends side).family Y)).projection (baseChange source f)

private theorem coordinate_reads (arrow : ToTable source f side)
    (reads : (source.includeEnd side).value.thenMap arrow.value =
      ((ends side).change f).value.thenMap (name (S.space Y) side ((ends side).family Y)))
    {d e : Nat} (point : source.native.total.At d) (sub : CubeSub d e)
    (slot : (Slot (S := S) (Y := Y) side).At e)
    (named : slot.1 = (Cylinder (S.space Y)).restrict (arrow.value.apply point).1 sub) :
    (targetChart (ends := ends) (Y := Y) side).value.apply
      (((encode (ends := ends) (Y := Y) side).apply (arrow.value.apply point)).2.apply sub slot named) =
    ((ends side).change f).value.apply ((readSource source f side).apply
      (probe source f side point sub slot (named.trans (congrArg (fun cube => (Cylinder (S.space Y)).restrict cube sub)
        (arrow.over point))))) := by
  let encode := encode (ends := ends) (Y := Y) side
  let read := targetChart (ends := ends) (Y := Y) side
  let current := encode.apply (arrow.value.apply point)
  let large := DependentProduct.displayed (slotDomain (S := S) (Y := Y) side).projection
    (targetValue (ends := ends) (Y := Y) side).projection
  let moved := large.total.restrict current sub
  let pulled := probe source f side point sub slot (named.trans
    (congrArg (fun cube => (Cylinder (S.space Y)).restrict cube sub) (arrow.over point)))
  let sourceEnd := (readSource source f side).apply pulled
  let targetEnd := ((ends side).change f).value.apply sourceEnd
  let atEnd := encode.apply ((name (S.space Y) side ((ends side).family Y)).apply targetEnd)
  have namedMoved : slot.1 = moved.1 := named
  have readAtIdentity : evaluate moved slot namedMoved = current.2.apply sub slot named :=
    current.2.congruent (fun axis valuation =>
      congrArg (fun (cube : CubeSub d e) => (cube axis).erase.eval valuation) (cube_right_identity sub)) slot
      (named.trans (congrArg ((Cylinder (S.space Y)).restrict current.1) (cube_right_identity sub)).symm) named
  have old := (readSource_include source f side pulled).symm
  have onSign : arrow.value.apply (source.native.total.restrict point sub) =
      (name (S.space Y) side ((ends side).family Y)).apply targetEnd :=
    (congrArg arrow.value.apply old).trans (congrArg (fun map => map.apply sourceEnd) reads)
  have moved_end : moved = atEnd :=
    (encode.natural (arrow.value.apply point) sub).trans
      (congrArg encode.apply ((arrow.value.natural point sub).trans onSign))
  have namedEnd := namedMoved.trans (congrArg Sigma.fst moved_end)
  refine (congrArg read.value.apply (readAtIdentity.symm.trans (evaluate_eq moved_end rfl namedMoved namedEnd))).trans ?_
  exact (name_coordinate (S.space Y) side ((ends side).family Y) targetEnd CubeSub.identity slot
    (namedEnd.trans ((Cylinder (S.space Y)).identity atEnd.1).symm)).trans
      (((ends side).family Y).family.total.identity targetEnd)

/-- A strict map into a signed table is determined by the old arrow
    and its whole original signed field, in every cubical degree. -/
theorem map_unique (arrow : ToTable source f side)
    (reads : (source.includeEnd side).value.thenMap arrow.value =
      ((ends side).change f).value.thenMap (name (S.space Y) side ((ends side).family Y))) :
    arrow = map source f side := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let first := arrow.value.apply point
  let next := (map source f side).value.apply point
  let decode := decodeMap (slotDomain (S := S) (Y := Y) side) (targetValue (ends := ends) (Y := Y) side)
  let encode := encode (ends := ends) (Y := Y) side
  have bases : first.1 = next.1 := (arrow.over point).trans ((map source f side).over point).symm
  have tables : encode.apply first = encode.apply next := by
    refine Sigma.ext bases (Section.dependent_ext bases ?_)
    intro e sub slot before after
    apply (targetLift (ends := ends) (Y := Y) side).ext
    · exact ((encode.apply first).2.atArgument sub slot before).trans ((encode.apply next).2.atArgument sub slot after).symm
    · exact (coordinate_reads source f side arrow reads point sub slot before).trans
        (coordinate_reads source f side (map source f side) (map_signed source f side) point sub slot after).symm
  exact (SmallDisplayedProducts.decodeMap_encodeMap _ _ first).symm.trans
    ((congrArg decode.apply tables).trans (SmallDisplayedProducts.decodeMap_encodeMap _ _ next))

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineTableMaps
