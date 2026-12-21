import CubicalSignatureNativePrefixCodeLineCanonicalTables
import CubicalSignatureNativePrefixCodeLineTableMaps

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineCanonicalArrows

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category forget)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativePrefixCodeLineCanonicalTables (whole low high pack pack_low pack_high atSigned atSigned_base
  whole_ext atSigned_low_name atSigned_high_name model chart chart_base_forward include_reads signed_ext)
open SignatureNativePrefixCodeLineSignedTables (table oppositeEndSingleton)
open SignatureNativePrefixCodeLineTableMaps (map_signed)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u

noncomputable section

private theorem opposite_ext {A : Context.{u}} (side : Bool) (F : Fibrant.{u+1,u} A) {d : Nat}
    (point : A.At d) {first next : (table A side F).total.At d}
    (one : first.1 = (endpointMap A (!side)).apply point) (two : next.1 = (endpointMap A (!side)).apply point) : first = next := by
  let includeMap := ((table A side F).reindexFamilyMap (endpointMap A (!side))).value
  let lift := (table A side F).reindexLift (endpointMap A (!side))
  have same := (oppositeEndSingleton A side F).thin point (lift.lift_parameter point first one)
    (lift.lift_parameter point next two)
  exact (lift.lift_value point first one).symm.trans ((congrArg includeMap.apply same).trans (lift.lift_value point next two))

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (source : Model ends) {Y : P.models.Obj} (f : P.models.Hom source.old Y)
  (fills : ∀ side, UniformFillers (over := ((ends side).family Y).family.projection) Cofibrations.original)

private abbrev A := S.space Y
private abbrev E := fun side => (ends side).family Y
private abbrev change := (cylinder S).change f
private abbrev mapping := SignatureNativePrefixCodeLineTableMaps.map source f

private theorem packing_base {d : Nat} (point : source.native.total.At d) :
    ((mapping source f true).value.apply point).1 = ((mapping source f false).value.apply point).1 :=
  ((mapping source f true).over point).trans ((mapping source f false).over point).symm

private def packed : Map source.native.total (whole (A (S := S) (Y := Y)) (E (ends := ends) (Y := Y)) fills).family.total :=
  pack _ _ fills (mapping source f false).value (mapping source f true).value (packing_base source f)

theorem packed_low {d : Nat} (point : source.native.total.At d) :
    (low _ _ fills).value.apply ((packed source f fills).apply point) = (mapping source f false).value.apply point :=
  pack_low _ _ fills _ _ (packing_base source f) point

theorem packed_high {d : Nat} (point : source.native.total.At d) :
    (high _ _ fills).value.apply ((packed source f fills).apply point) = (mapping source f true).value.apply point :=
  pack_high _ _ fills _ _ (packing_base source f) point

private theorem packed_base {d : Nat} (point : source.native.total.At d) :
    ((packed source f fills).apply point).1 = (change source f).apply point.1 :=
  (congrArg Sigma.fst (packed_low source f fills point)).trans ((mapping source f false).over point)

private theorem signed_base (side : Bool) {d : Nat} (point : ((ends side).family source.old).family.total.At d) :
    ((packed source f fills).apply ((source.includeEnd side).value.apply point)).1 =
      ((signed S side).map Y).apply (((ends side).change f).value.apply point).1 :=
  (packed_base source f fills _).trans
    ((congrArg (change source f).apply ((source.includeEnd side).over point)).trans
      ((congrArg (fun map => map.apply point.1) ((signed S side).natural f)).trans
        (congrArg ((signed S side).map Y).apply (((ends side).change f).over point).symm)))

private theorem packed_signed (side : Bool) {d : Nat} (point : ((ends side).family source.old).family.total.At d) :
    (packed source f fills).apply ((source.includeEnd side).value.apply point) =
      (atSigned _ _ fills side).apply (((ends side).change f).value.apply point) := by
  cases side with
  | false =>
    apply whole_ext _ _ fills
    · exact (packed_low source f fills _).trans
        ((congrArg (fun map => map.apply point) (map_signed source f false)).trans (atSigned_low_name _ _ fills _).symm)
    · exact opposite_ext true ((ends true).family Y) _ (signed_base source f fills false point)
        (atSigned_base _ _ fills false _)
  | true =>
    apply whole_ext _ _ fills
    · exact opposite_ext false ((ends false).family Y) _ (signed_base source f fills true point)
        (atSigned_base _ _ fills true _)
    · exact (packed_high source f fills _).trans
        ((congrArg (fun map => map.apply point) (map_signed source f true)).trans (atSigned_high_name _ _ fills _).symm)

/-- The strict arrow into the canonical cylinder over a specified old
    arrow is obtained by tabulating the actual two transported endpoints. -/
def into : Arrow source (model Y fills) where
  native := ⟨f, ⟨(packed source f fills).thenMap (chart Y fills).forward,
    fun point => (chart_base_forward Y fills _).trans (packed_base source f fills point)⟩⟩
  atEnd side := Map.equal_of_apply_eq fun point =>
    (congrArg (chart Y fills).forward.apply (packed_signed source f fills side point)).trans
      ((congrArg (chart Y fills).forward.apply (include_reads Y fills side (((ends side).change f).value.apply point))).symm.trans
        ((chart Y fills).forward_backward _))

theorem into_low {d : Nat} (point : source.native.total.At d) :
    (low _ _ fills).value.apply ((chart Y fills).backward.apply ((into source f fills).native.value.value.apply point)) =
      (mapping source f false).value.apply point :=
  (congrArg (low _ _ fills).value.apply ((chart Y fills).backward_forward _)).trans (packed_low source f fills point)

theorem into_high {d : Nat} (point : source.native.total.At d) :
    (high _ _ fills).value.apply ((chart Y fills).backward.apply ((into source f fills).native.value.value.apply point)) =
      (mapping source f true).value.apply point :=
  (congrArg (high _ _ fills).value.apply ((chart Y fills).backward_forward _)).trans (packed_high source f fills point)

variable {source} in
/-- A strict arrow into a canonical line is determined by its old arrow.
    At every signed probe both arrows read the original signed inclusion. -/
theorem into_ext {first next : Arrow source (model Y fills)}
    (same : first.native.old = next.native.old) : first = next := by
  apply Arrow.ext
  apply SignatureNativePrefixUniverseModels.Arrow.ext same
  apply Map.equal_of_apply_eq
  intro d point
  let left := first.native.value.value.apply point
  let right := next.native.value.value.apply point
  have bases : left.1 = right.1 := (first.native.value.over point).trans
    ((congrArg (fun f => (change source f).apply point.1) same).trans (next.native.value.over point).symm)
  apply signed_ext Y fills bases
  intro side e sub active
  let probe := source.native.total.restrict point sub
  have sign : (source.native.projection.apply probe).2 = RelativeMapHomotopy.endPosition side :=
    (congrArg Prod.snd (source.native.projection.natural point sub)).symm.trans
      ((congrArg (fun time => (representable 1).restrict time sub) (congrArg Prod.snd (first.native.value.over point)).symm).trans active)
  have atSource : source.native.projection.apply probe =
      ((signed S side).map source.old).apply (source.native.projection.apply probe).1 := Prod.ext rfl sign
  let endValue := (source.includeEnd_lift side).lift (source.native.projection.apply probe).1 probe atSource
  have reads : (source.includeEnd side).value.apply endValue = probe := (source.includeEnd_lift side).lift_value _ _ _
  have leftReads := congrArg (fun map => map.apply endValue) (first.atEnd side)
  have rightReads := congrArg (fun map => map.apply endValue) (next.atEnd side)
  exact (first.native.value.value.natural point sub).trans
    ((congrArg first.native.value.value.apply reads.symm).trans
      (leftReads.trans ((congrArg (fun f => (model Y fills).includeEnd side |>.value.apply (((ends side).change f).value.apply endValue))
        same).trans (rightReads.symm.trans ((congrArg next.native.value.value.apply reads).trans
        (next.native.value.value.natural point sub).symm)))))

variable (fillsAll : ∀ X : P.models.Obj, ∀ side,
  UniformFillers (over := ((ends side).family X).family.projection) Cofibrations.original)

def sectionFunctor : Functor P.models (category ends) where
  obj X := model X (fillsAll X)
  map {X Y} f := into (model X (fillsAll X)) f (fillsAll Y)
  map_id X := into_ext (fills := fillsAll X) rfl
  map_comp {_ _ Z} _ _ := into_ext (fills := fillsAll Z) rfl

theorem section_forget : (sectionFunctor fillsAll).comp (forget ends) = Nerve.identity P.models :=
  Functor.ext rfl HEq.rfl

/-- Send every whole line to the canonical line at its earlier model. -/
def collapse : Transformation (Nerve.identity (category ends)) ((forget ends).comp (sectionFunctor fillsAll)) where
  component X := into X (P.models.id X.old) (fillsAll X.old)
  natural {_ Y} f := into_ext (fills := fillsAll Y.old) ((P.models.then_id f.native.old).trans (P.models.id_then _).symm)

theorem collapse_old (X : Model ends) : ((collapse fillsAll).component X).native.old = P.models.id X.old := rfl

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineCanonicalArrows
