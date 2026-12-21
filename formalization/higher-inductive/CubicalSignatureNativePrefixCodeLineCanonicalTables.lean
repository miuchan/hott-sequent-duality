import CubicalSignatureNativePrefixCodeLineSignedTables
import CubicalSignatureNativePrefixCodeLineKanRealignment

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineCanonicalTables

open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap reindexArrow reindexArrow_apply_project)
open SignatureNativePrefixCodeLineSignedTables
  (domain value table tableFibrant atEndIso atEndIso_over atEndIso_backward_reads oppositeEndSingleton)
open SignatureNativeUniverseMappingPaths (paired leftPoint rightPoint)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeSignedDisplayRealignment (EndpointIso wholeIso prescribedInclude prescribedInclude_exact)
open SignatureNativePrefixCodeLineKanRealignment (fibrant atEnd)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model)
open BoundSides (CubeSub)
open RelativeMapHomotopy (endPosition)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable (A : Context.{u}) (ends : Bool → Fibrant.{u+1,u} A)
  (fill : ∀ side, UniformFillers (over := (ends side).family.projection) Cofibrations.original)

def signedTable (side : Bool) : Fibrant.{u+1,u} (Cylinder A) := tableFibrant A side (ends side) (fill side)

/-- The whole table stores the independent lower and upper data. -/
def whole : Fibrant.{u+1,u} (Cylinder A) :=
  paired (signedTable A ends fill false) (signedTable A ends fill true)

private abbrev first := signedTable A ends fill false
private abbrev second := signedTable A ends fill true

def low : FamilyMap (whole A ends fill).family.projection (first A ends fill).family.projection (Map.identityMap _) :=
  ⟨leftPoint (source := first A ends fill) (target := second A ends fill), fun _ => rfl⟩

def high : FamilyMap (whole A ends fill).family.projection (second A ends fill).family.projection (Map.identityMap _) :=
  ⟨rightPoint (source := first A ends fill) (target := second A ends fill), fun _ => rfl⟩

theorem whole_ext {d : Nat} {a b : (whole A ends fill).family.total.At d}
    (left : (low A ends fill).value.apply a = (low A ends fill).value.apply b)
    (right : (high A ends fill).value.apply a = (high A ends fill).value.apply b) : a = b := by
  rcases a with ⟨base, ⟨l, r⟩⟩
  rcases b with ⟨site, ⟨l', r'⟩⟩
  change (⟨base, l⟩ : (first A ends fill).family.total.At d) = ⟨site, l'⟩ at left
  cases left
  change (⟨base, r⟩ : (second A ends fill).family.total.At d) = ⟨base, r'⟩ at right
  have sides : r = r' := eq_of_heq ((Sigma.mk.injEq _ _ _ _).mp right).2
  cases sides
  rfl

private abbrev lowEnd (side : Bool) := reindexArrow (endpointMap A side) (low A ends fill)
private abbrev highEnd (side : Bool) := reindexArrow (endpointMap A side) (high A ends fill)

private theorem end_ext (side : Bool) {d : Nat} {a b : ((whole A ends fill).reindex (endpointMap A side)).family.total.At d}
    (left : (lowEnd A ends fill side).value.apply a = (lowEnd A ends fill side).value.apply b)
    (right : (highEnd A ends fill side).value.apply a = (highEnd A ends fill side).value.apply b) : a = b := by
  let site := endpointMap A side
  apply (whole A ends fill).family.reindexLift site |>.ext
  · exact ((lowEnd A ends fill side).over a).symm.trans
      ((congrArg Sigma.fst left).trans ((lowEnd A ends fill side).over b))
  · apply whole_ext A ends fill
    · exact (reindexArrow_apply_project site (low A ends fill) a).symm.trans
        ((congrArg ((first A ends fill).family.reindexFamilyMap site).value.apply left).trans
          (reindexArrow_apply_project site (low A ends fill) b))
    · exact (reindexArrow_apply_project site (high A ends fill) a).symm.trans
        ((congrArg ((second A ends fill).family.reindexFamilyMap site).value.apply right).trans
          (reindexArrow_apply_project site (high A ends fill) b))

def lowAt : (side : Bool) → Map (ends side).family.total ((first A ends fill).reindex (endpointMap A side)).family.total
  | false => (atEndIso A false (ends false)).backward
  | true => (ends true).family.projection.thenMap (oppositeEndSingleton A false (ends false)).sectionMap

def highAt : (side : Bool) → Map (ends side).family.total ((second A ends fill).reindex (endpointMap A side)).family.total
  | false => (ends false).family.projection.thenMap (oppositeEndSingleton A true (ends true)).sectionMap
  | true => (atEndIso A true (ends true)).backward

private theorem inverse_base (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    ((atEndIso A side (ends side)).backward.apply point).1 = point.1 :=
  (atEndIso_over A side (ends side) _).symm.trans (congrArg Sigma.fst ((atEndIso A side (ends side)).forward_backward point))

private theorem low_base (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    ((lowAt A ends fill side).apply point).1 = point.1 := by
  cases side with
  | false => exact inverse_base A ends false point
  | true => exact ((oppositeEndSingleton A false (ends false)).chosen point.1).property

private theorem high_base (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    ((highAt A ends fill side).apply point).1 = point.1 := by
  cases side with
  | false => exact ((oppositeEndSingleton A true (ends true)).chosen point.1).property
  | true => exact inverse_base A ends true point

/-- Two maps with the same cylinder parameter give one map into the
    canonical whole table. -/
def pack {D : Presheaf.{u+1}} (left : Map D (first A ends fill).family.total)
    (right : Map D (second A ends fill).family.total)
    (same : ∀ {d} (point : D.At d), (right.apply point).1 = (left.apply point).1) :
    Map D (whole A ends fill).family.total :=
  let L := (second A ends fill).family.reindexLift (first A ends fill).family.projection
  let named := liftMap L left right same
  named.thenMap ⟨fun point => ⟨point.1.1, ⟨point.1.2, point.2⟩⟩, fun _ _ => rfl⟩

theorem pack_low {D : Presheaf.{u+1}} (left : Map D (first A ends fill).family.total)
    (right : Map D (second A ends fill).family.total)
    (same : ∀ {d} (point : D.At d), (right.apply point).1 = (left.apply point).1)
    {d : Nat} (point : D.At d) : (low A ends fill).value.apply ((pack A ends fill left right same).apply point) = left.apply point :=
  (second A ends fill).family.reindexLift (first A ends fill).family.projection |>.lift_parameter _ _ (same point)

theorem pack_high {D : Presheaf.{u+1}} (left : Map D (first A ends fill).family.total)
    (right : Map D (second A ends fill).family.total)
    (same : ∀ {d} (point : D.At d), (right.apply point).1 = (left.apply point).1)
    {d : Nat} (point : D.At d) : (high A ends fill).value.apply ((pack A ends fill left right same).apply point) = right.apply point :=
  (second A ends fill).family.reindexLift (first A ends fill).family.projection |>.lift_value _ _ (same point)

private abbrev lowChart (side : Bool) := (first A ends fill).family.reindexFamilyMap (endpointMap A side)
private abbrev highChart (side : Bool) := (second A ends fill).family.reindexFamilyMap (endpointMap A side)
private abbrev wholeChart (side : Bool) := (whole A ends fill).family.reindexFamilyMap (endpointMap A side)

private theorem atSigned_pair (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (((highAt A ends fill side).thenMap (highChart A ends fill side).value).apply point).1 =
      (((lowAt A ends fill side).thenMap (lowChart A ends fill side).value).apply point).1 :=
  congrArg (endpointMap A side).apply ((high_base A ends fill side point).trans (low_base A ends fill side point).symm)

/-- The prescribed endpoint is recorded in its own signed table. The
    other table has no slot on this part of the cylinder. -/
def atSigned (side : Bool) : Map (ends side).family.total (whole A ends fill).family.total :=
  pack A ends fill ((lowAt A ends fill side).thenMap (lowChart A ends fill side).value)
    ((highAt A ends fill side).thenMap (highChart A ends fill side).value)
    (atSigned_pair A ends fill side)

theorem atSigned_low (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (low A ends fill).value.apply ((atSigned A ends fill side).apply point) =
      (lowChart A ends fill side).value.apply ((lowAt A ends fill side).apply point) :=
  pack_low A ends fill _ _ (atSigned_pair A ends fill side) point

theorem atSigned_high (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (high A ends fill).value.apply ((atSigned A ends fill side).apply point) =
      (highChart A ends fill side).value.apply ((highAt A ends fill side).apply point) :=
  pack_high A ends fill _ _ (atSigned_pair A ends fill side) point

theorem atSigned_base (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    ((atSigned A ends fill side).apply point).1 = (endpointMap A side).apply point.1 :=
  (congrArg Sigma.fst (atSigned_low A ends fill side point)).trans (congrArg (endpointMap A side).apply (low_base A ends fill side point))

theorem atSigned_low_name {d : Nat} (point : (ends false).family.total.At d) :
    (low A ends fill).value.apply ((atSigned A ends fill false).apply point) =
      (SignatureNativePrefixCodeLineSignedTables.name A false (ends false)).apply point :=
  (atSigned_low A ends fill false point).trans (atEndIso_backward_reads A false (ends false) point)

theorem atSigned_high_name {d : Nat} (point : (ends true).family.total.At d) :
    (high A ends fill).value.apply ((atSigned A ends fill true).apply point) =
      (SignatureNativePrefixCodeLineSignedTables.name A true (ends true)).apply point :=
  (atSigned_high A ends fill true point).trans (atEndIso_backward_reads A true (ends true) point)

private def nameEnd (side : Bool) : Map (ends side).family.total ((whole A ends fill).reindex (endpointMap A side)).family.total :=
  liftMap ((whole A ends fill).family.reindexLift (endpointMap A side)) (ends side).family.projection
    (atSigned A ends fill side) (atSigned_base A ends fill side)

private theorem nameEnd_reads (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (wholeChart A ends fill side).value.apply ((nameEnd A ends fill side).apply point) =
      (atSigned A ends fill side).apply point :=
  ((whole A ends fill).family.reindexLift (endpointMap A side)).lift_value point.1 ((atSigned A ends fill side).apply point)
    (atSigned_base A ends fill side point)

private theorem nameEnd_base (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    ((nameEnd A ends fill side).apply point).1 = point.1 :=
  ((whole A ends fill).family.reindexLift (endpointMap A side)).lift_parameter point.1 ((atSigned A ends fill side).apply point)
    (atSigned_base A ends fill side point)

private theorem nameEnd_low (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (lowEnd A ends fill side).value.apply ((nameEnd A ends fill side).apply point) = (lowAt A ends fill side).apply point := by
  apply ((first A ends fill).family.reindexLift (endpointMap A side)).ext
  · exact ((lowEnd A ends fill side).over _).trans
      ((nameEnd_base A ends fill side point).trans (low_base A ends fill side point).symm)
  · exact (reindexArrow_apply_project (endpointMap A side) (low A ends fill) _).trans
      ((congrArg (low A ends fill).value.apply (nameEnd_reads A ends fill side point)).trans (atSigned_low A ends fill side point))

private theorem nameEnd_high (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (highEnd A ends fill side).value.apply ((nameEnd A ends fill side).apply point) = (highAt A ends fill side).apply point := by
  apply ((second A ends fill).family.reindexLift (endpointMap A side)).ext
  · exact ((highEnd A ends fill side).over _).trans
      ((nameEnd_base A ends fill side point).trans (high_base A ends fill side point).symm)
  · exact (reindexArrow_apply_project (endpointMap A side) (high A ends fill) _).trans
      ((congrArg (high A ends fill).value.apply (nameEnd_reads A ends fill side point)).trans (atSigned_high A ends fill side point))

private def readEnd : (side : Bool) → Map ((whole A ends fill).reindex (endpointMap A side)).family.total (ends side).family.total
  | false => (lowEnd A ends fill false).value.thenMap (atEndIso A false (ends false)).forward
  | true => (highEnd A ends fill true).value.thenMap (atEndIso A true (ends true)).forward

private theorem readEnd_base (side : Bool) {d : Nat} (point : ((whole A ends fill).reindex (endpointMap A side)).family.total.At d) :
    ((readEnd A ends fill side).apply point).1 = point.1 := by
  cases side with
  | false => exact (atEndIso_over A false (ends false) _).trans ((lowEnd A ends fill false).over point)
  | true => exact (atEndIso_over A true (ends true) _).trans ((highEnd A ends fill true).over point)

private theorem read_named (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (readEnd A ends fill side).apply ((nameEnd A ends fill side).apply point) = point := by
  cases side with
  | false =>
    exact (congrArg (atEndIso A false (ends false)).forward.apply (nameEnd_low A ends fill false point)).trans
      ((atEndIso A false (ends false)).forward_backward point)
  | true =>
    exact (congrArg (atEndIso A true (ends true)).forward.apply (nameEnd_high A ends fill true point)).trans
      ((atEndIso A true (ends true)).forward_backward point)

private theorem named_read (side : Bool) {d : Nat} (point : ((whole A ends fill).reindex (endpointMap A side)).family.total.At d) :
    (nameEnd A ends fill side).apply ((readEnd A ends fill side).apply point) = point := by
  apply end_ext A ends fill side
  · rw [nameEnd_low]
    cases side with
    | false => exact (atEndIso A false (ends false)).backward_forward _
    | true => apply (oppositeEndSingleton A false (ends false)).thin point.1 _ ((lowEnd A ends fill true).over point)
              exact (low_base A ends fill true _).trans (readEnd_base A ends fill true point)
  · rw [nameEnd_high]
    cases side with
    | false => apply (oppositeEndSingleton A true (ends true)).thin point.1 _ ((highEnd A ends fill false).over point)
               exact (high_base A ends fill false _).trans (readEnd_base A ends fill false point)
    | true => exact (atEndIso A true (ends true)).backward_forward _

/-- Evaluation at a signed face and naming its only relevant table are
    inverse charts over the original base. -/
def compare (side : Bool) : EndpointIso (whole A ends fill).family (fun sign => (ends sign).family) side where
  iso := ⟨readEnd A ends fill side, nameEnd A ends fill side, named_read A ends fill side, read_named A ends fill side⟩
  over := Map.equal_of_apply_eq (readEnd_base A ends fill side)

variable {B : Context.{u}} {old : Prefix B} {S : Shape old.paths} {selected : Bool → Endpoint S}
  (X : old.models.Obj)
  (fills : ∀ side, UniformFillers (over := ((selected side).family X).family.projection) Cofibrations.original)

/-- The canonical whole line uses the original two signed families and
    their exact chosen Kan operations. -/
def model : Model selected where
  native := ⟨X, fibrant (whole (S.space X) (fun side => (selected side).family X) fills)
    (fun side => (selected side).family X) (compare (S.space X) (fun side => (selected side).family X) fills)⟩
  atEnd := atEnd (whole (S.space X) (fun side => (selected side).family X) fills)
    (fun side => (selected side).family X) (compare (S.space X) (fun side => (selected side).family X) fills)

def chart : Iso (whole (S.space X) (fun side => (selected side).family X) fills).family.total (model X fills).native.total :=
  wholeIso _ _ (compare (S.space X) (fun side => (selected side).family X) fills)

theorem chart_base_forward {d : Nat} (point : (whole (S.space X) (fun side => (selected side).family X) fills).family.total.At d) :
    ((chart X fills).forward.apply point).1 = point.1 := rfl

theorem chart_base_backward {d : Nat} (point : (model X fills).native.total.At d) :
    ((chart X fills).backward.apply point).1 = point.1 := rfl

private theorem cast_family {A D : Context.{u}} {native : Fibrant.{u+1,u} D} {endFamily : Fibrant.{u+1,u} A}
    (over : Map A D) (same : native.reindex over = endFamily) :
    cast (congrArg (fun face : Fibrant.{u+1,u} A => FamilyMap face.family.projection native.family.projection over) same)
      (native.family.reindexFamilyMap over) =
    cast (congrArg (fun face : Displayed.{u+1,u} A => FamilyMap face.projection native.family.projection over)
      (congrArg Fibrant.family same)) (native.family.reindexFamilyMap over) := by
  cases same
  rfl

theorem include_exact (side : Bool) :
    (model X fills).includeEnd side = prescribedInclude (whole (S.space X) (fun side => (selected side).family X) fills).family
      (fun side => ((selected side).family X).family) (compare (S.space X) (fun side => (selected side).family X) fills) side :=
  (cast_family (endpointMap (S.space X) side) ((model X fills).atEnd side)).trans
    (prescribedInclude_exact _ _ _ side).symm

/-- Reading a named signed endpoint through the realignment chart gives
    the exact original table name. -/
theorem include_reads (side : Bool) {d : Nat} (point : ((selected side).family X).family.total.At d) :
    (chart X fills).backward.apply (((model X fills).includeEnd side).value.apply point) =
      (atSigned (S.space X) (fun side => (selected side).family X) fills side).apply point := by
  rw [include_exact]
  let A := S.space X
  let E := fun side => (selected side).family X
  change (chart X fills).backward.apply ((chart X fills).forward.apply
    ((wholeChart A E fills side).value.apply ((nameEnd A E fills side).apply point))) = _
  exact ((chart X fills).backward_forward _).trans (nameEnd_reads A E fills side point)

private theorem table_ext_from_signed {A : Context.{u}} {side : Bool} {F : Fibrant.{u+1,u} A} {d : Nat}
    {left right : (table A side F).total.At d} (same : left.1 = right.1)
    (agree : ∀ {e} (sub : CubeSub d e), ((Cylinder A).restrict left.1 sub).2 = endPosition side →
      (table A side F).total.restrict left sub = (table A side F).total.restrict right sub) : left = right := by
  let E := value A side F
  let D := domain A side
  let encode := SmallDisplayedProducts.encodeMap D E.family
  let decode := SmallDisplayedProducts.decodeMap D E.family
  have tables : encode.apply left = encode.apply right := by
    refine Sigma.ext same (DependentProduct.Section.dependent_ext same ?_)
    intro e sub slot one two
    have active : ((Cylinder A).restrict left.1 sub).2 = endPosition side :=
      (congrArg Prod.snd one).symm.trans slot.2.down
    have equal := ((encode.natural left sub).trans (congrArg encode.apply (agree sub active))).trans
      (encode.natural right sub).symm
    have atLeft : slot.1 = ((DependentProduct.displayed D.projection E.family.projection).total.restrict (encode.apply left) sub).1 := one
    have atRight : slot.1 = ((DependentProduct.displayed D.projection E.family.projection).total.restrict (encode.apply right) sub).1 := two
    have evaluated := DependentProduct.evaluate_eq equal rfl atLeft atRight
    have subId : CubeEquivalent (sub.thenDo CubeSub.identity) sub := fun axis valuation =>
      congrArg (fun (move : CubeSub d e) => (move axis).erase.eval valuation) (cube_right_identity sub)
    have preLeft : slot.1 = (Cylinder A).restrict left.1 (sub.thenDo CubeSub.identity) :=
      one.trans ((Cylinder A).congruent left.1 subId).symm
    have preRight : slot.1 = (Cylinder A).restrict right.1 (sub.thenDo CubeSub.identity) :=
      two.trans ((Cylinder A).congruent right.1 subId).symm
    exact (((encode.apply left).2.congruent subId slot preLeft one).symm.trans evaluated).trans
      ((encode.apply right).2.congruent subId slot preRight two)
  exact (SmallDisplayedProducts.decodeMap_encodeMap D E.family left).symm.trans
    ((congrArg decode.apply tables).trans (SmallDisplayedProducts.decodeMap_encodeMap D E.family right))

/-- The canonical line is detected by its actual signed restrictions.
    Both sides use the full incoming cube substitutions of the tables. -/
theorem signed_ext {d : Nat} {left right : (model X fills).native.total.At d} (same : left.1 = right.1)
    (agree : ∀ side {e} (sub : CubeSub d e), ((Cylinder (S.space X)).restrict left.1 sub).2 = endPosition side →
      (model X fills).native.total.restrict left sub = (model X fills).native.total.restrict right sub) : left = right := by
  let A := S.space X
  let E := fun side => (selected side).family X
  let realigned := chart X fills
  let original := realigned.backward
  have bases : (original.apply left).1 = (original.apply right).1 := same
  have tables {e} (side : Bool) (sub : CubeSub d e) (active : ((Cylinder A).restrict left.1 sub).2 = endPosition side) :
      (whole A E fills).family.total.restrict (original.apply left) sub =
        (whole A E fills).family.total.restrict (original.apply right) sub :=
    ((original.natural left sub).trans (congrArg original.apply (agree side sub active))).trans
      (original.natural right sub).symm
  have precise : original.apply left = original.apply right := by
    apply whole_ext A E fills
    · let project := (low A E fills).value
      apply table_ext_from_signed (F := E false) bases
      intro e sub active
      exact ((project.natural (original.apply left) sub).trans (congrArg project.apply (tables false sub active))).trans
        (project.natural (original.apply right) sub).symm
    · let project := (high A E fills).value
      apply table_ext_from_signed (F := E true) bases
      intro e sub active
      exact ((project.natural (original.apply left) sub).trans (congrArg project.apply (tables true sub active))).trans
        (project.natural (original.apply right) sub).symm
  exact (realigned.forward_backward left).symm.trans ((congrArg realigned.forward.apply precise).trans (realigned.forward_backward right))

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineCanonicalTables
