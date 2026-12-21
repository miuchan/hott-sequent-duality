import CubicalSignatureNativeVaryingMarkedLineSpans
import CubicalSignatureNativeFixedCodeLineHypercovers
import CubicalSignatureNativeReedySpanLineLocalization

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineFixedFibre

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeCodeLinePullbacks (endpointMap)
open SignatureNativeCodeLineTransportSpans (clock)
open SignatureNativePrefixUniverseVerticalMaps (write read write_marked)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureNativeFixedCodeLineTransport (Line Move transportSpan transportMove)
open SignatureNativeVaryingCodeLineSpans (endpointArrow endpointArrow_trajectory totalMap totalMap_trajectory)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (ends : Bool → Endpoint S) (old : P.models.Obj)

abbrev fixedEnds (side : Bool) := (ends side).family old

/-- Keep the original whole family and both literal endpoint equations
    when placing a fixed line in the varying-prefix category. -/
def install (line : Line (fixedEnds ends old)) : Model ends :=
  ⟨⟨old, line.whole⟩, line.atEnd⟩

def read (line : Model ends) : Line (fixedEnds ends line.old) :=
  ⟨line.native.family, line.atEnd⟩

theorem install_read (line : Model ends) : install ends line.old (read ends line) = line := by
  cases line
  rfl

theorem read_install (line : Line (fixedEnds ends old)) : read ends (install ends old line) = line := by
  cases line
  rfl

private theorem include_eq {A K : Context.{u}} (family : Fibrant.{u+1,u} K) (clock : Map A K)
    {actual : Fibrant.{u+1,u} A} (same : family.reindex clock = actual) :
    (cast (congrArg (fun chosen : Fibrant.{u+1,u} A =>
      FamilyMap chosen.family.projection family.family.projection clock) same)
      (family.family.reindexFamilyMap clock)).value =
    (family.family.realizedMap clock (congrArg Fibrant.family same)).value := by
  cases same
  rfl

/-- The signed legs used by the two presentations are literally the same maps. -/
theorem installedInclude (line : Line (fixedEnds ends old)) (side : Bool) :
    ((install ends old line).includeEnd side).value = (line.include side).value :=
  include_eq line.whole (endpointMap (S.space old) side) (line.atEnd side)

variable {ends old} {first next last : Line (fixedEnds ends old)}

/-- The actual subcategory of varying-prefix maps over the identity of
    the fixed earlier model. Objects use the strict endpoint data. -/
abbrev FibreArrow (first next : Line (fixedEnds ends old)) :=
  {f : Arrow (install ends old first) (install ends old next) // f.native.old = P.models.id old}

def fibreCategory (ends : Bool → Endpoint S) (old : P.models.Obj) : SortCategory.{u+1,u+1} where
  Obj := Line (fixedEnds ends old)
  Hom := FibreArrow
  id X := ⟨Arrow.id (install ends old X), rfl⟩
  thenDo f g := ⟨f.val.thenMap g.val,
    (congrArg (fun a => P.models.thenDo a g.val.native.old) f.property).trans
      ((congrArg (P.models.thenDo (P.models.id old)) g.property).trans (P.models.id_then _))⟩
  id_then f := Subtype.ext ((SignatureNativePrefixCodeLineModels.category ends).id_then f.val)
  then_id f := Subtype.ext ((SignatureNativePrefixCodeLineModels.category ends).then_id f.val)
  assoc f g h := Subtype.ext ((SignatureNativePrefixCodeLineModels.category ends).assoc f.val g.val h.val)

def installMove (f : Move (fixedEnds ends old) first next) : FibreArrow first next :=
  ⟨⟨write old f.whole, fun side => by
    rw [installedInclude, installedInclude]
    exact (f.signed side).trans
      (congrArg (fun map => map.thenMap (next.include side).value) ((ends side).map_id old).symm)⟩, rfl⟩

def readMove (f : FibreArrow first next) : Move (fixedEnds ends old) first next where
  whole := SignatureNativePrefixUniverseVerticalMaps.read old f.val.native f.property
  signed side := by
    have reads := f.val.atEnd side
    rw [installedInclude, installedInclude] at reads
    exact reads.trans (congrArg (fun arrow => ((ends side).change arrow).value.thenMap (next.include side).value) f.property |>.trans
      (congrArg (fun map => map.thenMap (next.include side).value) ((ends side).map_id old)))

def intoFibre (ends : Bool → Endpoint S) (old : P.models.Obj) :
    Functor (SignatureNativeFixedCodeLineTransport.category (fixedEnds ends old)) (fibreCategory ends old) where
  obj := id
  map := installMove
  map_id _ := Subtype.ext (Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext rfl rfl))
  map_comp _ _ := Subtype.ext (Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext (P.models.id_then _).symm rfl))

def fromFibre (ends : Bool → Endpoint S) (old : P.models.Obj) :
    Functor (fibreCategory ends old) (SignatureNativeFixedCodeLineTransport.category (fixedEnds ends old)) where
  obj := id
  map := readMove
  map_id _ := Move.ext _ (FamilyMap.equal_of_value_eq fun _ => rfl)
  map_comp _ _ := Move.ext _ (FamilyMap.equal_of_value_eq fun _ => rfl)

theorem into_from (ends : Bool → Endpoint S) (old : P.models.Obj) :
    (intoFibre ends old).comp (fromFibre ends old) = Nerve.identity _ :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => heq_of_eq (Move.ext _ (FamilyMap.equal_of_value_eq fun _ => rfl)))

theorem from_into (ends : Bool → Endpoint S) (old : P.models.Obj) :
    (fromFibre ends old).comp (intoFibre ends old) = Nerve.identity _ :=
  Functor.ext_pointwise (fun _ => rfl) (fun f =>
    heq_of_eq (Subtype.ext (Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext f.property.symm rfl))))

/-- The varying-prefix trajectory span specializes to the very same
    fixed signed span, with equality on both original legs. -/
theorem fixedLeg (line : Line (fixedEnds ends old)) (side : Bool) :
    (endpointArrow (install ends old line) side).value.value =
      ((transportSpan (fixedEnds ends old) line).leg side).value := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Line.include_injective line side
  have reads := endpointArrow_trajectory (install ends old line) side point
  rw [installedInclude ends old] at reads
  exact reads.trans
    (SignatureNativeFixedCodeLineTransport.include_trajectory (fixedEnds ends old) line side point).symm

/-- This specialization is exact on refinements as well as on objects. -/
theorem fixedSpanMove (f : Move (fixedEnds ends old) first next) :
    (totalMap (installMove f).val).value.value =
      (transportMove (fixedEnds ends old) f).value.value := by
  apply Map.equal_of_apply_eq
  intro d point
  apply SignatureNativeLinePathSpans.ext (clock (S.space old)) next.whole
  · exact congrArg (fun map => map.apply point.1) (S.change_id old)
  · exact (totalMap_trajectory (installMove f).val point).trans
      (SignatureNativeLinePathSpans.map_trajectory (clock (S.space old)) f.whole point).symm

/-- Over the identity of the earlier model, the original relative
    matching test is exactly the original whole-family mark. -/
theorem installMove_marked_iff (f : Move (fixedEnds ends old) first next) :
    Marked P ends (installMove f).val ↔ SignatureNativeFixedCodeLineHypercovers.marks f :=
  write_marked (S := cylinder S) old f.whole

open GuardedCarrierReflection.Localization (descend includeMaps inverts transformation)

variable (ends old)

private abbrev fibreMarked {X Y : (fibreCategory ends old).Obj} (f : (fibreCategory ends old).Hom X Y) :=
  Marked P ends f.val

private abbrev fixedMarked {X Y : Line (fixedEnds ends old)} (f : Move (fixedEnds ends old) X Y) :=
  SignatureNativeFixedCodeLineHypercovers.marks f

abbrev LocalizedFibre := GuardedCarrierReflection.Localization.category
  (D := fibreCategory ends old) (fibreMarked ends old)

abbrev LocalizedFixed := SignatureNativeReedySpanLineLocalization.Lines (fixedEnds ends old)

private def fixedInclusion :
    Functor (SignatureNativeFixedCodeLineTransport.category (fixedEnds ends old)) (LocalizedFixed ends old) :=
  includeMaps (D := SignatureNativeFixedCodeLineTransport.category (fixedEnds ends old)) (fixedMarked ends old)

private def fibreInclusion : Functor (fibreCategory ends old) (LocalizedFibre ends old) :=
  includeMaps (fibreMarked ends old)

private theorem install_readMove {X Y : (fibreCategory ends old).Obj} (f : (fibreCategory ends old).Hom X Y) :
    installMove (readMove f) = f :=
  Subtype.ext (Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext f.property.symm rfl))

private theorem read_installMove {X Y : Line (fixedEnds ends old)} (f : Move (fixedEnds ends old) X Y) :
    readMove (installMove f) = f :=
  Move.ext _ (FamilyMap.equal_of_value_eq fun _ => rfl)

def localizedRead : Functor (LocalizedFibre ends old) (LocalizedFixed ends old) :=
  descend (fibreMarked ends old) ((fromFibre ends old).comp (fixedInclusion ends old))
    (fun f mark => inverts (D := SignatureNativeFixedCodeLineTransport.category (fixedEnds ends old))
      (fixedMarked ends old) (readMove f) ((installMove_marked_iff (readMove f)).mp
        ((install_readMove ends old f).symm ▸ mark)))

def localizedInstall : Functor (LocalizedFixed ends old) (LocalizedFibre ends old) :=
  descend (fixedMarked ends old) ((intoFibre ends old).comp (fibreInclusion ends old))
    (fun f mark => inverts (D := fibreCategory ends old)
      (fibreMarked ends old) (installMove f) ((installMove_marked_iff f).mpr mark))

/-- The localized original fibre is equivalent to the actual fixed
    signed code lines, with no weakening of either marked class. -/
def localizedComparison :
    GuardedCarrierReflection.LocalizedEquivalence.Data (LocalizedFibre ends old) (LocalizedFixed ends old) where
  forward := localizedRead ends old
  backward := localizedInstall ends old
  unit := transformation (C := fibreCategory ends old) (E := LocalizedFibre ends old)
    (fibreMarked ends old) (F := Nerve.identity _) (G := (localizedRead ends old).comp (localizedInstall ends old))
    (fun X => (LocalizedFibre ends old).id X) (fun f => ((LocalizedFibre ends old).then_id _).trans
      ((congrArg (fibreInclusion ends old).map (install_readMove ends old f).symm).trans
        ((LocalizedFibre ends old).id_then _).symm))
  counit := transformation (C := SignatureNativeFixedCodeLineTransport.category (fixedEnds ends old))
    (E := LocalizedFixed ends old) (fixedMarked ends old)
    (F := (localizedInstall ends old).comp (localizedRead ends old)) (G := Nerve.identity _)
    (fun X => (LocalizedFixed ends old).id X) (fun f => ((LocalizedFixed ends old).then_id _).trans
      ((congrArg (fixedInclusion ends old).map (read_installMove ends old f)).trans
        ((LocalizedFixed ends old).id_then _).symm))
  unitInverse X := ⟨(LocalizedFibre ends old).id X, (LocalizedFibre ends old).id_then _, (LocalizedFibre ends old).id_then _⟩
  counitInverse X := ⟨(LocalizedFixed ends old).id X, (LocalizedFixed ends old).id_then _, (LocalizedFixed ends old).id_then _⟩

/-- At each old model, the actual fixed fibre of varying code lines is
    modeled by the fixed signed spans through marked localization. This
    comparison keeps both specified endpoint displays. -/
def spanComparison :
    GuardedCarrierReflection.LocalizedEquivalence.Data (LocalizedFibre ends old)
      (SignatureNativeReedySpanLocalization.allLocalized (fixedEnds ends old)) :=
  let fixed := SignatureNativeReedySpanLineLocalization.equivalenceWithAllSpans (fixedEnds ends old)
  (localizedComparison ends old).through {
    forward := fixed.backward
    backward := fixed.forward
    unit := GuardedCarrierReflection.LocalizedEquivalence.reverse fixed.counit fixed.counitInverse
    counit := GuardedCarrierReflection.LocalizedEquivalence.reverse fixed.unit fixed.unitInverse
    unitInverse X := ⟨fixed.counit.component X, (fixed.counitInverse X).inv_forward,
      (fixed.counitInverse X).forward_inv⟩
    counitInverse X := ⟨fixed.unit.component X, (fixed.unitInverse X).inv_forward,
      (fixed.unitInverse X).forward_inv⟩ }

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineFixedFibre
