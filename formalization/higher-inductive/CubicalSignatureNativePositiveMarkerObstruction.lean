import CubicalSignatureNativeCheckedPositiveTransport
import CubicalSignatureNativeLoggedKanCover
import CubicalSignatureNativeSmallKanDisplay
import CubicalSignatureNativeGuardedTerminal

namespace NatCubical.Glue.Sections.SignatureNativePositiveMarkerObstruction

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow Marked matchingMap matchingTarget)
open SignatureNativeGuardedTerminal (terminalSort)
open SignatureNativeDependentSortDisplays (ofDisplay sigmaIso)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeLoggedKanCover (cover cover_small project uniform chosen)
open SignatureNativeSmallKanDisplay (decode encode iso namedUniform)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeCheckedOpeningCartesian (Cartesian)
open SignatureNativePrefixExpressions (Morphism external indices totals projection)
open SignatureNativePrefixLexicalSites (Site)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeMixedRecipeCompiler (Positive)
open SignatureNativeCheckedPositiveTransport (fibre_collision)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

noncomputable section

abbrev base := onePoint.{1}
abbrev target := terminalSort base
private abbrev index := target.index
private abbrev object : Object index.family.total :=
  ⟨target.total.family.total, target.projection.value⟩

private abbrev Labels (_ : Nat) := ULift.{1,0} Bool

private theorem smallIndex : Small.{0} base :=
  fun _ => ⟨⟨Unit, fun _ => PUnit.unit, fun point => ⟨(), by cases point; rfl⟩⟩⟩

private theorem smallLabels : ∀ n, SmallAt.{0,1} (Labels n) :=
  fun _ => ⟨⟨Bool, ULift.up, fun point => ⟨point.down, rfl⟩⟩⟩

private abbrev carrierSmall := cover_small Labels object (displayedSmall target.total.family smallIndex) smallLabels
private abbrev tagged := SignatureNativeLoggedKanCover.over Labels object
private abbrev family := SignatureNativeSmallKanDisplay.model tagged carrierSmall (chosen Labels object target.kan (fun _ _ => ⟨false⟩))

def source : Model base := ofDisplay index family

private abbrev decodeTotal :=
  (sigmaIso index family).backward.thenMap (decode tagged carrierSmall).value

private abbrev encodeTotal :=
  (encode tagged carrierSmall).value.thenMap (sigmaIso index family).forward

private theorem encode_decode_total {d : Nat} (point : (cover Labels object).At d) :
    decodeTotal.apply (encodeTotal.apply point) = point :=
  (congrArg (decode tagged carrierSmall).value.apply ((sigmaIso index family).backward_forward _)).trans
    ((iso tagged carrierSmall).forward_backward point)

private theorem decode_encode_total {d : Nat} (point : source.total.family.total.At d) :
    encodeTotal.apply (decodeTotal.apply point) = point :=
  (congrArg (sigmaIso index family).forward.apply ((iso tagged carrierSmall).backward_forward _)).trans
    ((sigmaIso index family).forward_backward point)

private theorem decode_base {d : Nat} (point : source.total.family.total.At d) :
    tagged.apply (decodeTotal.apply point) = source.projection.value.apply point :=
  (decode tagged carrierSmall).over ((sigmaIso index family).backward.apply point)

/-- Two different observed copies of the same old member have the
    same strict image. Their projection nevertheless has uniform lifts. -/
def collapse : Arrow source target where
  index := FamilyMap.identityFamily _
  total := ⟨decodeTotal.thenMap (project Labels object), fun point => by
    cases target.total.family.projection.apply _
    cases source.total.family.projection.apply point
    rfl⟩
  commutes := FamilyMap.equal_of_value_eq fun point => (decode_base point).symm

private def matchingRequest : Map target.total.family.total (matchingTarget collapse) where
  apply point := ⟨(point, target.projection.value.apply point), rfl⟩
  natural point sub := Subtype.ext (Prod.ext rfl (target.projection.value.natural point sub))

private def matchingUniform : UniformFillers (over := matchingMap collapse) Cofibrations.original :=
  UniformFillers.retract (larger := project Labels object) {
    intoDomain := decodeTotal
    backDomain := encodeTotal
    intoBase := (Map.identityMap index.family.total).pullbackProjection target.projection.value
    backBase := matchingRequest
    intoSquare _ := rfl
    backSquare point := Subtype.ext (Prod.ext
      (congrArg (project Labels object).apply (encode_decode_total point))
      ((decode_base (encodeTotal.apply point)).symm.trans (congrArg tagged.apply (encode_decode_total point))))
    domainCancel := decode_encode_total
    baseCancel point := Subtype.ext (Prod.ext rfl point.property.symm) }
    (uniform Labels object (fun _ => ⟨false⟩))

theorem collapse_marked : Marked collapse :=
  ⟨SignatureNativeUniverseRoofs.Marked.ofInverse
    ⟨FamilyMap.identityFamily _, rfl, rfl⟩, ⟨matchingUniform⟩⟩

private abbrev native := SignatureNativeMixedPrefixes.Prefix.native base
private abbrev member : target.total.family.total.At 0 := ⟨PUnit.unit, PUnit.unit⟩
private def exampleMember (bit : Bool) : source.total.family.total.At 0 :=
  encodeTotal.apply (member, fun _ _ => ⟨bit⟩)

private theorem over (bit : Bool) : source.projection.value.apply (exampleMember bit) = target.projection.value.apply member :=
  (decode_base (exampleMember bit)).symm.trans (congrArg tagged.apply (encode_decode_total _))

private theorem image (bit : Bool) : collapse.total.value.apply (exampleMember bit) = member :=
  congrArg (project Labels object).apply (encode_decode_total _)

private theorem twoMembers : exampleMember false ≠ exampleMember true := by
  intro same
  have labelled := (encode_decode_total (member, fun _ _ => ⟨false⟩)).symm.trans
    ((congrArg decodeTotal.apply same).trans (encode_decode_total (member, fun _ _ => ⟨true⟩)))
  exact Bool.noConfusion (congrArg (fun point : (cover Labels object).At 0 => (point.2 0 (genericCube 0)).down) labelled)

theorem collapse_not_cartesian :
    ¬ Nonempty (Cartesian (P := native.paths) collapse (projection native.paths)) := by
  rintro ⟨cart⟩
  exact twoMembers (cart.ext_at (x := exampleMember false) (y := exampleMember true)
    ((over false).trans (over true).symm) ((image false).trans (image true).symm))

section Checked

private def terminal {S : Context.{0}} : Map S base := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

private def localScope : Scope.{0} :=
  ⟨base, russellUniverse.{0}, terminal, [.core (.code (SignatureSurface.Term.named (Map.identityMap _))) ]⟩

/-- The actual index classifier evaluates a one-variable universe code
    at every native model, so the checker opens its full member fibre. -/
def site : Site native.paths localScope where
  input := indices native.paths
  generated := .index
  parameter := {
    map _ := terminal
    natural _ := rfl
    preserves _ := rfl }
  chart X := SignatureNativeDependentSortDisplays.classify X
  over _ := rfl

def codeRead (host : Host.{0}) : CodeRead host site (.variable 0) where
  code := SignatureSurface.Term.named (Map.identityMap _)
  checked := rfl
  index := Morphism.id _
  agrees _ := rfl

/-- A genuinely marked earlier arrow fails Cartesian transport even
    at the ordinary positive binder of an accepted literal variable. -/
theorem checked_positive_not_cartesian (host : Host.{0}) :
    ¬ Nonempty (Cartesian (P := native.paths) collapse (Positive.prior (.fibre (codeRead host)))) :=
  fibre_collision (P := native) (X := source) (Y := target) collapse (codeRead host) (target.projection.value.apply member)
    (exampleMember false) (exampleMember true) (over false) (over true) ((image false).trans (image true).symm) twoMembers

end Checked
end
end NatCubical.Glue.Sections.SignatureNativePositiveMarkerObstruction
