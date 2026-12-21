import CubicalSignatureNativeSmallAttachmentRoofConnector
import CubicalSignatureNativeFullGuardedJSmallness

namespace NatCubical.Glue.Sections.SignatureNativeRoofExteriorProfiles

open PrincipalMatching (Diagram DiagramMap)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Roof Marks pairChange pairChange_preserves)
open SignatureNativeJointMappingPathFactorization (Pair LeftMatch RightMatch pairIndex pairLeft pairRight pairKan originalJoint matchLeft)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open BrownMappingPathFibration (pullbackKan)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  (X Y : Model (attachment arity cell))

abbrev category := Cocycle.category (@Marks K P arity cell) X Y

variable {X Y}

abbrev Profile (roof : (category arity cell X Y).Obj) :=
  Pair (leftBase := arity.change roof.left.old) (leftOver := X.project)
    (rightBase := arity.change roof.right.old) (rightOver := Y.project)

abbrev index (roof : (category arity cell X Y).Obj) : Map (Profile arity cell roof) (arity.space roof.apex.old) :=
  pairIndex (leftBase := arity.change roof.left.old) (leftOver := X.project)
    (rightBase := arity.change roof.right.old) (rightOver := Y.project)

abbrev left (roof : (category arity cell X Y).Obj) :
    FamilyMap (index arity cell roof) X.project (arity.change roof.left.old) :=
  pairLeft

abbrev right (roof : (category arity cell X Y).Obj) :
    FamilyMap (index arity cell roof) Y.project (arity.change roof.right.old) :=
  pairRight

theorem profile_ext {roof : (category arity cell X Y).Obj} {d : Nat} {p q : (Profile arity cell roof).At d}
    (base : (index arity cell roof).apply p = (index arity cell roof).apply q)
    (l : (left arity cell roof).value.apply p = (left arity cell roof).value.apply q)
    (r : (right arity cell roof).value.apply p = (right arity cell roof).value.apply q) : p = q :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext r (p.property.symm.trans (base.trans q.property))))
    (Subtype.ext (Prod.ext l base)))

abbrev kan (roof : (category arity cell X Y).Obj) : Kan Cofibrations.original (index arity cell roof) :=
  pairKan X.family.kan Y.family.kan

theorem left_preserves (roof : (category arity cell X Y).Obj) :
    (left arity cell roof).Preserves (kan arity cell roof) X.family.kan := fun _ _ => rfl

theorem right_preserves (roof : (category arity cell X Y).Obj) :
    (right arity cell roof).Preserves (kan arity cell roof) Y.family.kan := fun _ _ => rfl

abbrev request (roof : (category arity cell X Y).Obj) : Map roof.apex.total (Profile arity cell roof) :=
  originalJoint roof.left.display.value roof.right.display.value

abbrev move {R T : (category arity cell X Y).Obj} (edge : (category arity cell X Y).Hom R T) :
    Map (Profile arity cell R) (Profile arity cell T) :=
  (pairChange arity cell R T edge).value

theorem move_preserves {R T : (category arity cell X Y).Obj} (edge : (category arity cell X Y).Hom R T) :
    (pairChange arity cell R T edge).Preserves (kan arity cell R) (kan arity cell T) :=
  pairChange_preserves arity cell R T edge

theorem move_left {R T : (category arity cell X Y).Obj} (edge : (category arity cell X Y).Hom R T) :
    (move arity cell edge).thenMap (left arity cell T).value = (left arity cell R).value := rfl

theorem move_right {R T : (category arity cell X Y).Obj} (edge : (category arity cell X Y).Hom R T) :
    (move arity cell edge).thenMap (right arity cell T).value = (right arity cell R).value := rfl

variable (X Y)

/-- The exterior profiles form a strict diagram on the actual roof
    category. A refinement changes the apex arity and preserves both
    literal target values. -/
def profiles : Diagram.{u+1,u+1,u+1} (category arity cell X Y) where
  carrier := Profile arity cell
  arrow := move arity cell
  identity {roof _} point := profile_ext arity cell
    (congrArg (fun map => map.apply ((index arity cell roof).apply point)) (arity.change_id roof.apex.old)) rfl rfl
  compose first next point := profile_ext arity cell
    (congrArg (fun map => map.apply ((index arity cell _).apply point)) (arity.change_comp first.value.old next.value.old).symm)
    rfl rfl

/-- The original apex carriers and their actual strict refinements. -/
def carriers : Diagram.{u+1,u+1,u+1} (category arity cell X Y) where
  carrier roof := roof.apex.total
  arrow edge := edge.value.value
  identity _ := rfl
  compose _ _ _ := rfl

/-- Both exterior legs together are a strict diagram map before
    any localization. -/
def requests : DiagramMap (carriers arity cell X Y) (profiles arity cell X Y) where
  component := request arity cell
  commutes {R T _} edge point := profile_ext arity cell (roof := T)
    (p := (move arity cell edge).apply ((request arity cell R).apply point))
    (q := (request arity cell T).apply (edge.value.value.apply point)) (edge.value.display.value.over point).symm
    (congrArg (fun (arrow : Arrow _ _) => arrow.value.apply point) edge.left).symm
    (congrArg (fun (arrow : Arrow _ _) => arrow.value.apply point) edge.right).symm

section KanAndSize

variable {Q T : Context.{u}} {A : Context.{u}} (base : Map Q A) (projection : Map T A)

private def pullSwap : Iso (base.pullback projection) (projection.pullback base) where
  forward := ⟨fun pair => ⟨(pair.val.2, pair.val.1), pair.property.symm⟩, fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun pair => ⟨(pair.val.2, pair.val.1), pair.property.symm⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

private def forgetKan (chosen : Kan Cofibrations.original projection) :
    Kan Cofibrations.original (base.pullbackForget projection) :=
  (pullSwap base projection).readKan _ (pullbackKan projection base chosen)

variable {X Y} (roof : (category arity cell X Y).Obj)

abbrev leftRequest : Map (Profile arity cell roof) (LeftMatch
    (leftBase := arity.change roof.left.old) (leftOver := X.project)) :=
  (arity.change roof.left.old).pullbackForget X.project |>.pullbackForget ((arity.change roof.right.old).pullbackForget Y.project)

abbrev rightRequest : Map (Profile arity cell roof) (RightMatch
    (rightBase := arity.change roof.right.old) (rightOver := Y.project)) :=
  (arity.change roof.left.old).pullbackForget X.project |>.pullbackProjection ((arity.change roof.right.old).pullbackForget Y.project)

def leftRequestKan : Kan Cofibrations.original (leftRequest arity cell roof) :=
  forgetKan _ _ (forgetKan (arity.change roof.right.old) Y.project Y.family.kan)

def rightRequestKan : Kan Cofibrations.original (rightRequest arity cell roof) :=
  pullbackKan _ _ (forgetKan (arity.change roof.left.old) X.project X.family.kan)

theorem leftRequest_reads :
    (request arity cell roof).thenMap (leftRequest arity cell roof) = matchLeft roof.left.display.value := rfl

theorem rightRequest_reads :
    (request arity cell roof).thenMap (rightRequest arity cell roof) = matchLeft roof.right.display.value := rfl

theorem small (aritySmall : ∀ old : P.models.Obj, Small.{u} (arity.space old)) :
    Small.{u} (Profile arity cell roof) := by
  intro d
  have leftSmall := displayedSmall X.family.family (aritySmall X.old) d
  have rightSmall := displayedSmall Y.family.family (aritySmall Y.old) d
  have oldSmall := aritySmall roof.apex.old d
  have l : SmallAt.{u} ((LeftMatch (leftBase := arity.change roof.left.old) (leftOver := X.project)).At d) :=
    SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same) (SmallAt.product leftSmall oldSmall)
  have r : SmallAt.{u} ((RightMatch (rightBase := arity.change roof.right.old) (rightOver := Y.project)).At d) :=
    SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same) (SmallAt.product rightSmall oldSmall)
  exact SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same) (SmallAt.product r l)

end KanAndSize
end
end NatCubical.Glue.Sections.SignatureNativeRoofExteriorProfiles
