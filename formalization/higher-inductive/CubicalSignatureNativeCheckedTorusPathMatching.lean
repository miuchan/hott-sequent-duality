import CubicalSignatureNativeCheckedTorusPathReification
import CubicalSignatureNativeJointMatchingRelabel
import CubicalSignatureNativeCheckedTorusJointReplacement

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPathMatching

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusWedgeEquivalences (globularWedge)
open SignatureNativeCheckedTorusShapeModels (forgetPrefix)
open SignatureNativeCheckedTorusShapeKanBridge (checkedArrow)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusFifthStrict.Native (checked diagram)
open PrincipalMatching (SortCategory)
open SignatureNativeJointMappingPathFactorization (originalJoint)
open SignatureNativeCheckedTorusFifthCoherentTransport (nativeBoundary family_exact)
open SignatureNativeCheckedTorusFifthModels (checkedReader actualChart chosen_family)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeCheckedLoopArrows (read_projects)
open SignatureNativeCheckedTorusPathReification
  (apex leftLeg rightLeg nativeApex nativeLeft nativeRight rawApex rawProjection smallApex rawLeft rawRight rawJointKan)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusJointReplacement (jointMap)
open SignatureNativeJointMatchingRelabel (transferJointKan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)

universe u x y
noncomputable section

private def readIso {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    Iso G.family.total F.family.total where
  forward := readSame same
  backward := readSame same.symm
  backward_forward := by intro d value; cases same; rfl
  forward_backward := by intro d value; cases same; rfl

private def compose {A B C : Context.{u}} (first : Iso A B) (next : Iso B C) : Iso A C where
  forward := first.forward.thenMap next.forward
  backward := next.backward.thenMap first.backward
  backward_forward point := (congrArg first.backward.apply (next.backward_forward (first.forward.apply point))).trans
    (first.backward_forward point)
  forward_backward point := (congrArg next.forward.apply (first.forward_backward (next.backward.apply point))).trans
    (next.forward_backward point)

private theorem read_square {A B : Context.{u}} {F F' : Fibrant.{u+1,u} A} {G G' : Fibrant.{u+1,u} B}
    (source : F = F') (target : G = G') (move : Map F'.family.total G'.family.total) :
    move.thenMap (readSame target) = (readSame source).thenMap
      (((readSame source.symm).thenMap move).thenMap (readSame target)) := by
  cases source
  rfl

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

private abbrev attached := attachment site.input Globular.{u}
private abbrev recover (Y : Model (attached site)) := (forgetPrefix site host converts globularWedge).obj Y
private abbrev localAt (Y : Model (attached site)) := checked site host converts (recover site host converts Y)

private theorem aligns (Y : Model (attached site)) :
    Russell.decodeFibrant (localAt site host converts Y).reader.domain.name = Y.family :=
  let X := recover site host converts Y
  family_exact (nativeBoundary site host converts X) (checkedReader site host converts)
    (actualChart site host converts X) (chosen_family site host converts X)

/-- The physical display and its actual checked local family retain the same cubes. -/
abbrev displayIso (Y : Model (attached site)) : Iso Y.total (localAt site host converts Y).E :=
  readIso (aligns site host converts Y)

theorem display_projects (Y : Model (attached site)) :
    (displayIso site host converts Y).forward.thenMap (localAt site host converts Y).projection = Y.project :=
  read_projects (aligns site host converts Y)

private def reindexChosen {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    FamilyMap F.family.projection G.family.projection (Map.identityMap A) where
  value := readSame same.symm
  over point := congrArg (fun map => map.apply point) (read_projects same.symm)

private theorem reindexChosen_preserves {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (reindexChosen same).Preserves F.kan G.kan := by
  cases same
  intro d box allowed
  exact F.kan.compose_equal (Box.ext_components rfl rfl rfl (fun _ _ _ => rfl)) allowed allowed

/-- Read the actual decoded checker family back into the geometric
    display, retaining its specified chosen Kan operation. -/
def displayFromLocal (Y : Model (attached site)) :
    FamilyMap (localAt site host converts Y).projection Y.project (Map.identityMap _) :=
  reindexChosen (aligns site host converts Y)

theorem displayFromLocal_preserves (Y : Model (attached site)) :
    (displayFromLocal site host converts Y).Preserves
      (SignatureNativeTorusCheckedFillers.ambient (localAt site host converts Y).reader) Y.family.kan :=
  reindexChosen_preserves (aligns site host converts Y)

theorem display_square {Y Z : Model (attached site)} (f : Arrow Y Z) :
    f.value.thenMap (displayIso site host converts Z).forward =
      (displayIso site host converts Y).forward.thenMap
        ((diagram site host converts).family (checkedArrow site host converts f)).value :=
  read_square (aligns site host converts Y) (aligns site host converts Z) f.value

variable {old left right : Model (attached site)} (f : Arrow old left) (g : Arrow old right)
  (marked : Marked (attached site) f) (smallOld : Small.{u} old.total) (smallRight : Small.{u} right.total)

private abbrev named := apex site f g marked smallOld smallRight
private abbrev egress := SignatureNativeSmallKanDisplay.iso (rawProjection site g) (smallApex site g smallOld smallRight)

/-- The raw mapping-path apex and the rechecked native apex have exactly
    the same whole cubes, by small realization and lexical decoding. -/
def apexIso : Iso (rawApex site g)
    (checked site host converts (nativeApex site host converts f g marked smallOld smallRight)).E :=
  compose (egress site g smallOld smallRight).symm (displayIso site host converts (named site f g marked smallOld smallRight))

theorem apex_projects :
    (apexIso site host converts f g marked smallOld smallRight).forward.thenMap
      (checked site host converts (nativeApex site host converts f g marked smallOld smallRight)).projection = rawProjection site g :=
  congrArg (egress site g smallOld smallRight).backward.thenMap
    (display_projects site host converts (named site f g marked smallOld smallRight))

private theorem before_reify {L : Context.{u}} (value : Map (rawApex site g) L) :
    value = (egress site g smallOld smallRight).backward.thenMap ((egress site g smallOld smallRight).forward.thenMap value) :=
  Map.equal_of_apply_eq fun point => (congrArg value.apply ((egress site g smallOld smallRight).forward_backward point)).symm

theorem apex_left :
    (rawLeft site f g).value.thenMap (displayIso site host converts left).forward =
      (apexIso site host converts f g marked smallOld smallRight).forward.thenMap
        ((diagram site host converts).family (nativeLeft site host converts f g marked smallOld smallRight)).value :=
  (before_reify site g smallOld smallRight ((rawLeft site f g).value.thenMap (displayIso site host converts left).forward)).trans
    (congrArg (egress site g smallOld smallRight).backward.thenMap
      (display_square site host converts (leftLeg site f g marked smallOld smallRight)))

theorem apex_right :
    (rawRight site g).value.thenMap (displayIso site host converts right).forward =
      (apexIso site host converts f g marked smallOld smallRight).forward.thenMap
        ((diagram site host converts).family (nativeRight site host converts f g marked smallOld smallRight)).value :=
  (before_reify site g smallOld smallRight ((rawRight site g).value.thenMap (displayIso site host converts right).forward)).trans
    (congrArg (egress site g smallOld smallRight).backward.thenMap
      (display_square site host converts (rightLeg site f g marked smallOld smallRight)))

/-- The simultaneous chosen lift for the physical mapping path fills
    the actual two complete lexical matching requests. -/
def lexicalMatchingKan :
    Kan Cofibrations.original (originalJoint
      ((diagram site host converts).family (nativeLeft site host converts f g marked smallOld smallRight))
      ((diagram site host converts).family (nativeRight site host converts f g marked smallOld smallRight))) :=
  transferJointKan (displayIso site host converts left) (displayIso site host converts right)
    (display_projects site host converts left) (display_projects site host converts right)
    (apexIso site host converts f g marked smallOld smallRight) (apex_projects site host converts f g marked smallOld smallRight)
    (rawLeft site f g) (rawRight site g)
    ((diagram site host converts).family (nativeLeft site host converts f g marked smallOld smallRight))
    ((diagram site host converts).family (nativeRight site host converts f g marked smallOld smallRight))
    (apex_left site host converts f g marked smallOld smallRight) (apex_right site host converts f g marked smallOld smallRight)
    (rawJointKan site f g marked)

private def atNames {C : SortCategory.{x,y}} (D : Diagram.{u,x,y} C) {X L R : C.Obj}
    (left : C.Hom X L) (right : C.Hom X R)
    (kan : Kan Cofibrations.original (originalJoint (D.family left) (D.family right)))
    {leftName rightName : RecordedModel D}
    (leftExact : L = leftName.old) (rightExact : R = rightName.old) :
    Kan Cofibrations.original (jointMap D (left := leftName) (right := rightName)
      (cast (congrArg (fun Y => C.Hom X Y) leftExact) left)
      (cast (congrArg (fun Y => C.Hom X Y) rightExact) right)) := by
  cases leftExact
  cases rightExact
  exact kan

variable {leftName rightName : RecordedModel (diagram site host converts)}
  (leftExact : recover site host converts left = leftName.old) (rightExact : recover site host converts right = rightName.old)

/-- Read the same simultaneous lift at the identified original recorded
    target names, with both earlier arrows retained. -/
def lexicalJointKan :
    Kan Cofibrations.original (jointMap (diagram site host converts) (left := leftName) (right := rightName)
      (cast (congrArg (fun Y => (SignatureNativeCheckedTorusShapeModels.prefixModels site host converts).Hom
        (nativeApex site host converts f g marked smallOld smallRight) Y) leftExact)
        (nativeLeft site host converts f g marked smallOld smallRight))
      (cast (congrArg (fun Y => (SignatureNativeCheckedTorusShapeModels.prefixModels site host converts).Hom
        (nativeApex site host converts f g marked smallOld smallRight) Y) rightExact)
        (nativeRight site host converts f g marked smallOld smallRight))) :=
  atNames (diagram site host converts)
    (nativeLeft site host converts f g marked smallOld smallRight) (nativeRight site host converts f g marked smallOld smallRight)
    (lexicalMatchingKan site host converts f g marked smallOld smallRight) leftExact rightExact

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPathMatching
