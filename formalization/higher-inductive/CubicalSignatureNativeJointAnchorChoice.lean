import CubicalSignatureNativeJointAnchorMatching

namespace NatCubical.Glue.Sections.SignatureNativeJointAnchorChoice

open SignatureIdentityCompiler (Context)
open SignatureNativeJointMappingPathFactorization
  (Apex forget refinedLeft refinedRight simultaneousKan simultaneous_left matchLeft)
open SignatureNativeJointAnchorConnector (Connector toNormalized toOriginal)
open SignatureNativeJointAnchorMatching (Boundary normalized original Target targetBoundary targetNormalized targetOriginal matching matchingKan targetBoundaryKan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E Q L R A B : Context.{u}} {over : Map E Q}
  {leftOver : Map L A} {rightOver : Map R B} {leftBase : Map Q A} {rightBase : Map Q B}
  (left : FamilyMap over leftOver leftBase) (right : FamilyMap over rightOver rightBase)

private abbrev normalOver := (forget right).thenMap over
abbrev boundaryOver := (normalized left right).thenMap (normalOver right)

def boundaryNormal : FamilyMap (boundaryOver left right) (normalOver right) (Map.identityMap Q) :=
  ⟨normalized left right, fun _ => rfl⟩

def boundaryOld : FamilyMap (boundaryOver left right) over (Map.identityMap Q) :=
  ⟨original left right, fun p => congrArg (fun q => q.val.2) p.property⟩

variable (oldKan : Kan Cofibrations.original over) (leftKan : Kan Cofibrations.original leftOver)
  (rightKan : Kan Cofibrations.original rightOver) (uniform : UniformFillers (over := matchLeft left) Cofibrations.original)
  (keepOld : left.Preserves oldKan leftKan)

private abbrev normalKan := simultaneousKan left right leftKan rightKan uniform

private theorem compatible {d : Nat} (box : Box (boundaryOver left right) d) :
    (refinedLeft left right).mapBox ((boundaryNormal left right).mapBox box) =
      left.mapBox ((boundaryOld left right).mapBox box) := by
  refine Box.ext_components (left := (refinedLeft left right).mapBox ((boundaryNormal left right).mapBox box))
    (right := left.mapBox ((boundaryOld left right).mapBox box)) rfl rfl ?_ ?_
  · exact (congrArg (fun q => q.val.1) box.cap.property).symm
  · intro e sub active next
    exact (congrArg (fun q => q.val.1) (box.side.value sub active).property).symm

include keepOld in
private def output {d : Nat} (box : Box (boundaryOver left right) d) (allowed : Cofibrations.original.allows box.extent) :
    (Boundary left right).At d := by
  let norm := (normalKan left right leftKan rightKan uniform).compose ((boundaryNormal left right).mapBox box) allowed
  let orig := oldKan.compose ((boundaryOld left right).mapBox box) allowed
  refine ⟨(norm, orig), Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact (keepOld ((boundaryOld left right).mapBox box) allowed).trans
      ((leftKan.compose_equal (compatible left right box).symm allowed allowed).trans
        ((simultaneous_left left right leftKan rightKan uniform ((boundaryNormal left right).mapBox box) allowed).symm))
  · exact (oldKan.atUpper _ _).trans ((normalKan left right leftKan rightKan uniform).atUpper ((boundaryNormal left right).mapBox box) allowed).symm

/-- Componentwise composition on the common left-matching request.
    Only the original left arrow is tested against chosen operations. -/
def boundaryKan : Kan Cofibrations.original (boundaryOver left right) where
  compose := output left right oldKan leftKan rightKan uniform keepOld
  atUpper box allowed := (normalKan left right leftKan rightKan uniform).atUpper ((boundaryNormal left right).mapBox box) allowed
  natural box allowed sub := Subtype.ext (Prod.ext
    (((normalKan left right leftKan rightKan uniform).natural ((boundaryNormal left right).mapBox box) allowed sub).trans
      ((normalKan left right leftKan rightKan uniform).compose_equal ((boundaryNormal left right).mapBox_pull box sub) _ _))
    ((oldKan.natural ((boundaryOld left right).mapBox box) allowed sub).trans
      (oldKan.compose_equal ((boundaryOld left right).mapBox_pull box sub) _ _)))
  full box allowed active := Subtype.ext (Prod.ext
    ((normalKan left right leftKan rightKan uniform).full ((boundaryNormal left right).mapBox box) allowed active)
    (oldKan.full ((boundaryOld left right).mapBox box) allowed active))

theorem boundaryNormal_preserves : (boundaryNormal left right).Preserves
    (boundaryKan left right oldKan leftKan rightKan uniform keepOld) (normalKan left right leftKan rightKan uniform) :=
  fun _ _ => rfl

theorem boundaryOld_preserves : (boundaryOld left right).Preserves
    (boundaryKan left right oldKan leftKan rightKan uniform keepOld) oldKan :=
  fun _ _ => rfl

abbrev targetOver := (targetBoundary left right).thenMap (boundaryOver left right)

abbrev anchorOver := (matching left right).thenMap (targetOver left right)

/-- Give the auxiliary anchor simultaneous chosen reads to the two
    apices. The relative path and square are filled afterwards. -/
def anchorKan : Kan Cofibrations.original (anchorOver left right) :=
  DependentSum.composedKan
    (DependentSum.composedKan (boundaryKan left right oldKan leftKan rightKan uniform keepOld)
      (targetBoundaryKan left right rightKan)) (matchingKan left right uniform.kan rightKan)

def toNew : FamilyMap (anchorOver left right) (normalOver right) (Map.identityMap Q) :=
  ⟨toNormalized left right, fun _ => rfl⟩

def toOld : FamilyMap (anchorOver left right) over (Map.identityMap Q) :=
  ⟨toOriginal left right, fun p => (boundaryOld left right).over
    ((targetBoundary left right).apply ((matching left right).apply p))⟩

private theorem tower_preserves : (DependentSum.projectsFirst (boundaryOver left right) (targetBoundary left right)).Preserves
    (DependentSum.composedKan (boundaryKan left right oldKan leftKan rightKan uniform keepOld)
      (targetBoundaryKan left right rightKan)) (boundaryKan left right oldKan leftKan rightKan uniform keepOld) :=
  DependentSum.projectsFirst_preserves (boundaryKan left right oldKan leftKan rightKan uniform keepOld)
    (targetBoundaryKan left right rightKan)

theorem toNew_preserves : (toNew left right).Preserves (anchorKan left right oldKan leftKan rightKan uniform keepOld)
    (normalKan left right leftKan rightKan uniform) :=
  FamilyMap.Preserves.thenFamily
    (DependentSum.projectsFirst_preserves _ (matchingKan left right uniform.kan rightKan))
    (FamilyMap.Preserves.thenFamily (tower_preserves left right oldKan leftKan rightKan uniform keepOld)
      (boundaryNormal_preserves left right oldKan leftKan rightKan uniform keepOld))

theorem toOld_preserves : (toOld left right).Preserves (anchorKan left right oldKan leftKan rightKan uniform keepOld) oldKan :=
  FamilyMap.Preserves.thenFamily
    (DependentSum.projectsFirst_preserves _ (matchingKan left right uniform.kan rightKan))
    (FamilyMap.Preserves.thenFamily (tower_preserves left right oldKan leftKan rightKan uniform keepOld)
      (boundaryOld_preserves left right oldKan leftKan rightKan uniform keepOld))

section ProjectionObstruction

open BoundSides (CubeSub)
open SignatureNativeJointMappingPathFactorization (graph joint)
open SignatureNativeJointAnchorConnector (coherentName coherentName_old)

private def still : RelativeMapHomotopy
    (((Map.identityMap E).thenMap (graph right)).thenMap (joint left right)) (joint left right) where
  line p := (Apex right).restrict ((graph right).apply p) CubeSub.weaken
  lineAt p := ((joint left right).natural ((graph right).apply p) CubeSub.weaken).symm
  natural p sub := (restrict_weaken_lift (Apex right) ((graph right).apply p) sub).trans
    (congrArg (fun v => (Apex right).restrict v CubeSub.weaken) ((graph right).natural p sub))

private abbrev sectionValue := coherentName left right (Map.identityMap E) (still left right)

private theorem section_reads : (sectionValue left right).thenMap (toOriginal left right) = Map.identityMap E :=
  coherentName_old left right (Map.identityMap E) (still left right)
    (Map.equal_of_apply_eq fun p => restrict_weaken_close _ ((graph right).apply p) false)

private def sectionOld : FamilyMap over (anchorOver left right) (Map.identityMap Q) where
  value := sectionValue left right
  over p := ((toOld left right).over ((sectionValue left right).apply p)).symm.trans
    (congrArg (fun f => over.apply (f.apply p)) (section_reads left right))

/-- Requiring the whole lower comparison to preserve chosen Kan, in
    addition to the original projection, forces the original right map
    to preserve chosen Kan on every box. -/
theorem right_preserves_of_lower {chosen : Kan Cofibrations.original (anchorOver left right)}
    (originalPres : (toOld left right).Preserves chosen oldKan)
    (lowerPres : ((toOld left right).thenFamily right).Preserves chosen rightKan) :
    right.Preserves oldKan rightKan := by
  intro d box allowed
  let lifted := (sectionOld left right).mapBox box
  let projection := toOld left right
  have sectionEq : (sectionOld left right).thenFamily projection = FamilyMap.identityFamily over :=
    FamilyMap.equal_of_value_eq fun p => congrArg (fun map => map.apply p) (section_reads left right)
  have exactBox : projection.mapBox lifted = box :=
    (FamilyMap.mapBox_then (sectionOld left right) projection box).trans
      ((congrArg (fun map => map.mapBox box) sectionEq).trans (FamilyMap.mapBox_identity box))
  have computes := (originalPres lifted allowed).trans (oldKan.compose_equal exactBox allowed allowed)
  have imageBox : ((toOld left right).thenFamily right).mapBox lifted = right.mapBox box :=
    (FamilyMap.mapBox_then projection right lifted).symm.trans (congrArg right.mapBox exactBox)
  exact (congrArg right.value.apply computes).symm.trans
    ((lowerPres lifted allowed).trans (rightKan.compose_equal imageBox allowed allowed))

end ProjectionObstruction

end
end NatCubical.Glue.Sections.SignatureNativeJointAnchorChoice
