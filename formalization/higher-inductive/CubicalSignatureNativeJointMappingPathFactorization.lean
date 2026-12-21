import CubicalSignatureBrownMappingPathFibration
import CubicalSignatureNativePrefixRelativeMapSpaces
import CubicalPresheafSigmaKan
import CubicalSignatureNativeRelativeKanSmallness

namespace NatCubical.Glue.Sections.SignatureNativeJointMappingPathFactorization

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths constant relativeLower relativeLowerUniform)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap relativeEndsKan pullbackKan)
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open SignatureNativeRelativeKanSmallness (Small SmallAt)

universe u

noncomputable section

variable {E Q L R A B : Context.{u}} {over : Map E Q} {leftOver : Map L A} {rightOver : Map R B}
  {leftBase : Map Q A} {rightBase : Map Q B}
  (left : FamilyMap over leftOver leftBase) (right : FamilyMap over rightOver rightBase)

abbrev LeftMatch := leftBase.pullback leftOver
abbrev RightMatch := rightBase.pullback rightOver
private abbrev leftIndex := leftBase.pullbackForget leftOver
private abbrev rightIndex := rightBase.pullbackForget rightOver

/-- The two named matching requests share exactly the original apex index. -/
abbrev Pair := (leftIndex (leftBase := leftBase) (leftOver := leftOver)).pullback
  (rightIndex (rightBase := rightBase) (rightOver := rightOver))

def matchLeft : Map E (LeftMatch (leftBase := leftBase) (leftOver := leftOver)) where
  apply point := ⟨(left.value.apply point, over.apply point), (left.over point).symm⟩
  natural point sub := Subtype.ext (Prod.ext (left.value.natural point sub) (over.natural point sub))

private abbrev rightParameter := over.thenMap rightBase

def lowerRequest : Map E ((endpoint B false).pullback rightOver) where
  apply point := ⟨(right.value.apply point, B.restrict ((rightParameter (over := over) (rightBase := rightBase)).apply point) CubeSub.weaken),
    (restrict_weaken_close B _ false).trans (right.over point).symm⟩
  natural point sub := Subtype.ext (Prod.ext (right.value.natural point sub)
    ((restrict_weaken_lift B ((rightParameter (over := over) (rightBase := rightBase)).apply point) sub).trans
      (congrArg (fun base => B.restrict base CubeSub.weaken) ((rightParameter (over := over) (rightBase := rightBase)).natural point sub))))

/-- Add a vertical path in the right target, keeping its original
    lower image and the complete apex parameter. -/
abbrev Apex := (relativeLower rightOver).pullback (lowerRequest right)

abbrev forget : Map (Apex right) E := (relativeLower rightOver).pullbackProjection (lowerRequest right)

private abbrev trajectory : Map (Apex right) (paths R) := (relativeLower rightOver).pullbackForget (lowerRequest right)

def graph : Map E (Apex right) where
  apply point := ⟨(point, R.restrict (right.value.apply point) CubeSub.weaken), Subtype.ext (Prod.ext
    (restrict_weaken_close R (right.value.apply point) false)
    ((rightOver.natural (right.value.apply point) CubeSub.weaken).symm.trans
      (congrArg (fun base => B.restrict base CubeSub.weaken) (right.over point))))⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((right.value.thenMap (constant R)).natural point sub))

abbrev newLeft : Map (Apex right) L := (forget right).thenMap left.value
abbrev newRight : Map (Apex right) R := (trajectory right).thenMap (endpoint R true)

/-- The strict graph recovers the original left leg. -/
theorem graph_left : (graph right).thenMap (newLeft left right) = left.value := rfl

/-- The strict graph recovers the original right leg. -/
theorem graph_right : (graph right).thenMap (newRight right) = right.value :=
  Map.equal_of_apply_eq fun point => restrict_weaken_close R (right.value.apply point) true

theorem graph_forget : (graph right).thenMap (forget right) = Map.identityMap E := rfl

def forgetUniform (rightKan : Kan Cofibrations.original rightOver) :
    UniformFillers (over := forget right) Cofibrations.original :=
  (relativeLowerUniform rightOver rightKan).pullback (lowerRequest right)

private theorem upper_over {d : Nat} (point : (Apex right).At d) :
    rightOver.apply ((newRight right).apply point) = (rightParameter (over := over) (rightBase := rightBase)).apply point.val.1 :=
  ((rightOver.natural point.val.2 (CubeSub.close true)).symm.trans
    (congrArg (B.restrict · (CubeSub.close true)) (congrArg (fun item => item.val.2) point.property))).trans
      (restrict_weaken_close B _ true)

private abbrev Middle := over.pullback (rightIndex (rightBase := rightBase) (rightOver := rightOver))

private def comparisonMiddle : Map (Apex right) (Middle (over := over) (rightBase := rightBase) (rightOver := rightOver)) where
  apply point := ⟨(⟨((newRight right).apply point, over.apply point.val.1), (upper_over right point).symm⟩, point.val.1), rfl⟩
  natural point sub := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext ((newRight right).natural point sub) (over.natural point.val.1 sub))) rfl)

private def requestEnds : Map (Middle (over := over) (rightBase := rightBase) (rightOver := rightOver)) (relativeEnds rightOver) where
  apply point := {
    named := B.restrict ((rightParameter (over := over) (rightBase := rightBase)).apply point.val.2) CubeSub.weaken
    point side := if side then point.val.1.val.1 else right.value.apply point.val.2
    atEnd side := by
      cases side with
      | false => exact (right.over point.val.2).trans (restrict_weaken_close B _ false).symm
      | true =>
        exact (point.val.1.property.symm.trans (congrArg rightBase.apply point.property).symm).trans
          (restrict_weaken_close B _ true).symm }
  natural point sub := RelativeEnds.ext rightOver
    ((restrict_weaken_lift B ((rightParameter (over := over) (rightBase := rightBase)).apply point.val.2) sub).trans
      (congrArg (fun base => B.restrict base CubeSub.weaken) ((rightParameter (over := over) (rightBase := rightBase)).natural point.val.2 sub)))
    (funext fun side => by cases side; exact right.value.natural point.val.2 sub; rfl)

private abbrev jointPath := (relativeEndsMap rightOver).pullback (requestEnds right)

private def intoJointPath : Map (Apex right) (jointPath right) where
  apply point := ⟨((comparisonMiddle right).apply point, point.val.2), RelativeEnds.ext rightOver
    (congrArg (fun item => item.val.2) point.property)
    (funext fun side => by cases side; exact congrArg (fun item => item.val.1) point.property; rfl)⟩
  natural point sub := Subtype.ext (Prod.ext ((comparisonMiddle right).natural point sub) rfl)

private def readJointPath : Map (jointPath right) (Apex right) where
  apply point := ⟨(point.val.1.val.2, point.val.2), Subtype.ext (Prod.ext
    (congrArg (fun item => item.point false) point.property) (congrArg RelativeEnds.named point.property))⟩
  natural _ _ := rfl

private def jointPathIso : Iso (Apex right) (jointPath right) where
  forward := intoJointPath right
  backward := readJointPath right
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (congrArg (fun item => item.point true) point.property) point.val.1.property)) rfl)) rfl)

private def comparisonMiddleKan (rightKan : Kan Cofibrations.original rightOver) :
    Kan Cofibrations.original (comparisonMiddle right) := by
  have projection : (jointPathIso right).over (comparisonMiddle right) =
      (relativeEndsMap rightOver).pullbackProjection (requestEnds right) :=
    Map.equal_of_apply_eq fun point => congrArg (fun item => item.val.1) ((jointPathIso right).forward_backward point)
  exact (jointPathIso right).readKan (comparisonMiddle right) (projection.symm ▸
    pullbackKan (relativeEndsMap rightOver) (requestEnds right) (relativeEndsKan rightOver rightKan))

private def combine : Map (Middle (over := over) (rightBase := rightBase) (rightOver := rightOver))
    (Pair (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver)) where
  apply point := ⟨(point.val.1, (matchLeft left).apply point.val.2), point.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((matchLeft left).natural point.val.2 sub))

private abbrev leftRequest : Map (Pair (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver))
    (LeftMatch (leftBase := leftBase) (leftOver := leftOver)) :=
  leftIndex.pullbackForget rightIndex

private abbrev combinePullback (left : FamilyMap over leftOver leftBase) :=
  (matchLeft left).pullback (leftRequest (rightBase := rightBase) (rightOver := rightOver))

private def combinePack : Map (Middle (over := over) (rightBase := rightBase) (rightOver := rightOver)) (combinePullback (rightBase := rightBase) (rightOver := rightOver) left) where
  apply point := ⟨((combine left).apply point, point.val.2), rfl⟩
  natural point sub := Subtype.ext (Prod.ext ((combine left).natural point sub) rfl)

private def combineUnpack : Map (combinePullback (rightBase := rightBase) (rightOver := rightOver) left)
    (Middle (over := over) (rightBase := rightBase) (rightOver := rightOver)) where
  apply point := ⟨(point.val.1.val.1, point.val.2),
    (congrArg (fun request => request.val.2) point.property).trans point.val.1.property⟩
  natural _ _ := rfl

private def combineUniform (leftUniform : UniformFillers (over := matchLeft left) Cofibrations.original) :
    UniformFillers (over := combine (rightBase := rightBase) (rightOver := rightOver) left) Cofibrations.original :=
  UniformFillers.retract (larger := (matchLeft left).pullbackProjection (leftRequest (rightBase := rightBase) (rightOver := rightOver)))
    { intoDomain := combinePack left
      backDomain := combineUnpack left
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare point := Subtype.ext (Prod.ext rfl point.property)
      domainCancel _ := rfl
      baseCancel _ := rfl }
    (leftUniform.pullback (leftRequest (rightBase := rightBase) (rightOver := rightOver)))

/-- The joint request after replacing only the right leg by its
    vertical mapping path. -/
def joint : Map (Apex right) (Pair (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver)) :=
  (comparisonMiddle right).thenMap (combine left)

/-- The right two-endpoint lift, followed by the pullback of the
    marked left matching lift, supplies the joint Kan operation. -/
def jointKan (leftUniform : UniformFillers (over := matchLeft left) Cofibrations.original)
    (rightKan : Kan Cofibrations.original rightOver) : Kan Cofibrations.original (joint left right) :=
  DependentSum.composedKan (combineUniform (rightBase := rightBase) (rightOver := rightOver) left leftUniform).kan
    (comparisonMiddleKan right rightKan)

/-- The refined left matching arrow keeps the inherited uniform mark. -/
def refinedLeftUniform (leftUniform : UniformFillers (over := matchLeft left) Cofibrations.original)
    (rightKan : Kan Cofibrations.original rightOver) :
    UniformFillers (over := (forget right).thenMap (matchLeft left)) Cofibrations.original :=
  (forgetUniform right rightKan).compose leftUniform

/-- The whole joint map restricts to the original two requests on the
    strict graph, with no change to the original apex arity. -/
def originalJoint : Map E (Pair (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver)) where
  apply point := ⟨(⟨(right.value.apply point, over.apply point), (right.over point).symm⟩, (matchLeft left).apply point), rfl⟩
  natural point sub := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (right.value.natural point sub) (over.natural point sub)))
    ((matchLeft left).natural point sub))

theorem graph_joint : (graph right).thenMap (joint left right) = originalJoint left right :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
    (restrict_weaken_close R (right.value.apply point) true) rfl)) rfl)

/-- The mapping-path refinement is fibrant over the original arity. -/
def apexKan (sourceKan : Kan Cofibrations.original over) (rightKan : Kan Cofibrations.original rightOver) :
    Kan Cofibrations.original ((forget right).thenMap over) :=
  DependentSum.composedKan sourceKan (forgetUniform right rightKan).kan

theorem apexSmall (source : Small.{u} E) (target : Small.{u} R) : Small.{u} (Apex right) :=
  fun degree => SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same)
    ((source degree).product (target (degree+1)))

section Chosen

abbrev pairIndex : Map (Pair (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver)) Q :=
  (leftRequest (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver)).thenMap leftIndex

private abbrev rightRequest : Map (Pair (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver))
    (RightMatch (rightBase := rightBase) (rightOver := rightOver)) := leftIndex.pullbackProjection rightIndex

def pairLeft : FamilyMap (pairIndex (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver))
    leftOver leftBase where
  value := leftRequest.thenMap (leftBase.pullbackProjection leftOver)
  over point := point.val.2.property.symm

def pairRight : FamilyMap (pairIndex (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver))
    rightOver rightBase where
  value := rightRequest.thenMap (rightBase.pullbackProjection rightOver)
  over point := point.val.1.property.symm.trans (congrArg rightBase.apply point.property.symm)

variable (leftKan : Kan Cofibrations.original leftOver) (rightKan : Kan Cofibrations.original rightOver)

private def pairCompose {d : Nat}
    (box : Box (pairIndex (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver)) d)
    (allowed : Cofibrations.original.allows box.extent) :
    (Pair (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver)).At d :=
  ⟨(⟨(rightKan.compose (pairRight.mapBox box) allowed, box.upper),
      (pairRight.mapBox_upper box).trans (rightKan.atUpper _ _).symm⟩,
    ⟨(leftKan.compose (pairLeft.mapBox box) allowed, box.upper),
      (pairLeft.mapBox_upper box).trans (leftKan.atUpper _ _).symm⟩), rfl⟩

/-- Choose the joint box operation componentwise, using the actual
    original Kan choices at the two targets. -/
def pairKan : Kan Cofibrations.original (pairIndex (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver)) where
  compose := pairCompose leftKan rightKan
  atUpper _ _ := rfl
  natural box allowed sub := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext ((rightKan.natural (pairRight.mapBox box) allowed sub).trans
      (rightKan.compose_equal (pairRight.mapBox_pull box sub) _ _)) (Box.end_restrict box.parameter sub true)))
    (Subtype.ext (Prod.ext ((leftKan.natural (pairLeft.mapBox box) allowed sub).trans
      (leftKan.compose_equal (pairLeft.mapBox_pull box sub) _ _)) (Box.end_restrict box.parameter sub true))))
  full box allowed active := by
    let value := (box.side.endpoint true).value CubeSub.identity active
    have base : (pairIndex (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver)).apply value = box.upper :=
      ((pairIndex (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver)).natural
        (box.side.value CubeSub.identity active) (CubeSub.close true)).symm.trans
        (congrArg (fun q => Q.restrict q (CubeSub.close true)) (by
          have reads := box.sideAt CubeSub.identity active
          rw [cube_lift_identity, Q.identity] at reads
          exact reads))
    exact Subtype.ext (Prod.ext
      (Subtype.ext (Prod.ext (rightKan.full (pairRight.mapBox box) allowed active) (base.symm.trans value.property)))
      (Subtype.ext (Prod.ext (leftKan.full (pairLeft.mapBox box) allowed active) base.symm)))

private theorem pairLeft_preserves :
    (pairLeft (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver)).Preserves
      (pairKan leftKan rightKan) leftKan := fun _ _ => rfl

private theorem pairRight_preserves :
    (pairRight (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver)).Preserves
      (pairKan leftKan rightKan) rightKan := fun _ _ => rfl

variable (leftUniform : UniformFillers (over := matchLeft left) Cofibrations.original)

def refinedLeft : FamilyMap ((forget right).thenMap over) leftOver leftBase :=
  ⟨newLeft left right, fun point => left.over point.val.1⟩

def refinedRight : FamilyMap ((forget right).thenMap over) rightOver rightBase :=
  ⟨newRight right, upper_over right⟩

/-- A single choice on the refined apex preserves the chosen Kan
    operations on both target legs at once. -/
def simultaneousKan : Kan Cofibrations.original ((forget right).thenMap over) :=
  DependentSum.composedKan
    (first := pairIndex (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) (rightOver := rightOver))
    (second := joint left right) (pairKan leftKan rightKan) (jointKan left right leftUniform rightKan)

theorem simultaneous_left : (refinedLeft left right).Preserves (simultaneousKan left right leftKan rightKan leftUniform) leftKan :=
  FamilyMap.Preserves.thenFamily
    (DependentSum.projectsFirst_preserves (pairKan leftKan rightKan) (jointKan left right leftUniform rightKan))
    (pairLeft_preserves leftKan rightKan)

theorem simultaneous_right : (refinedRight right).Preserves (simultaneousKan left right leftKan rightKan leftUniform) rightKan :=
  FamilyMap.Preserves.thenFamily
    (DependentSum.projectsFirst_preserves (pairKan leftKan rightKan) (jointKan left right leftUniform rightKan))
    (pairRight_preserves leftKan rightKan)

end Chosen
end
end NatCubical.Glue.Sections.SignatureNativeJointMappingPathFactorization
