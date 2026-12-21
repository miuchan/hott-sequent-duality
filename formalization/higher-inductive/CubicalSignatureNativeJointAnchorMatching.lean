import CubicalSignatureNativeJointAnchorConnector

namespace NatCubical.Glue.Sections.SignatureNativeJointAnchorMatching

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeJointMappingPathFactorization (Apex forget matchLeft refinedRight)
open SignatureNativeJointAnchorConnector (Connector Reach firstPath reachProjection oldPoint toReach toOriginal
  toNormalized stored request squareStart squareTrack finalPath compareRight compare_lower compare_upper)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint relativeLower)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap relativeEndsKan)
open CubicalMaps (Iso)

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E Q L R A B : Context.{u}} {over : Map E Q}
  {leftOver : Map L A} {rightOver : Map R B} {leftBase : Map Q A} {rightBase : Map Q B}
  (left : FamilyMap over leftOver leftBase) (right : FamilyMap over rightOver rightBase)

private abbrev m := matchLeft left
private abbrev start := (forget right).thenMap (m left)
private abbrev originalPath := (relativeLower (m left)).pullbackForget
  (SignatureNativeJointMappingPathFactorization.lowerRequest (firstPath left right))

/-- The normalized apex and the original endpoint share the whole left
    matching request, including the apex parameter. -/
abbrev Boundary := (m left).pullback (start left right)

abbrev normalized := (m left).pullbackProjection (start left right)
abbrev original := (m left).pullbackForget (start left right)

private abbrev index := ((normalized left right).thenMap (forget right)).thenMap (over.thenMap rightBase)

private def hEnds : Map (Boundary left right) (relativeEnds (m left)) where
  apply p := {
    named := (SignatureNativeJointMappingPathFactorization.LeftMatch (leftBase := leftBase) (leftOver := leftOver)).restrict ((start left right).apply p.val.1) CubeSub.weaken
    point side := if side then p.val.2 else (forget right).apply p.val.1
    atEnd side := by
      refine Eq.trans ?_ (restrict_weaken_close _ _ side).symm
      cases side
      · rfl
      · exact p.property }
  natural p sub := RelativeEnds.ext _ (restrict_weaken_lift _ _ _ |>.trans
    (congrArg (fun q => (SignatureNativeJointMappingPathFactorization.LeftMatch (leftBase := leftBase) (leftOver := leftOver)).restrict q CubeSub.weaken) ((start left right).natural p.val.1 sub)))
    (funext fun side => by cases side; exact (forget right).natural p.val.1 sub; rfl)

private def kEnds : Map (Boundary left right) (relativeEnds rightOver) where
  apply p := {
    named := B.restrict ((index left right).apply p) CubeSub.weaken
    point side := if side then (refinedRight right).value.apply p.val.1 else right.value.apply p.val.2
    atEnd side := by
      refine Eq.trans ?_ (restrict_weaken_close B _ side).symm
      cases side
      · exact (right.over p.val.2).trans
          (congrArg rightBase.apply (congrArg (fun a => a.val.2) p.property))
      · exact (refinedRight right).over p.val.1 }
  natural p sub := RelativeEnds.ext _ (restrict_weaken_lift _ _ _ |>.trans
    (congrArg (fun q => B.restrict q CubeSub.weaken) ((index left right).natural p sub)))
    (funext fun side => by
      cases side
      · exact right.value.natural p.val.2 sub
      · exact (refinedRight right).value.natural p.val.1 sub)

/-- All visible anchor coordinates with their strict left and right
    endpoint constraints. The hidden tracks supply a Kan fibration onto
    this request. -/
abbrev Target := (relativeEndsMap rightOver).pullback (kEnds left right)

abbrev targetBoundary := (relativeEndsMap rightOver).pullbackProjection (kEnds left right)
abbrev targetPath := (relativeEndsMap rightOver).pullbackForget (kEnds left right)
abbrev targetNormalized := (targetBoundary left right).thenMap (normalized left right)
abbrev targetOriginal := (targetBoundary left right).thenMap (original left right)
abbrev comparisonEndpoints := kEnds left right

theorem target_path_ends : (targetPath left right).thenMap (relativeEndsMap rightOver) =
    (targetBoundary left right).thenMap (comparisonEndpoints left right) :=
  Map.equal_of_apply_eq fun p => p.property

def targetBoundaryKan (rightKan : Kan Cofibrations.original rightOver) :
    Kan Cofibrations.original (targetBoundary left right) :=
  ((relativeEndsMap rightOver).pullbackLift (kEnds left right)).liftKan (relativeEndsKan rightOver rightKan)

private def reached : Map (Connector left right) (Boundary left right) where
  apply p := ⟨((toNormalized left right).apply p, (toOriginal left right).apply p),
    (refinedRight (firstPath left right)).over ((toReach left right).apply p)⟩
  natural p sub := Subtype.ext (Prod.ext ((toNormalized left right).natural p sub) ((toOriginal left right).natural p sub))

def matching : Map (Connector left right) (Target left right) where
  apply p := ⟨((reached left right).apply p, (finalPath left right).apply p),
    RelativeEnds.ext rightOver ((compareRight left right).lineAt p) <| funext fun side => by
      cases side
      · exact congrArg (fun arrow => arrow.apply p) (compare_lower left right)
      · exact congrArg (fun arrow => arrow.apply p) (compare_upper left right)⟩
  natural p sub := Subtype.ext (Prod.ext ((reached left right).natural p sub) ((finalPath left right).natural p sub))

theorem matching_normalized : (matching left right).thenMap (targetNormalized left right) = toNormalized left right := rfl

theorem matching_original : (matching left right).thenMap (targetOriginal left right) = toOriginal left right := rfl

theorem matching_path : (matching left right).thenMap (targetPath left right) = finalPath left right := rfl

theorem coordinates_injective {d : Nat} {p q : (Target left right).At d}
    (norm : p.val.1.val.1 = q.val.1.val.1) (orig : p.val.1.val.2 = q.val.1.val.2)
    (path : p.val.2 = q.val.2) : p = q :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext norm orig)) path)

private abbrev hRequest := (targetBoundary left right).thenMap (hEnds left right)
private abbrev WithH := (relativeEndsMap (m left)).pullback (hRequest left right)
private abbrev hProjection := (relativeEndsMap (m left)).pullbackProjection (hRequest left right)
private abbrev hValue := (relativeEndsMap (m left)).pullbackForget (hRequest left right)

private def reachRead : Map (WithH left right) (Reach left right) where
  apply p := ⟨(p.val.1.val.1.val.1, p.val.2), Subtype.ext (Prod.ext
    (congrArg (fun ends => ends.point false) p.property)
    (congrArg RelativeEnds.named p.property))⟩
  natural p sub := Subtype.ext (Prod.ext ((normalized left right).natural p.val.1.val.1 sub) rfl)

private def reachLift : Map (Connector left right) (WithH left right) where
  apply p := ⟨((matching left right).apply p, (originalPath left right).apply ((toReach left right).apply p)),
    RelativeEnds.ext (m left)
      (congrArg (fun pair => pair.val.2) ((toReach left right).apply p).property)
      (funext fun side => by
        cases side
        · exact (congrArg (fun pair => pair.val.1) ((toReach left right).apply p).property)
        · rfl)⟩
  natural p sub := Subtype.ext (Prod.ext ((matching left right).natural p sub)
    (((toReach left right).thenMap (originalPath left right)).natural p sub))

private def squareEnds : Map (WithH left right) (relativeEnds (relativeEndsMap rightOver)) where
  apply p := {
    named := (request left right).apply ((reachRead left right).apply p)
    point side := if side then p.val.1.val.2 else (stored right).apply p.val.1.val.1.val.1
    atEnd side := by
      cases side
      · exact ((squareStart left right).apply ((reachRead left right).apply p)).property.symm
      · refine p.val.1.property.trans ?_
        apply RelativeEnds.ext
        · change B.restrict ((index left right).apply p.val.1.val.1) CubeSub.weaken =
            B.restrict (B.restrict (B.restrict ((index left right).apply p.val.1.val.1) CubeSub.weaken) CubeSub.weaken.lift)
              (CubeSub.close true).lift
          rw [B.compose, CubeSub.lift_compose, weaken_close, cube_lift_identity, B.identity]
        · funext face
          cases face
          · exact (congrArg right.value.apply (congrArg (fun ends => ends.point true) p.property).symm).trans
              (right.value.natural p.val.2 (CubeSub.close true)).symm
          · exact (restrict_weaken_close R _ true).symm }
  natural p sub := RelativeEnds.ext _ (((reachRead left right).thenMap (request left right)).natural p sub)
    (funext fun side => by cases side; exact (stored right).natural p.val.1.val.1.val.1 sub; rfl)

private abbrev Factored := (relativeEndsMap (relativeEndsMap rightOver)).pullback (squareEnds left right)
private abbrev sProjection := (relativeEndsMap (relativeEndsMap rightOver)).pullbackProjection (squareEnds left right)

private def toFactored : Map (Connector left right) (Factored left right) where
  apply p := ⟨((reachLift left right).apply p, (squareTrack left right).apply p),
    RelativeEnds.ext (relativeEndsMap rightOver)
      (congrArg (fun pair => pair.val.2) p.property)
      (funext fun side => by
        cases side
        · exact (congrArg (fun pair => pair.val.1) p.property)
        · rfl)⟩
  natural p sub := Subtype.ext (Prod.ext ((reachLift left right).natural p sub) ((squareTrack left right).natural p sub))

private def fromFactored : Map (Factored left right) (Connector left right) where
  apply p := ⟨((reachRead left right).apply p.val.1, p.val.2), Subtype.ext (Prod.ext
    (congrArg (fun ends => ends.point false) p.property) (congrArg RelativeEnds.named p.property))⟩
  natural p sub := Subtype.ext (Prod.ext ((reachRead left right).natural p.val.1 sub) rfl)

private def chart : Iso (Connector left right) (Factored left right) where
  forward := toFactored left right
  backward := fromFactored left right
  backward_forward _ := Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)
  forward_backward p := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (coordinates_injective left right rfl
    (congrArg (fun ends => ends.point true) p.val.1.property)
    (congrArg (fun ends => ends.point true) p.property)) rfl)) rfl)

/-- Hold the complete normalized, original, and comparison outputs
    fixed by supplying both endpoints at each of the two fibration steps. -/
def matchingKan (leftKan : Kan Cofibrations.original (m left))
    (rightKan : Kan Cofibrations.original rightOver) : Kan Cofibrations.original (matching left right) := by
  let composite := DependentSum.composedKan
    (((relativeEndsMap (m left)).pullbackLift (hRequest left right)).liftKan (relativeEndsKan (m left) leftKan))
    (((relativeEndsMap (relativeEndsMap rightOver)).pullbackLift (squareEnds left right)).liftKan
      (relativeEndsKan (relativeEndsMap rightOver) (relativeEndsKan rightOver rightKan)))
  have reads : (chart left right).over (matching left right) = (sProjection left right).thenMap (hProjection left right) :=
    Map.equal_of_apply_eq fun p => congrArg (fun q => q.val.1.val.1) ((chart left right).forward_backward p)
  exact (chart left right).readKan (matching left right) (reads.symm ▸ composite)

/-- The comparison may move while both prescribed endpoint apices
    remain fixed. -/
def boundaryMatchingKan (leftKan : Kan Cofibrations.original (m left))
    (rightKan : Kan Cofibrations.original rightOver) :
    Kan Cofibrations.original ((matching left right).thenMap (targetBoundary left right)) :=
  DependentSum.composedKan (targetBoundaryKan left right rightKan) (matchingKan left right leftKan rightKan)

end
end NatCubical.Glue.Sections.SignatureNativeJointAnchorMatching
