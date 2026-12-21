import CubicalSignatureNativeDependentPathSquareIndexMarks
import CubicalSignatureNativeDependentFibrations

namespace NatCubical.Glue.Sections.SignatureNativeDependentPathSquareMarks

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow Marked matchingMap matchingTarget)
open SignatureNativeDependentFibrations (Chosen)
open SignatureNativeDependentMappingPaths (model left leftIndex indexTrajectory indexTrajectory_lower
  totalTrajectory trajectory_index trajectory_lower)
open SignatureNativeDependentPathSquares (map map_left mapIndex_left mapIndex_trajectory map_trajectory)
open SignatureNativeDependentPathSquareIndexMarks (indexUniform)
open SignatureNativeDependentPathNames (name name_index name_left name_trajectory ext_at)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths relativeLower relativeLowerUniform)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {X Y U V : Model B} {f : Arrow X Y} {g : Arrow U V}
  (source : Arrow X U) (target : Arrow Y V) (square : f.thenMap target = source.thenMap g)

private abbrev move := map source target square
private abbrev Result := matchingTarget (move source target square)

private def askSource : Map (Result source target square) (matchingTarget source) where
  apply point := ⟨((left g).total.value.apply point.val.1, (leftIndex f).value.apply point.val.2),
    (congrArg (fun arrow => arrow.index.value.apply point.val.2) (map_left source target square)).symm.trans
      ((congrArg (leftIndex g).value.apply point.property).trans ((left g).commutes_at point.val.1))⟩
  natural point sub := Subtype.ext (Prod.ext ((left g).total.value.natural point.val.1 sub)
    ((leftIndex f).value.natural point.val.2 sub))

private abbrev SourceLift := (matchingMap source).pullback (askSource source target square)

private abbrev toResult := (matchingMap source).pullbackProjection (askSource source target square)

private def askWhole : Map (Result source target square) (paths (matchingTarget target)) where
  apply point := ⟨((totalTrajectory g).apply point.val.1, (indexTrajectory f).apply point.val.2),
    (congrArg (fun route => route.apply point.val.2) (mapIndex_trajectory source target square)).symm.trans
      ((congrArg (indexTrajectory g).apply point.property).trans (trajectory_index g point.val.1).symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((totalTrajectory g).natural point.val.1 sub)
    ((indexTrajectory f).natural point.val.2 sub))

private theorem sourceValue {d : Nat} (point : (SourceLift source target square).At d) :
    source.total.value.apply point.val.2 = (left g).total.value.apply point.val.1.val.1 :=
  congrArg (fun value => value.val.1) point.property

private theorem sourceIndex {d : Nat} (point : (SourceLift source target square).At d) :
    X.projection.value.apply point.val.2 = (leftIndex f).value.apply point.val.1.val.2 :=
  congrArg (fun value => value.val.2) point.property

private theorem whole_start {d : Nat} (point : (SourceLift source target square).At d) :
    (endpoint (matchingTarget target) false).apply ((askWhole source target square).apply point.val.1) =
      (matchingMap target).apply (f.total.value.apply point.val.2) := by
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg (fun route => route.apply point.val.1.val.1) (trajectory_lower g)).trans
      ((congrArg g.total.value.apply (sourceValue source target square point)).symm.trans
        (congrArg (fun arrow => arrow.total.value.apply point.val.2) square).symm)
  · exact (congrArg (fun route => route.apply point.val.1.val.2) (indexTrajectory_lower f)).trans
      ((congrArg f.index.value.apply (sourceIndex source target square point)).symm.trans (f.commutes_at point.val.2))

private def askPath : Map (SourceLift source target square)
    ((endpoint (matchingTarget target) false).pullback (matchingMap target)) where
  apply point := ⟨(f.total.value.apply point.val.2, (askWhole source target square).apply point.val.1), whole_start source target square point⟩
  natural point sub := Subtype.ext (Prod.ext (f.total.value.natural point.val.2 sub)
    ((askWhole source target square).natural point.val.1 sub))

private abbrev WholeLift := (relativeLower (matchingMap target)).pullback (askPath source target square)

private abbrev toSource := (relativeLower (matchingMap target)).pullbackProjection (askPath source target square)

private def recordSource : Map (model f).total.family.total (SourceLift source target square) where
  apply point := ⟨((matchingMap (move source target square)).apply point, (left f).total.value.apply point),
    Subtype.ext (Prod.ext
      ((congrArg (fun arrow => arrow.total.value.apply point) (map_left source target square)).symm)
      (((left f).commutes_at point).symm))⟩
  natural point sub := Subtype.ext (Prod.ext ((matchingMap (move source target square)).natural point sub)
    ((left f).total.value.natural point sub))

private def record : Map (model f).total.family.total (WholeLift source target square) where
  apply point := ⟨((recordSource source target square).apply point, (totalTrajectory f).apply point),
    Subtype.ext (Prod.ext (congrArg (fun route => route.apply point) (trajectory_lower f))
      (Subtype.ext (Prod.ext (congrArg (fun route => route.apply point) (map_trajectory source target square)).symm
        (trajectory_index f point))))⟩
  natural point sub := Subtype.ext (Prod.ext ((recordSource source target square).natural point sub)
    ((totalTrajectory f).natural point sub))

private def useIndex : Map (WholeLift source target square) (model f).index.family.total :=
  ⟨fun point => point.val.1.val.1.val.2, fun _ _ => rfl⟩

private abbrev useLower := (matchingMap source).pullbackForget (askSource source target square)

private abbrev useLine := (relativeLower (matchingMap target)).pullbackForget (askPath source target square)

private theorem savedLower : (useLine source target square).thenMap (endpoint Y.total.family.total false) =
    ((toSource source target square).thenMap (useLower source target square)).thenMap f.total.value :=
  Map.equal_of_apply_eq fun point => congrArg (fun value => value.val.1) point.property

private theorem savedLine : (useLine source target square).thenMap (applyPaths Y.projection.value) =
    (useIndex source target square).thenMap (indexTrajectory f) :=
  Map.equal_of_apply_eq fun point => congrArg (fun value => value.val.2.val.2) point.property

private theorem savedIndex : ((toSource source target square).thenMap (useLower source target square)).thenMap X.projection.value =
    (useIndex source target square).thenMap (leftIndex f).value :=
  Map.equal_of_apply_eq fun point => sourceIndex source target square point.val.1

private def nameLift : Map (WholeLift source target square) (model f).total.family.total :=
  SignatureNativeDependentPathNames.name (S := WholeLift source target square) f
    (useIndex source target square) ((toSource source target square).thenMap (useLower source target square))
    (useLine source target square) (savedIndex source target square) (savedLower source target square) (savedLine source target square)

private theorem nameLift_index {d : Nat} (point : (WholeLift source target square).At d) :
    (model f).projection.value.apply ((nameLift source target square).apply point) = point.val.1.val.1.val.2 :=
  congrArg (fun names => names.apply point) (name_index (S := WholeLift source target square) f _ _ _ _ _ _)

private theorem nameLift_source {d : Nat} (point : (WholeLift source target square).At d) :
    (left f).total.value.apply ((nameLift source target square).apply point) = point.val.1.val.2 :=
  congrArg (fun names => names.apply point) (name_left (S := WholeLift source target square) f _ _ _ _ _ _)

private theorem nameLift_line {d : Nat} (point : (WholeLift source target square).At d) :
    (totalTrajectory f).apply ((nameLift source target square).apply point) = point.val.2 :=
  congrArg (fun names => names.apply point) (name_trajectory (S := WholeLift source target square) f _ _ _ _ _ _)

private theorem name_record {d : Nat} (point : (model f).total.family.total.At d) :
    (nameLift source target square).apply ((record source target square).apply point) = point :=
  ext_at f (nameLift_index source target square _) (nameLift_source source target square _) (nameLift_line source target square _)

private theorem nameLift_matches {d : Nat} (point : (WholeLift source target square).At d) :
    (matchingMap (move source target square)).apply ((nameLift source target square).apply point) = point.val.1.val.1 := by
  apply Subtype.ext
  apply Prod.ext
  · let chosen := (nameLift source target square).apply point
    apply ext_at g
    · exact ((move source target square).commutes_at chosen).symm.trans
        ((congrArg (move source target square).index.value.apply (nameLift_index source target square point)).trans
          point.val.1.val.1.property)
    · exact (congrArg (fun arrow => arrow.total.value.apply chosen) (map_left source target square)).trans
        ((congrArg source.total.value.apply (nameLift_source source target square point)).trans (sourceValue source target square point.val.1))
    · exact (congrArg (fun route => route.apply chosen) (map_trajectory source target square)).trans
        ((congrArg target.total.value.apply (nameLift_line source target square point)).trans
          (congrArg (fun line => line.val.2.val.1) point.property))
  · exact nameLift_index source target square point

/-- Both coordinates of the actual dependent matching problem lift
    by the original source mark followed by the chosen relative target
    path lifting with its exact original lower cap. -/
def matchingUniform (sourceUniform : UniformFillers (over := matchingMap source) Cofibrations.original)
    (targetKan : Kan Cofibrations.original (matchingMap target)) :
    UniformFillers (over := matchingMap (move source target square)) Cofibrations.original :=
  UniformFillers.retract (larger := (toSource source target square).thenMap (toResult source target square)) {
    intoDomain := record source target square
    backDomain := nameLift source target square
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := nameLift_matches source target square
    domainCancel := name_record source target square
    baseCancel := fun _ => rfl }
    (((relativeLowerUniform (matchingMap target) targetKan).pullback (askPath source target square)).compose
      (sourceUniform.pullback (askSource source target square)))

/-- The actual native path-square construction preserves the two-level
    original mark with a marked source and a chosen fibrant target map. -/
theorem map_marked_of_fibration (first : Marked source) (next : Chosen target) : Marked (move source target square) :=
  ⟨⟨indexUniform source target square (Classical.choice first.1) next.index⟩,
    ⟨matchingUniform source target square (Classical.choice first.2) next.matching⟩⟩

theorem map_marked (first : Marked source) (next : Marked target) : Marked (move source target square) :=
  map_marked_of_fibration source target square first (Chosen.ofMarked next)

end
end NatCubical.Glue.Sections.SignatureNativeDependentPathSquareMarks
