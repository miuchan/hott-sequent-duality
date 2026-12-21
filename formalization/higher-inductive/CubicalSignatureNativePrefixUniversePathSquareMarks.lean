import CubicalSignatureNativePrefixUniversePathSquares
import CubicalSignatureNativeUniversePathNames

namespace NatCubical.Glue.Sections.SignatureNativePrefixUniversePathSquareMarks

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow matchingMap matchingTarget)
open SignatureNativePrefixUniversePaths (apex apex_ext left trajectory trajectory_projects trajectory_lower)
open SignatureNativePrefixUniversePathSquares (Square)
open SignatureNativeUniversePathNames (Name name name_base name_source name_whole)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths relativeLower relativeLowerUniform)
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {X Y U V : Model S} {f : Arrow X Y} {g : Arrow U V} {a : Arrow X U} {b : Arrow Y V}
  (square : Square (f := f) (g := g) a b) (commutes : f.thenMap b = a.thenMap g)

private abbrev Result := matchingTarget (square.lift commutes)

private abbrev floor := S.change (P f.old).left

private theorem sourceBase : (S.change square.old).thenMap (S.change (P g.old).left) =
    (floor (f := f)).thenMap (S.change a.old) :=
  ((S.change_comp square.old (P g.old).left).symm.trans (congrArg S.change square.atSource)).trans
    (S.change_comp (P f.old).left a.old)

private def askSource : Map (Result square commutes) (matchingTarget a) where
  apply point := ⟨((left g).value.value.apply point.val.1, (floor (f := f)).apply point.val.2),
    (congrArg (fun route => route.apply point.val.2) (sourceBase square)).symm.trans
      ((congrArg (S.change (P g.old).left).apply point.property).trans ((left g).value.over point.val.1).symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((left g).value.value.natural point.val.1 sub)
    ((floor (f := f)).natural point.val.2 sub))

private abbrev SourceLift := (matchingMap a).pullback (askSource square commutes)

private abbrev toResult := (matchingMap a).pullbackProjection (askSource square commutes)

private def askWhole : Map (Result square commutes) (paths (matchingTarget b)) where
  apply point := ⟨((trajectory g).apply point.val.1, (S.motion f.old).apply point.val.2),
    (congrArg (fun route => route.apply point.val.2) square.arity).symm.trans
      ((congrArg (S.motion g.old).apply point.property).trans
        (congrArg (fun route => route.apply point.val.1) (trajectory_projects g)).symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((trajectory g).natural point.val.1 sub)
    ((S.motion f.old).natural point.val.2 sub))

private theorem sourceValue {d : Nat} (point : (SourceLift square commutes).At d) :
    a.value.value.apply point.val.2 = (left g).value.value.apply point.val.1.val.1 :=
  congrArg (fun value => value.val.1) point.property

private theorem sourceIndex {d : Nat} (point : (SourceLift square commutes).At d) :
    X.projection.apply point.val.2 = (floor (f := f)).apply point.val.1.val.2 :=
  congrArg (fun value => value.val.2) point.property

private theorem whole_start {d : Nat} (point : (SourceLift square commutes).At d) :
    (endpoint (matchingTarget b) false).apply ((askWhole square commutes).apply point.val.1) =
      (matchingMap b).apply (f.value.value.apply point.val.2) := by
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg (fun route => route.apply point.val.1.val.1) (trajectory_lower g)).trans
      ((congrArg g.value.value.apply (sourceValue square commutes point)).symm.trans
        (congrArg (fun arrow => arrow.value.value.apply point.val.2) commutes).symm)
  · exact (congrArg (fun route => route.apply point.val.1.val.2) (S.motion_lower f.old)).trans
      ((congrArg (S.change f.old).apply (sourceIndex square commutes point)).symm.trans (f.value.over point.val.2).symm)

private def askPath : Map (SourceLift square commutes)
    ((endpoint (matchingTarget b) false).pullback (matchingMap b)) where
  apply point := ⟨(f.value.value.apply point.val.2, (askWhole square commutes).apply point.val.1), whole_start square commutes point⟩
  natural point sub := Subtype.ext (Prod.ext (f.value.value.natural point.val.2 sub)
    ((askWhole square commutes).natural point.val.1 sub))

private abbrev WholeLift := (relativeLower (matchingMap b)).pullback (askPath square commutes)

private abbrev toSource := (relativeLower (matchingMap b)).pullbackProjection (askPath square commutes)

private def recordSource : Map (apex f).total (SourceLift square commutes) where
  apply point := ⟨((matchingMap (square.lift commutes)).apply point, (left f).value.value.apply point),
    Subtype.ext (Prod.ext
      ((congrArg (fun arrow => arrow.value.value.apply point) (square.lift_left commutes)).symm)
      ((left f).value.over point))⟩
  natural point sub := Subtype.ext (Prod.ext ((matchingMap (square.lift commutes)).natural point sub)
    ((left f).value.value.natural point sub))

private def record : Map (apex f).total (WholeLift square commutes) where
  apply point := ⟨((recordSource square commutes).apply point, (trajectory f).apply point),
    Subtype.ext (Prod.ext (congrArg (fun route => route.apply point) (trajectory_lower f))
      (Subtype.ext (Prod.ext (congrArg (fun route => route.apply point) (square.lift_trajectory commutes)).symm
        (congrArg (fun route => route.apply point) (trajectory_projects f)))))⟩
  natural point sub := Subtype.ext (Prod.ext ((recordSource square commutes).natural point sub)
    ((trajectory f).natural point sub))

private def useArity : Map (WholeLift square commutes) (S.space (P f.old).apex) :=
  ⟨fun point => point.val.1.val.1.val.2, fun _ _ => rfl⟩

private abbrev useLower := (matchingMap a).pullbackForget (askSource square commutes)

private abbrev useLine := (relativeLower (matchingMap b)).pullbackForget (askPath square commutes)

private def request : Name f (WholeLift square commutes) where
  base := useArity square commutes
  source := (toSource square commutes).thenMap (useLower square commutes)
  whole := useLine square commutes
  source_over := Map.equal_of_apply_eq fun point => sourceIndex square commutes point.val.1
  whole_over := Map.equal_of_apply_eq fun point => congrArg (fun value => value.val.2.val.2) point.property
  starts := Map.equal_of_apply_eq fun point => congrArg (fun value => value.val.1) point.property

private abbrev nameLift := SignatureNativeUniversePathNames.name f (request square commutes)

private theorem nameLift_arity {d : Nat} (point : (WholeLift square commutes).At d) :
    (apex f).projection.apply ((nameLift square commutes).apply point) = point.val.1.val.1.val.2 :=
  congrArg (fun names => names.apply point) (name_base f (request square commutes))

private theorem nameLift_source {d : Nat} (point : (WholeLift square commutes).At d) :
    (left f).value.value.apply ((nameLift square commutes).apply point) = point.val.1.val.2 :=
  congrArg (fun names => names.apply point) (name_source f (request square commutes))

private theorem nameLift_line {d : Nat} (point : (WholeLift square commutes).At d) :
    (trajectory f).apply ((nameLift square commutes).apply point) = point.val.2 :=
  congrArg (fun names => names.apply point) (name_whole f (request square commutes))

private theorem name_record {d : Nat} (point : (apex f).total.At d) :
    (nameLift square commutes).apply ((record square commutes).apply point) = point :=
  apex_ext f (nameLift_arity square commutes _) (nameLift_source square commutes _) (nameLift_line square commutes _)

private theorem nameLift_matches {d : Nat} (point : (WholeLift square commutes).At d) :
    (matchingMap (square.lift commutes)).apply ((nameLift square commutes).apply point) = point.val.1.val.1 := by
  apply Subtype.ext
  apply Prod.ext
  · let chosen := (nameLift square commutes).apply point
    apply apex_ext g
    · exact ((square.lift commutes).value.over chosen).trans
        ((congrArg (S.change square.old).apply (nameLift_arity square commutes point)).trans point.val.1.val.1.property)
    · exact (congrArg (fun arrow => arrow.value.value.apply chosen) (square.lift_left commutes)).trans
        ((congrArg a.value.value.apply (nameLift_source square commutes point)).trans (sourceValue square commutes point.val.1))
    · exact (congrArg (fun route => route.apply chosen) (square.lift_trajectory commutes)).trans
        ((congrArg b.value.value.apply (nameLift_line square commutes point)).trans
          (congrArg (fun line => line.val.2.val.1) point.property))
  · exact nameLift_arity square commutes point

/-- At the actual Cartesian arity of the native mapping path, fill
    the original source matching problem and then lift the full
    target matching path with its required lower end. -/
def matchingUniform (sourceUniform : UniformFillers (over := matchingMap a) Cofibrations.original)
    (targetKan : Kan Cofibrations.original (matchingMap b)) :
    UniformFillers (over := matchingMap (square.lift commutes)) Cofibrations.original :=
  UniformFillers.retract (larger := (toSource square commutes).thenMap (toResult square commutes)) {
    intoDomain := record square commutes
    backDomain := nameLift square commutes
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := nameLift_matches square commutes
    domainCancel := name_record square commutes
    baseCancel := fun _ => rfl }
    (((relativeLowerUniform (matchingMap b) targetKan).pullback (askPath square commutes)).compose
      (sourceUniform.pullback (askSource square commutes)))

end
end NatCubical.Glue.Sections.SignatureNativePrefixUniversePathSquareMarks
