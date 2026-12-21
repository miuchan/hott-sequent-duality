import CubicalSignatureNativeLineForcedGuardedResult
import CubicalSignatureNativeRealizedInitiality
import CubicalSignatureMarkedRoofSourceChange

namespace NatCubical.Glue.Sections.SignatureNativeLineForcedInitialSeed

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativePrefixExternalPiTerminal (unit)
open SignatureNativePrefixCodeLineSingletonTerminal (atObject atObjectSingleton)
open SignatureNativePrefixCodeLineSingletonRoofs (wholeUniform)
open SignatureNativePrefixUniverseTerminal (terminalAt arrow_unique)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeLineForcedGuardedResult (base native arity prior site ends linePrefix resultUniform nonthinModel)
open SignatureNativeRealizedInitiality (Outgoing)
open SignatureSimplicialRealization (Realization)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open RoofLocalization (Functor Transformation)
open OperationalHypercovers (Cocycle)
open RoofNerves
open GuardedCarrierReflection.Localization (inverts)
open SignatureGraphRoofPostcomparison (render)
open SignatureMarkedRoofTargetChange (post)

universe u x y v w

noncomputable section

private def singletonUniform {A E : Context.{u}} {p : Map E A} (unique : SingletonAlong p (Map.identityMap A)) :
    UniformFillers (over := p) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap A) {
    intoDomain := p
    backDomain := unique.sectionMap
    intoBase := Map.identityMap A
    backBase := Map.identityMap A
    intoSquare _ := rfl
    backSquare point := (unique.chosen point).property
    domainCancel point := unique.thin (p.apply point) (unique.chosen (p.apply point)).property rfl
    baseCancel _ := rfl } (UniformFillers.identity _ _)

section Matching

variable {B : Context.{u}} {C : SortCategory.{x,y}} {carrier : Functor C (SignatureNativeDependentSorts.category B)}
  {P : Paths carrier} {S : Shape P}
  {X Y : SignatureNativePrefixUniverseModels.Model S} (f : SignatureNativePrefixUniverseModels.Arrow X Y)
  (target : SingletonAlong Y.projection (Map.identityMap (S.space Y.old)))

private def matchingChart : Iso (S.space X.old) (matchingTarget f) where
  forward := ⟨fun point => ⟨(target.sectionMap.apply ((S.change f.old).apply point), point),
    (target.chosen ((S.change f.old).apply point)).property.symm⟩,
    fun point sub => Subtype.ext (Prod.ext (((S.change f.old).thenMap target.sectionMap).natural point sub) rfl)⟩
  backward := (S.change f.old).pullbackForget Y.projection
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext
    (target.thin ((S.change f.old).apply point.val.2)
      (target.chosen ((S.change f.old).apply point.val.2)).property point.property.symm) rfl)

private def matchingUniform (source : UniformFillers (over := X.projection) Cofibrations.original) :
    UniformFillers (over := matchingMap f) Cofibrations.original := by
  let iso := matchingChart f target
  have forward : UniformFillers (over := iso.forward) Cofibrations.original :=
    UniformFillers.retract (larger := Map.identityMap _) {
      intoDomain := iso.forward
      backDomain := iso.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare := iso.forward_backward
      domainCancel := iso.backward_forward
      baseCancel _ := rfl } (UniformFillers.identity _ _)
  have same : X.projection.thenMap iso.forward = matchingMap f :=
    Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
      (target.thin _ (target.chosen ((S.change f.old).apply point.1)).property (f.value.over point)) rfl)
  exact same ▸ source.compose forward

end Matching

private abbrev unitUniverse (X : native.models.Obj) := terminalAt arity X

private def endSingletons (X : native.models.Obj) : ∀ side,
    SingletonAlong ((ends side).family (unitUniverse X)).family.projection (Map.identityMap (site.space (unitUniverse X)))
  | false => unit _ rfl
  | true => unit _ rfl

abbrev selected (X : native.models.Obj) : Model ends :=
  atObject (S := site) (ends := ends) (unitUniverse X) (endSingletons X)

private abbrev selectedWhole (X : native.models.Obj) :
    SingletonAlong (selected X).native.projection (Map.identityMap ((cylinder site).space (unitUniverse X))) :=
  atObjectSingleton (S := site) (ends := ends) (unitUniverse X) (endSingletons X)

private def intoOld {X : Model ends} {Y : native.models.Obj} (f : native.models.Hom X.old.old Y) :=
  SignatureNativePrefixUniverseTerminal.arrow arity X.old f

private def intoNative {X : Model ends} {Y : native.models.Obj} (f : native.models.Hom X.old.old Y) :
    SignatureNativePrefixUniverseModels.Arrow X.native (selected Y).native :=
  ⟨intoOld f, ⟨(X.native.projection.thenMap ((cylinder site).change (intoOld f))).thenMap (selectedWhole Y).sectionMap,
    fun point => ((selectedWhole Y).chosen (((cylinder site).change (intoOld f)).apply point.1)).property⟩⟩

private def into {X : Model ends} {Y : native.models.Obj} (f : native.models.Hom X.old.old Y) : Arrow X (selected Y) where
  native := intoNative f
  atEnd side := Map.equal_of_apply_eq fun point => by
    let oldMap := intoOld f
    let base := ((ends side).family X.old).family.projection.apply point
    let expected := ((signed site side).map (unitUniverse Y)).apply ((site.change oldMap).apply base)
    apply (selectedWhole Y).thin expected
    · exact ((intoNative f).value.over ((X.includeEnd side).value.apply point)).trans
        ((congrArg ((cylinder site).change oldMap).apply ((X.includeEnd side).over point)).trans
          (congrArg (fun map => map.apply base) ((signed site side).natural oldMap)))
    · exact (((selected Y).includeEnd side).over (((ends side).change oldMap).value.apply point)).trans
        (congrArg ((signed site side).map (unitUniverse Y)).apply (((ends side).change oldMap).over point))

private theorem into_ext {X : Model ends} {Y : native.models.Obj} {f g : Arrow X (selected Y)}
    (same : f.native.old.old = g.native.old.old) : f = g := by
  have old : f.native.old = g.native.old :=
    SignatureNativePrefixUniverseTerminal.arrow_unique arity X.old g.native.old.old f.native.old same |>.trans
      (SignatureNativePrefixUniverseTerminal.arrow_unique arity X.old g.native.old.old g.native.old rfl).symm
  apply Arrow.ext
  exact SignatureNativePrefixUniverseModels.Arrow.ext old (Map.equal_of_apply_eq fun point =>
    (selectedWhole Y).thin _ (f.native.value.over point)
      ((g.native.value.over point).trans (congrArg (fun map => ((cylinder site).change map).apply point.1) old.symm)))

private theorem into_marked {X : Model ends} {Y : native.models.Obj} (f : native.models.Hom X.old.old Y)
    (marked : native.Marked f) : linePrefix.Marked (into f) :=
  ⟨⟨marked, ⟨matchingUniform (@intoOld X Y f) (endSingletons Y true) (resultUniform X)⟩⟩,
    ⟨matchingUniform (@intoNative X Y f) (selectedWhole Y)
      (wholeUniform (old := prior) (S := site) (ends := ends) X (unit _ rfl))⟩⟩

def forgetNative : Functor linePrefix.models native.models where
  obj X := X.old.old
  map f := f.native.old.old
  map_id _ := rfl
  map_comp _ _ := rfl

def sectionNative : Functor native.models linePrefix.models where
  obj := selected
  map f := into f
  map_id _ := into_ext rfl
  map_comp _ _ := into_ext rfl

/-- Collapse the actual constrained line and its selected universe to
    the canonical unit pair at the unchanged native model. -/
def toUnit : Transformation (Nerve.identity linePrefix.models) (forgetNative.comp sectionNative) where
  component X := into (native.models.id X.old.old)
  natural f := into_ext ((native.models.then_id f.native.old.old).trans (native.models.id_then f.native.old.old).symm)

theorem toUnit_marked (X : linePrefix.models.Obj) : linePrefix.Marked (toUnit.component X) :=
  into_marked (native.models.id X.old.old) (native.identityMarked X.old.old)

private abbrev Rendered (X Y : native.models.Obj) :=
  SignatureGraphRoofPostcomparison.render forgetNative linePrefix.Marked native.Marked
    (fun _ mark => mark.1.1) (selected X) (selected Y)

private abbrev Restored (X Y : native.models.Obj) :=
  SignatureGraphRoofPostcomparison.render sectionNative native.Marked linePrefix.Marked
    (fun {A B} f mark => into_marked (X := selected A) (Y := B) f mark) X Y

private def originalToRestored (X Y : native.models.Obj) :
    Transformation (Nerve.identity (Cocycle.category (D := linePrefix.models) linePrefix.Marked (selected X) (selected Y)))
      ((Rendered X Y).comp (Restored X Y)) where
  component roof := ⟨toUnit.component roof.apex,
    into_ext (native.models.id_then roof.left.native.old.old), into_ext (native.models.id_then roof.right.native.old.old)⟩
  natural move := Cocycle.Refinement.ext (D := linePrefix.models) linePrefix.Marked (toUnit.natural move.value)

variable {T : SortCategory.{v,w}} (eval : Realization.{1,v,w} T)

/-- The actual named predecessor retracts to native realized roofs.
    Uniformity is proved only for models that contain the line. -/
def realized (old : SignatureNativeRealizedInitiality.Model eval native) :
    SignatureNativeRealizedInitiality.Model eval linePrefix where
  object := selected old.object
  outgoing target := by
    let source := selected old.object
    let restored := eval.retractPoint (old.outgoing target.old.old) (Rendered old.object target.old.old)
      (Restored old.object target.old.old)
      (.reverse (.step (Nerve.transformationHomotopy (originalToRestored old.object target.old.old))))
    let edge := toUnit.component target
    let inverse := SignatureRoofPostLocalization.ofInverse (C := linePrefix.models) linePrefix.Marked source
      linePrefix.hypercovers edge (GuardedCarrierReflection.Localization.inverts (D := linePrefix.models)
        linePrefix.Marked edge (toUnit_marked target))
    exact eval.retractPoint restored (SignatureMarkedRoofTargetChange.post (C := linePrefix.models)
      linePrefix.Marked source edge) inverse.back inverse.before

/-- A concrete chosen initial seed for the constrained named line. -/
def nativeSeed : SignatureNativeRealizedInitiality.Model eval linePrefix :=
  let nativeModel := SignatureNativeMixedTelescopeInitiality.native base
  realized eval (SignatureNativeRealizedInitiality.ofContraction eval
    (SignatureNativeRawRoofInitiality.Model.ofInitial nativeModel.initial))

/-- The actual labelled Glue source has the same native seed as the
    singleton line. Its original marked collapse transfers realized
    initiality to that nonthin source itself. -/
def nonthinSeed : SignatureNativeRealizedInitiality.Model eval linePrefix where
  object := nonthinModel
  outgoing target := by
    let selectedSeed := nativeSeed eval
    let arrow : linePrefix.models.Hom nonthinModel selectedSeed.object := toUnit.component nonthinModel
    let marked : linePrefix.Marked arrow := toUnit_marked nonthinModel
    let plus := SignatureMarkedRoofSourceChange.push linePrefix.Marked linePrefix.hypercovers arrow marked target
    let minus := SignatureMarkedRoofSourceChange.pull linePrefix.Marked linePrefix.hypercovers arrow target
    exact eval.retractPoint (selectedSeed.outgoing target) plus minus
      (.reverse (.step (Nerve.transformationHomotopy
        (SignatureMarkedRoofSourceChange.unit linePrefix.Marked linePrefix.hypercovers arrow marked target))))

end
end NatCubical.Glue.Sections.SignatureNativeLineForcedInitialSeed
