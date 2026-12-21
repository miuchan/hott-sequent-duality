import CubicalSignatureNativePrefixIdentityInputs
import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativePrefixRelativeIdentityRequests

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits
  (pathShape endpointMorphism pathMorphism constantMorphism product productProjection productLift pullback left right lift)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownMappingPathFibration (relativeEnds RelativeEnds relativeEndsMap relativeEndsKan pullbackKan)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S E I : Shape P} (over : Morphism E I)

private abbrev double (A : Shape P) := product (fun _ : ULift.{u} Bool => A)

abbrev projectEnds : Morphism (double E) (double I) :=
  productLift _ fun side => (productProjection (fun _ : ULift.{u} Bool => E) side).thenMap over

abbrev baseEnds (I : Shape P) : Morphism (pathShape I) (double I) :=
  productLift _ (fun slot => endpointMorphism I slot.down)

/-- The two endpoint values and the whole base line, with each endpoint
    in its prescribed base fibre. -/
abbrev Requests := pullback (projectEnds over) (baseEnds I)

private abbrev valueEnds := productLift (fun _ : ULift.{u} Bool => E) (fun slot => endpointMorphism E slot.down)

private theorem observes_agrees (X : C.Obj) :
    ((valueEnds (E := E)).map X).thenMap ((projectEnds over).map X) =
      ((pathMorphism over).map X).thenMap ((baseEnds I).map X) :=
  Map.equal_of_apply_eq fun point => funext fun side =>
    ((over.map X).natural point (BoundSides.CubeSub.close side.down)).symm

/-- Joint evaluation at a compatible request, with all cubical motions. -/
def observe : Morphism (pathShape E) (Requests over) :=
  lift (projectEnds over) (baseEnds I) valueEnds (pathMorphism over) (observes_agrees over)

variable (index : Morphism S I) (ends : Bool → Morphism S E)
  (typed : ∀ side, (ends side).thenMap over = index)

include typed in
private theorem prescribed_agrees (X : C.Obj) :
    ((productLift (fun _ : ULift.{u} Bool => E) (fun slot => ends slot.down)).map X).thenMap ((projectEnds over).map X) =
      ((index.thenMap (constantMorphism I)).map X).thenMap ((baseEnds I).map X) :=
  Map.equal_of_apply_eq fun point => funext fun side =>
    (congrArg (fun move : Morphism S I => (move.map X).apply point) (typed side.down)).trans
      (restrict_weaken_close (I.space X) ((index.map X).apply point) side.down).symm

/-- The old prescribed two values and constant base path are an actual
    compatible request when both values have the checked index. -/
def prescribed : Morphism S (Requests over) :=
  lift (projectEnds over) (baseEnds I) (productLift _ (fun slot => ends slot.down)) (index.thenMap (constantMorphism I))
    (prescribed_agrees over index ends typed)

abbrev identity := pullback (prescribed over index ends typed) (observe over)

abbrev parameter := left (prescribed over index ends typed) (observe over)

abbrev whole := right (prescribed over index ends typed) (observe over)

private abbrev native := SignatureNativePrefixIdentityInputs.identityArity over index ends

private abbrev nativeParameter := SignatureNativePrefixIdentityInputs.parameter over index ends

private abbrev nativeWhole := SignatureNativePrefixIdentityInputs.line over index ends

private theorem into_agrees (X : C.Obj) :
    ((nativeParameter over index ends).map X).thenMap ((prescribed over index ends typed).map X) =
      ((nativeWhole over index ends).map X).thenMap ((observe over).map X) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (funext fun side => (congrFun point.property (.endpoint side.down)).symm)
    (congrFun point.property .index).symm)

/-- Repackage the actual prior identity arity without changing either the
    parameter or the whole path, including along all prefix motions. -/
def into : Morphism (native over index ends) (identity over index ends typed) :=
  lift (prescribed over index ends typed) (observe over) (nativeParameter over index ends)
    (nativeWhole over index ends) (into_agrees over index ends typed)

private theorem from_agrees (X : C.Obj) :
    ((parameter over index ends typed).map X).thenMap
      ((SignatureNativePrefixIdentityInputs.prescribed index ends).map X) =
    ((whole over index ends typed).map X).thenMap
      ((SignatureNativePrefixIdentityInputs.observed over).map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  funext slot
  cases slot with
  | endpoint side => exact (congrArg (fun (value : (Requests over).space X |>.At d) => value.val.1 (ULift.up side)) point.property).symm
  | index => exact (congrArg (fun (value : (Requests over).space X |>.At d) => value.val.2) point.property).symm

def toNative : Morphism (identity over index ends typed) (native over index ends) :=
  lift (SignatureNativePrefixIdentityInputs.prescribed index ends) (SignatureNativePrefixIdentityInputs.observed over)
    (parameter over index ends typed) (whole over index ends typed) (from_agrees over index ends typed)

theorem into_parameter : (into over index ends typed).thenMap (parameter over index ends typed) =
    nativeParameter over index ends := Morphism.ext (funext fun _ => rfl)

theorem into_whole : (into over index ends typed).thenMap (whole over index ends typed) =
    nativeWhole over index ends := Morphism.ext (funext fun _ => rfl)

theorem into_from : (into over index ends typed).thenMap (toNative over index ends typed) =
    Morphism.id (native over index ends) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => Subtype.ext rfl)

theorem from_into : (toNative over index ends typed).thenMap (into over index ends typed) =
    Morphism.id (identity over index ends typed) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => Subtype.ext rfl)

variable (X : C.Obj)

/-- The factorized request really is the native two-endpoint request,
    with the same projected whole base line in each generalized degree. -/
def requestsIso : Iso ((Requests over).space X) (relativeEnds (over.map X)) where
  forward := ⟨fun point => ⟨point.val.2, (fun side => point.val.1 (ULift.up side)),
    fun side => (congrFun point.property (ULift.up side)).symm⟩,
    fun _ _ => RelativeEnds.ext _ rfl rfl⟩
  backward := ⟨fun point => ⟨((fun slot => point.point slot.down), point.named), funext fun slot => (point.atEnd slot.down).symm⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := Subtype.ext rfl
  forward_backward _ := RelativeEnds.ext _ rfl rfl

theorem observe_reads : ((observe over).map X).thenMap (requestsIso over X).forward =
    relativeEndsMap (over.map X) :=
  Map.equal_of_apply_eq fun _ => RelativeEnds.ext _ rfl rfl

/-- Base relabelling keeps the original relative path operation. -/
def observeKan (kan : Kan Cofibrations.original (over.map X)) : Kan Cofibrations.original ((observe over).map X) := by
  let iso := requestsIso over X
  let move : FamilyMap ((observe over).map X) (relativeEndsMap (over.map X)) iso.forward :=
    ⟨Map.identityMap _, fun point => (congrArg (fun map => map.apply point) (observe_reads over X)).symm⟩
  let lift : move.Lift := {
    lift := fun _ value _ => value
    lift_parameter := fun _ value equality => ((iso.backward_forward _).symm.trans
      (congrArg iso.backward.apply ((move.over value).symm.trans equality))).trans (iso.backward_forward _)
    lift_value := fun _ _ _ => rfl
    ext := fun _ equal => equal }
  exact lift.liftKan (relativeEndsKan (over.map X) kan)

/-- The original identity compiler has the actual relative path fibration
    after rearranging the request over the unchanged parameter. -/
def parameterKan (kan : Kan Cofibrations.original (over.map X)) :
    Kan Cofibrations.original ((nativeParameter over index ends).map X) := by
  let iso : Iso ((native over index ends).space X) ((identity over index ends typed).space X) :=
    ⟨(into over index ends typed).map X, (toNative over index ends typed).map X,
      fun point => congrArg (fun move : Morphism (native over index ends) (native over index ends) =>
        (move.map X).apply point) (into_from over index ends typed),
      fun point => congrArg (fun move : Morphism (identity over index ends typed) (identity over index ends typed) =>
        (move.map X).apply point) (from_into over index ends typed)⟩
  exact iso.readKan ((nativeParameter over index ends).map X)
    (pullbackKan ((observe over).map X) ((prescribed over index ends typed).map X) (observeKan over X kan))

end
end NatCubical.Glue.Sections.SignatureNativePrefixRelativeIdentityRequests
