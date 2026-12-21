import CubicalSignatureNativePrefixAttachmentTestMaps
import CubicalSignatureNativeGuardedCellCorners

namespace NatCubical.Glue.Sections.SignatureNativeVariableBaseAttachmentLifting

open SignatureIdentityCompiler (Context)
open SignatureNativePointedChoiceFilling (maps Cube postcompose)
open SignatureNativeGuardedCellCorners (precompose)
open SignatureNativePrefixRelativeMapSpaces (Product tensor atProbe)
open SignatureNativePrefixLoopPairLifting
  (Mono LiftsMonos Union inclusion inclusionMono fromX fromK glue glue_left glue_right)
open SignatureNativePrefixTestEndpointCorner (LiftsAlong TestLifting)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion pullback_lifts)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixCoherentLoopLifting (contractedOfLifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (ContractedFibres)

universe u

noncomputable section

def evaluate {S P V : Context.{u}} (map : Map P (maps S V)) : Map (Product S P) V where
  apply {d} point := (map.apply point.2).apply (point.1, genericCube d)
  natural {d e} point sub := ((map.apply point.2).natural (point.1, genericCube d) sub).trans
    ((congrArg (fun moved => (map.apply point.2).apply (S.restrict point.1 sub, moved)) (Russell.generic_restrict sub)).trans
      (congrArg (fun (cube : Cube S V e) => cube.apply (S.restrict point.1 sub, genericCube e)) (map.natural point.2 sub)))

def transpose {S P V : Context.{u}} (whole : Map (Product S P) V) : Map P (maps S V) where
  apply parameter := (atProbe parameter).thenMap whole
  natural parameter sub := Map.equal_of_apply_eq fun input =>
    congrArg whole.apply (Prod.ext rfl (congrArg (fun move => move.apply input.2) (nameMap_restrict parameter sub).symm))

theorem evaluate_transpose {S P V : Context.{u}} (whole : Map (Product S P) V) :
    evaluate (transpose whole) = whole :=
  Map.equal_of_apply_eq fun pair => congrArg whole.apply (Prod.ext rfl (nameMap_generic pair.2))

theorem transpose_evaluate {S P V : Context.{u}} (map : Map P (maps S V)) :
    transpose (evaluate map) = map := by
  apply Map.equal_of_apply_eq
  intro d parameter
  apply Map.equal_of_apply_eq
  rintro e ⟨site, tick⟩
  induction tick using Quot.inductionOn with
  | _ tick =>
    exact (congrArg (fun (cube : Cube S V e) => cube.apply (site, genericCube e)) (map.natural parameter tick)).symm.trans
      (congrArg (fun time => (map.apply parameter).apply (site, Quot.mk _ time)) (cube_right_identity tick))

variable {X Y E A : Context.{u}} (boundary : Map X Y) (over : Map E A)

abbrev Requests := (postcompose X over).pullback (precompose boundary A)

/-- The exponential corner with both the whole result-base map and
    the prescribed old map allowed to vary in the parameter. -/
def corner : Map (maps Y E) (Requests boundary over) where
  apply cube := ⟨((postcompose Y over).apply cube, (precompose boundary E).apply cube), rfl⟩
  natural _ _ := Subtype.ext rfl

private def full : Map (Requests boundary over) (maps Y A) := ⟨fun request => request.val.1, fun _ _ => rfl⟩
private def retained : Map (Requests boundary over) (maps X E) := ⟨fun request => request.val.2, fun _ _ => rfl⟩

private theorem union_ext {S T : Context.{u}} (parameter : Map S T) {V : Context.{u}}
    {first next : Map (Union boundary parameter) V}
    (left : (fromX boundary parameter).thenMap first = (fromX boundary parameter).thenMap next)
    (right : (fromK boundary parameter).thenMap first = (fromK boundary parameter).thenMap next) : first = next := by
  apply Map.equal_of_apply_eq
  intro d point
  rcases point.property with ⟨x, firstRead⟩ | ⟨y, nextRead⟩
  · let site := (x, point.val.2)
    have read : point = (fromX boundary parameter).apply site := Subtype.ext (Prod.ext firstRead.symm rfl)
    exact (congrArg first.apply read).trans ((congrArg (fun map => map.apply site) left).trans (congrArg next.apply read.symm))
  · let site := (point.val.1, y)
    have read : point = (fromK boundary parameter).apply site := Subtype.ext (Prod.ext rfl nextRead.symm)
    exact (congrArg first.apply read).trans ((congrArg (fun map => map.apply site) right).trans (congrArg next.apply read.symm))

/-- A lifting problem for the variable-base corner is exactly a
    lifting problem on the literal parameter pushout product. -/
theorem lift_corner {S T : Context.{u}} (parameter : Map S T) (mono : Mono boundary) (paramMono : Mono parameter)
    (lift : LiftsAlong (inclusion boundary parameter) over) : LiftsAlong parameter (corner boundary over) := by
  intro walls goal commutes
  let old := evaluate (goal.thenMap (retained boundary over))
  let onParam := evaluate walls
  let base := evaluate (goal.thenMap (full boundary over))
  have agreement : (tensor (Map.identityMap X) parameter).thenMap old =
      (tensor boundary (Map.identityMap S)).thenMap onParam := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun f => (f.apply point.2).val.2.apply (point.1, genericCube d)) commutes).symm
  let assigned := glue boundary parameter old onParam agreement mono paramMono
  have fitLeft : old.thenMap over = (tensor boundary (Map.identityMap T)).thenMap base := by
    apply Map.equal_of_apply_eq
    intro d point
    exact congrArg (fun f => f.apply (point.1, genericCube d)) (goal.apply point.2).property
  have fitRight : onParam.thenMap over = (tensor (Map.identityMap Y) parameter).thenMap base := by
    apply Map.equal_of_apply_eq
    intro d point
    exact congrArg (fun f => (f.apply point.2).val.1.apply (point.1, genericCube d)) commutes
  have fit : assigned.thenMap over = (inclusion boundary parameter).thenMap base := by
    apply union_ext boundary parameter
    · exact (congrArg (fun f => f.thenMap over) (glue_left boundary parameter old onParam agreement mono paramMono)).trans fitLeft
    · exact (congrArg (fun f => f.thenMap over) (glue_right boundary parameter old onParam agreement mono paramMono)).trans fitRight
  obtain ⟨complete, onUnion, onBase⟩ := lift assigned base fit
  have onOld : (tensor boundary (Map.identityMap T)).thenMap complete = old :=
    (congrArg (fromX boundary parameter).thenMap onUnion).trans (glue_left boundary parameter old onParam agreement mono paramMono)
  have alongParam : (tensor (Map.identityMap Y) parameter).thenMap complete = onParam :=
    (congrArg (fromK boundary parameter).thenMap onUnion).trans (glue_right boundary parameter old onParam agreement mono paramMono)
  refine ⟨transpose complete, ?_, ?_⟩
  · have natural : parameter.thenMap (transpose complete) = transpose ((tensor (Map.identityMap Y) parameter).thenMap complete) := by
      apply Map.equal_of_apply_eq
      intro d point
      apply Map.equal_of_apply_eq
      intro e input
      exact congrArg (fun q => complete.apply (input.1, q))
        (congrArg (fun f => f.apply input.2) (nameMap_natural parameter point)).symm
    exact natural.trans ((congrArg transpose alongParam).trans (transpose_evaluate walls))
  · apply Map.equal_of_apply_eq
    intro d point
    apply Subtype.ext
    exact Prod.ext (congrArg (fun f => f.apply point) ((congrArg transpose onBase).trans (transpose_evaluate (goal.thenMap (full boundary over)))))
      (congrArg (fun f => f.apply point) ((congrArg transpose onOld).trans (transpose_evaluate (goal.thenMap (retained boundary over)))))

open SignatureNativePrefixSliceTestHomotopies (Laws)

theorem test_lifts {test : Tests.{u}} (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (mono : Mono boundary) (weak : test.weak boundary) (fibrant : test.relative over) : LiftsMonos (corner boundary over) :=
  fun parameter paramMono => lift_corner boundary over parameter mono paramMono
    ((lifting.relative_iff _).mp fibrant (inclusion boundary parameter) (inclusionMono boundary parameter)
      (cartesian boundary parameter mono paramMono (.inl weak)))

def contract {test : Tests.{u}} {P : Context.{u}} (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (mono : Mono boundary) (weak : test.weak boundary) (fibrant : test.relative over)
    (request : Map P (Requests boundary over)) : ContractedFibres ((corner boundary over).pullbackProjection request) :=
  contractedOfLifts _ (pullback_lifts _ request (test_lifts boundary over lifting cartesian mono weak fibrant))

end
end NatCubical.Glue.Sections.SignatureNativeVariableBaseAttachmentLifting
