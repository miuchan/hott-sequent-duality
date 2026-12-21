import CubicalSignatureNativePrefixCartesianPullbacks
import CubicalSignatureNativePrefixExternalPiPathRequests

namespace NatCubical.Glue.Sections.SignatureNativePrefixExternalPiMatching

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixExternalEndpointArguments (Frame opened)
open SignatureNativePrefixExternalEndpointArguments.Native (openedFrame lower upper cartesian lowerMotions readOpenedMorphism)
open SignatureNativePrefixExternalBindings (externalProjection)
open SignatureNativePrefixShapePullbacks (compatibility_pullback)
open SignatureNativePrefixExternalPiPathProbes (section_probe_eq)
open SignatureNativePrefixExternalPiMotions.Native (Arg Body Compact encode)
open SignatureNativePrefixExternalPiPathNames.Native (changed_at changed_probe)
open SignatureNativePrefixExternalPiPathRequests (evalMap evaluate_probe)
open SmallDisplayedProducts (decodeMap encodeMap_decodeMap decodeMap_encodeMap)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open DependentProduct (displayed Section evaluate_at evaluate_eq)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {B : Context.{u}} (old : Prefix B) {scope : Scope.{u}}

/-- For Π matching only the native frame and its actual cone support
are needed from a caller. -/
structure SupportedFrame (scope : Scope.{u}) where
  frame : Frame old.paths scope
  supported : old.Supported frame.input

namespace SupportedFrame

variable {old} (site : SupportedFrame old scope)

instance : Coe (SupportedFrame old scope) (Frame old.paths scope) := ⟨SupportedFrame.frame⟩

abbrev input := site.frame.input

def openedSupport (domain : Fibrant.{u+1,u} scope.base) : old.Supported (openedFrame site.frame domain).input :=
  fun a b fib => compatibility_pullback (old.pullback a b fib).1.cone site.frame.parameter (externalProjection domain)
    (site.supported a b fib) (old.generated_supported (.fixed domain.family.total) a b fib)
    (old.generated_supported (.fixed scope.base) a b fib)

end SupportedFrame

section Supported

variable (site : SupportedFrame old scope) (domain : Fibrant.{u+1,u} scope.base)
  (body : Endpoint (openedFrame site.frame domain).input) (bodySupport : EndpointSupport old body)
  {X Y Z : old.models.Obj} (a : old.models.Hom X Z) (b : old.models.Hom Y Z) (fib : old.Fibration b)

private abbrev cone := (old.pullback a b fib).1.cone
private abbrev A := (cone old a b fib).apex
private abbrev original := Compact site.frame domain body
private abbrev Base (W : old.models.Obj) := site.input.space W
private abbrev Raw (W : old.models.Obj) := displayed (Arg site.frame domain W).projection (Body site.frame domain body W).projection
private abbrev Lo {U W : old.models.Obj} (g : old.models.Hom U W) := (lower site.frame domain).change g
private abbrev Hi {U W : old.models.Obj} (g : old.models.Hom U W) := (upper site.frame domain body).change g
private abbrev Pi {U W : old.models.Obj} (g : old.models.Hom U W) := (original old site domain body).change g

private abbrev arity : old.Supported site.input := site.supported
private abbrev argumentSupport : EndpointSupport old (lower site.frame domain) := SignatureNativePrefixCartesianPullbacks.support old (lower site.frame domain)
  (cartesian site.frame domain) (arity old site)

private abbrev upperSupport : EndpointSupport old
    (SignatureNativePrefixSigmaEndpoints.upperEndpoint (lower site.frame domain) (upper site.frame domain body) (lowerMotions site.frame domain)) :=
  reindexSupport (readOpenedMorphism site.frame domain) body (argumentSupport old site domain)
    (site.openedSupport domain) bodySupport

private abbrev Pair := (Pi old site domain body b).value.pullback (Pi old site domain body a).value
private abbrev left := (Pi old site domain body b).value.pullbackProjection (Pi old site domain body a).value
private abbrev right := (Pi old site domain body b).value.pullbackForget (Pi old site domain body a).value

private theorem base_square :
    ((left old site domain body a b).thenMap ((original old site domain body).family X).family.projection).thenMap (site.input.change a) =
    ((right old site domain body a b).thenMap ((original old site domain body).family Y).family.projection).thenMap (site.input.change b) :=
  Map.equal_of_apply_eq fun point => (((Pi old site domain body a).over point.val.1).symm.trans
    (congrArg Sigma.fst point.property.symm)).trans ((Pi old site domain body b).over point.val.2)

private abbrev parameter := (arity old site a b fib).lift
  ((left old site domain body a b).thenMap ((original old site domain body).family X).family.projection)
  ((right old site domain body a b).thenMap ((original old site domain body).family Y).family.projection)
  (base_square old site domain body a b)

private theorem parameter_left {d : Nat} (point : (Pair old site domain body a b).At d) :
    (site.input.change (cone old a b fib).left).apply ((parameter old site domain body a b fib).apply point) = point.val.1.1 :=
  congrArg (fun map => map.apply point) ((arity old site a b fib).lift_left _ _ (base_square old site domain body a b))

private theorem parameter_right {d : Nat} (point : (Pair old site domain body a b).At d) :
    (site.input.change (cone old a b fib).right).apply ((parameter old site domain body a b fib).apply point) = point.val.2.1 :=
  congrArg (fun map => map.apply point) ((arity old site a b fib).lift_right _ _ (base_square old site domain body a b))

private abbrev Arguments := (Arg site.frame domain (A old a b fib)).projection.pullback (parameter old site domain body a b fib)
private abbrev pairAt : Map (Arguments old site domain body a b fib) (Pair old site domain body a b) :=
  (Arg site.frame domain (A old a b fib)).projection.pullbackProjection (parameter old site domain body a b fib)
private abbrev argument : Map (Arguments old site domain body a b fib) (Arg site.frame domain (A old a b fib)).total where
  apply point := point.val.2
  natural _ _ := rfl

private abbrev leftTable := ((pairAt old site domain body a b fib).thenMap (left old site domain body a b)).thenMap (encode site.frame domain body X)
private abbrev rightTable := ((pairAt old site domain body a b fib).thenMap (right old site domain body a b)).thenMap (encode site.frame domain body Y)
private abbrev leftArg := (argument old site domain body a b fib).thenMap (Lo old site domain (cone old a b fib).left).value
private abbrev rightArg := (argument old site domain body a b fib).thenMap (Lo old site domain (cone old a b fib).right).value

private theorem left_fits {d : Nat} (point : (Arguments old site domain body a b fib).At d) :
    (Arg site.frame domain X).projection.apply ((leftArg old site domain body a b fib).apply point) =
      ((leftTable old site domain body a b fib).apply point).1 :=
  ((Lo old site domain (cone old a b fib).left).over point.val.2).trans
    ((congrArg (site.input.change (cone old a b fib).left).apply point.property).trans (parameter_left old site domain body a b fib point.val.1))

private theorem right_fits {d : Nat} (point : (Arguments old site domain body a b fib).At d) :
    (Arg site.frame domain Y).projection.apply ((rightArg old site domain body a b fib).apply point) =
      ((rightTable old site domain body a b fib).apply point).1 :=
  ((Lo old site domain (cone old a b fib).right).over point.val.2).trans
    ((congrArg (site.input.change (cone old a b fib).right).apply point.property).trans (parameter_right old site domain body a b fib point.val.1))

private abbrev readLeft := evalMap (leftTable old site domain body a b fib) (leftArg old site domain body a b fib)
  (left_fits old site domain body a b fib)
private abbrev readRight := evalMap (rightTable old site domain body a b fib) (rightArg old site domain body a b fib)
  (right_fits old site domain body a b fib)

private theorem evaluations_agree :
    (readLeft old site domain body a b fib).thenMap (Hi old site domain body a).value =
      (readRight old site domain body a b fib).thenMap (Hi old site domain body b).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let first := point.val.1.val.1
  let next := point.val.1.val.2
  let l := (leftArg old site domain body a b fib).apply point
  let r := (rightArg old site domain body a b fib).apply point
  let atLeft := (left_fits old site domain body a b fib point).trans ((Base old site X).identity first.1).symm
  let atRight := (right_fits old site domain body a b fib point).trans ((Base old site Y).identity next.1).symm
  have sameArg : (Lo old site domain a).value.apply l = (Lo old site domain b).value.apply r :=
    congrArg (fun map => map.apply point.val.2) (argumentSupport old site domain a b fib).square
  have sameTable := congrArg (encode site.frame domain body Z).apply point.val.1.property.symm
  have fitLeft : (Arg site.frame domain Z).projection.apply ((Lo old site domain a).value.apply l) =
      ((encode site.frame domain body Z).apply ((Pi old site domain body a).value.apply first)).1 :=
    ((Lo old site domain a).over l).trans (congrArg (site.input.change a).apply (left_fits old site domain body a b fib point))
  have fitRight : (Arg site.frame domain Z).projection.apply ((Lo old site domain b).value.apply r) =
      ((encode site.frame domain body Z).apply ((Pi old site domain body b).value.apply next)).1 :=
    ((Lo old site domain b).over r).trans (congrArg (site.input.change b).apply (right_fits old site domain body a b fib point))
  exact (changed_probe site.frame domain body a first CubeSub.identity l atLeft).symm.trans
    ((evaluate_eq sameTable sameArg fitLeft fitRight).trans (changed_probe site.frame domain body b next CubeSub.identity r atRight))

private abbrev jointBody := (upperSupport old site domain body bodySupport a b fib).lift
  (readLeft old site domain body a b fib) (readRight old site domain body a b fib)
  (evaluations_agree old site domain body a b fib)

private theorem joint_left {d : Nat} (point : (Arguments old site domain body a b fib).At d) :
    (Hi old site domain body (cone old a b fib).left).value.apply ((jointBody old site domain body bodySupport a b fib).apply point) =
      (readLeft old site domain body a b fib).apply point :=
  congrArg (fun map => map.apply point) ((upperSupport old site domain body bodySupport a b fib).lift_left _ _ _)

private theorem joint_right {d : Nat} (point : (Arguments old site domain body a b fib).At d) :
    (Hi old site domain body (cone old a b fib).right).value.apply ((jointBody old site domain body bodySupport a b fib).apply point) =
      (readRight old site domain body a b fib).apply point :=
  congrArg (fun map => map.apply point) ((upperSupport old site domain body bodySupport a b fib).lift_right _ _ _)

private theorem joint_argument {d : Nat} (point : (Arguments old site domain body a b fib).At d) :
    (Body site.frame domain body (A old a b fib)).projection.apply ((jointBody old site domain body bodySupport a b fib).apply point) = point.val.2 := by
  let value := (jointBody old site domain body bodySupport a b fib).apply point
  apply (argumentSupport old site domain a b fib).ext_at
  · exact ((Hi old site domain body (cone old a b fib).left).over value).symm.trans
      ((congrArg (Body site.frame domain body X).projection.apply (joint_left old site domain body bodySupport a b fib point)).trans
        (evaluate_at _ _ (left_fits old site domain body a b fib point)))
  · exact ((Hi old site domain body (cone old a b fib).right).over value).symm.trans
      ((congrArg (Body site.frame domain body Y).projection.apply (joint_right old site domain body bodySupport a b fib point)).trans
        (evaluate_at _ _ (right_fits old site domain body a b fib point)))

private def probe {d e : Nat} (point : (Pair old site domain body a b).At d) (sub : CubeSub d e)
    (arg : (Arg site.frame domain (A old a b fib)).total.At e)
    (fits : (Arg site.frame domain (A old a b fib)).projection.apply arg =
      (Base old site (A old a b fib)).restrict ((parameter old site domain body a b fib).apply point) sub) :
    (Arguments old site domain body a b fib).At e :=
  ⟨((Pair old site domain body a b).restrict point sub, arg), fits.trans ((parameter old site domain body a b fib).natural point sub)⟩

private def table {d : Nat} (point : (Pair old site domain body a b).At d) :
    Section (Arg site.frame domain (A old a b fib)).projection (Body site.frame domain body (A old a b fib)).projection
      ((parameter old site domain body a b fib).apply point) where
  apply sub arg fits := (jointBody old site domain body bodySupport a b fib).apply (probe old site domain body a b fib point sub arg fits)
  atArgument sub arg fits := joint_argument old site domain body bodySupport a b fib (probe old site domain body a b fib point sub arg fits)
  natural sub arg fits next _after :=
    ((jointBody old site domain body bodySupport a b fib).natural (probe old site domain body a b fib point sub arg fits) next).trans
      (congrArg (jointBody old site domain body bodySupport a b fib).apply
        (Subtype.ext (Prod.ext ((Pair old site domain body a b).compose point sub next) rfl)))
  congruent same _arg _fits _after := congrArg (jointBody old site domain body bodySupport a b fib).apply
    (Subtype.ext (Prod.ext ((Pair old site domain body a b).congruent point same) rfl))

private def raw : Map (Pair old site domain body a b) (Raw old site domain body (A old a b fib)).total where
  apply point := ⟨(parameter old site domain body a b fib).apply point, table old site domain body bodySupport a b fib point⟩
  natural point sub := by
    apply Sigma.ext ((parameter old site domain body a b fib).natural point sub)
    apply Section.dependent_ext ((parameter old site domain body a b fib).natural point sub)
    intro e next arg atFirst atNext
    exact congrArg (jointBody old site domain body bodySupport a b fib).apply
      (Subtype.ext (Prod.ext ((Pair old site domain body a b).compose point sub next).symm rfl))

private def assemble : Map (Pair old site domain body a b) ((original old site domain body).family (A old a b fib)).family.total :=
  (raw old site domain body bodySupport a b fib).thenMap (decodeMap (Arg site.frame domain (A old a b fib)) (Body site.frame domain body (A old a b fib)))

private theorem assemble_encode {d : Nat} (point : (Pair old site domain body a b).At d) :
    (encode site.frame domain body (A old a b fib)).apply ((assemble old site domain body bodySupport a b fib).apply point) =
      (raw old site domain body bodySupport a b fib).apply point :=
  encodeMap_decodeMap _ _ _

private theorem assemble_leg {W : old.models.Obj} (g : old.models.Hom (A old a b fib) W)
    (target : Map (Pair old site domain body a b) ((original old site domain body).family W).family.total)
    (base_read : ∀ {d} (point : (Pair old site domain body a b).At d),
      (site.input.change g).apply ((parameter old site domain body a b fib).apply point) = (target.apply point).1)
    (body_read : ∀ {d} (point : (Arguments old site domain body a b fib).At d),
      (Hi old site domain body g).value.apply ((jointBody old site domain body bodySupport a b fib).apply point) =
        DependentProduct.evaluate ((target.thenMap (encode site.frame domain body W)).apply point.val.1)
          ((Lo old site domain g).value.apply point.val.2)
          (((Lo old site domain g).over point.val.2).trans
            ((congrArg (site.input.change g).apply point.property).trans (base_read point.val.1)))) :
    (assemble old site domain body bodySupport a b fib).thenMap (Pi old site domain body g).value = target := by
  apply Map.equal_of_apply_eq
  intro d point
  let value := (assemble old site domain body bodySupport a b fib).apply point
  let moved := (Pi old site domain body g).value.apply value
  let read := encode site.frame domain body W
  let write := decodeMap (Arg site.frame domain W) (Body site.frame domain body W)
  have encoded : read.apply moved = read.apply (target.apply point) := by
    have base : (read.apply moved).1 = (read.apply (target.apply point)).1 := base_read point
    apply Sigma.ext base
    apply Section.dependent_ext base
    intro e sub arg firstFit nextFit
    let down := Lo old site domain g
    let pull := cartesian site.frame domain g
    let before := SignatureNativePrefixPiEndpoints.argument down pull value.1 sub arg firstFit
    let beforeFit := SignatureNativePrefixPiEndpoints.argument_at down pull value.1 sub arg firstFit
    let afterFit := changed_at site.frame domain body g value sub before beforeFit
    let slot := probe old site domain body a b fib point sub before beforeFit
    have back := SignatureNativePrefixPiEndpoints.argument_reads down pull value.1 sub arg firstFit
    have localTable : (target.thenMap read).apply slot.val.1 = (Raw old site domain body W).total.restrict (read.apply (target.apply point)) sub :=
      ((target.thenMap read).natural point sub).symm
    have probe_read : (Hi old site domain body g).value.apply ((jointBody old site domain body bodySupport a b fib).apply slot) =
        (read.apply (target.apply point)).2.apply sub arg nextFit :=
      (body_read slot).trans ((evaluate_eq localTable back _ nextFit).trans (evaluate_probe _ _ _ _))
    exact ((read.apply moved).2.apply_arg_eq sub back.symm firstFit afterFit).trans
      ((changed_probe site.frame domain body g value sub before beforeFit).trans
        ((congrArg (Hi old site domain body g).value.apply
          (section_probe_eq (assemble_encode old site domain body bodySupport a b fib point) sub before beforeFit beforeFit)).trans probe_read))
  exact (decodeMap_encodeMap _ _ moved).symm.trans
    ((congrArg write.apply encoded).trans (decodeMap_encodeMap _ _ _))

private theorem square :
    (Pi old site domain body (cone old a b fib).left).value.thenMap (Pi old site domain body a).value =
      (Pi old site domain body (cone old a b fib).right).value.thenMap (Pi old site domain body b).value :=
  ((original old site domain body).map_comp _ _).symm.trans
    ((congrArg (fun g => ((original old site domain body).change g).value) (cone old a b fib).square).trans
      ((original old site domain body).map_comp _ _))

include bodySupport in

private theorem jointly_monic {d : Nat} {first next : ((original old site domain body).family (A old a b fib)).family.total.At d}
    (l : (Pi old site domain body (cone old a b fib).left).value.apply first =
      (Pi old site domain body (cone old a b fib).left).value.apply next)
    (r : (Pi old site domain body (cone old a b fib).right).value.apply first =
      (Pi old site domain body (cone old a b fib).right).value.apply next) : first = next := by
  let read := encode site.frame domain body (A old a b fib)
  let write := decodeMap (Arg site.frame domain (A old a b fib)) (Body site.frame domain body (A old a b fib))
  have encoded : read.apply first = read.apply next := by
    have bases : (read.apply first).1 = (read.apply next).1 :=
      (arity old site a b fib).ext_at (congrArg Sigma.fst l) (congrArg Sigma.fst r)
    apply Sigma.ext bases
    apply Section.dependent_ext bases
    intro e sub arg atFirst atNext
    apply (upperSupport old site domain body bodySupport a b fib).ext_at
    · let g := (cone old a b fib).left
      exact (changed_probe site.frame domain body g first sub arg atFirst).symm.trans
        ((section_probe_eq (congrArg (encode site.frame domain body X).apply l) sub ((Lo old site domain g).value.apply arg)
          (changed_at site.frame domain body g first sub arg atFirst) (changed_at site.frame domain body g next sub arg atNext)).trans
          (changed_probe site.frame domain body g next sub arg atNext))
    · let g := (cone old a b fib).right
      exact (changed_probe site.frame domain body g first sub arg atFirst).symm.trans
        ((section_probe_eq (congrArg (encode site.frame domain body Y).apply r) sub ((Lo old site domain g).value.apply arg)
          (changed_at site.frame domain body g first sub arg atFirst) (changed_at site.frame domain body g next sub arg atNext)).trans
          (changed_probe site.frame domain body g next sub arg atNext))
  exact (decodeMap_encodeMap _ _ first).symm.trans
    ((congrArg write.apply encoded).trans (decodeMap_encodeMap _ _ next))

/-- The actual dependent product preserves the chosen earlier matching
    pullbacks. A compatible pair of sections is joined at each external
    argument using the recursive body's matching operation. -/
def supportWith : EndpointSupport old (original old site domain body) := fun a b fib => by
  let chosen := assemble old site domain body bodySupport a b fib
  have keepLeft := assemble_leg old site domain body bodySupport a b fib (cone old a b fib).left
    (left old site domain body a b) (parameter_left old site domain body a b fib) (joint_left old site domain body bodySupport a b fib)
  have keepRight := assemble_leg old site domain body bodySupport a b fib (cone old a b fib).right
    (right old site domain body a b) (parameter_right old site domain body a b fib) (joint_right old site domain body bodySupport a b fib)
  refine ⟨square old site domain body a b fib, chosen, keepLeft, keepRight, ?_⟩
  intro d point
  let leftLeg := (Pi old site domain body (cone old a b fib).left).value
  let rightLeg := (Pi old site domain body (cone old a b fib).right).value
  let pairValue : (Pair old site domain body a b).At d :=
    ⟨(leftLeg.apply point, rightLeg.apply point), (congrArg (fun map => map.apply point) (square old site domain body a b fib)).symm⟩
  apply jointly_monic old site domain body bodySupport a b fib
  · exact congrArg (fun map => map.apply pairValue) keepLeft
  · exact congrArg (fun map => map.apply pairValue) keepRight

end Supported

/-- The original generated lexical caller supplies the ordinary Π
matching certificate through the same native supported construction. -/
def support (site : Site old.paths scope) (domain : Fibrant.{u+1,u} scope.base)
    (body : Endpoint (opened site domain).input) (bodySupport : EndpointSupport old body) :
    EndpointSupport old (Compact (Frame.ofSite site) domain body) :=
  supportWith old ⟨Frame.ofSite site, old.generated_supported site.generated⟩ domain body bodySupport

end
end NatCubical.Glue.Sections.SignatureNativePrefixExternalPiMatching
