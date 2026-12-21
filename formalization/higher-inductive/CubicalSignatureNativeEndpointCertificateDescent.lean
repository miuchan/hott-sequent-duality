import CubicalSignatureNativeComputedEndpointIdentityReads
import CubicalSignatureNativeLocalizedDecodedPoint

namespace NatCubical.Glue.Sections.SignatureNativeEndpointCertificateDescent

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixEndpointPathNames (Naming Request)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativePrefixEvaluatedFibreLifts (Cartesian)
open SignatureNativePrefixDecodedMemberSites (includeTotal includeCartesian)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {A R : Shape P.paths}
  (q : Morphism R A) {E : Endpoint A} (motion : Motions E) {F : Endpoint R} (upMotion : Motions F)

/-- An exact endpoint chart compares literal Cartesian families and the
    whole model trajectory. Its source is the actual upstairs result. -/
structure Comparison where
  read : Morphism (total F upMotion) (total E motion)
  cartesian : Cartesian (projection F upMotion) (projection E motion) q read

namespace Comparison

def reindexed : Comparison q motion (reindexMotions E q motion) :=
  ⟨includeTotal E motion q, includeCartesian E motion q⟩

variable {q motion upMotion} (chart : Comparison q motion upMotion)

private theorem over (X : P.models.Obj) {d : Nat} (p : (F.family X).family.total.At d) :
    (E.family X).family.projection.apply ((chart.read.map X).apply p) =
      (q.map X).apply ((F.family X).family.projection.apply p) :=
  congrArg (fun move => (move.map X).apply p) chart.cartesian.square

private theorem change_reads {X Y : P.models.Obj} (f : P.models.Hom X Y) {d : Nat}
    (point : (F.family X).family.total.At d) :
    (chart.read.map Y).apply ((F.change f).value.apply point) =
      (E.change f).value.apply ((chart.read.map X).apply point) :=
  (congrArg (fun map => map.apply point) (chart.read.natural f)).symm

private theorem motion_reads {X Y : P.models.Obj} (f : P.models.Hom X Y) {d : Nat}
    (point : (F.family (P.paths f).apex).family.total.At d) :
    (chart.read.map Y).apply ((upMotion.value f).apply point) =
      (motion.value f).apply ((chart.read.map (P.paths f).apex).apply point) :=
  (congrArg (fun map => map.apply point) (chart.read.preserves f)).symm

private def raise {T : Context.{u}} (X : P.models.Obj) (base : Map T (R.space X))
    (value : Map T (E.family X).family.total)
    (fits : value.thenMap (E.family X).family.projection = base.thenMap (q.map X)) :
    Map T (F.family X).family.total :=
  liftMap (chart.cartesian.lifts X) base value (fun point => congrArg (fun map => map.apply point) fits)

private theorem raise_base {T : Context.{u}} (X : P.models.Obj) (base : Map T (R.space X))
    (value : Map T (E.family X).family.total)
    (fits : value.thenMap (E.family X).family.projection = base.thenMap (q.map X)) {d : Nat} (point : T.At d) :
    (F.family X).family.projection.apply ((chart.raise X base value fits).apply point) = base.apply point :=
  (chart.cartesian.lifts X).lift_parameter _ _ (congrArg (fun map => map.apply point) fits)

private theorem raise_reads {T : Context.{u}} (X : P.models.Obj) (base : Map T (R.space X))
    (value : Map T (E.family X).family.total)
    (fits : value.thenMap (E.family X).family.projection = base.thenMap (q.map X)) {d : Nat} (point : T.At d) :
    (chart.read.map X).apply ((chart.raise X base value fits).apply point) = value.apply point :=
  (chart.cartesian.lifts X).lift_value _ _ (congrArg (fun map => map.apply point) fits)

private def pathMap (X : P.models.Obj) :
    FamilyMap (applyPaths (F.family X).family.projection) (applyPaths (E.family X).family.projection)
      (applyPaths (q.map X)) :=
  ⟨applyPaths (chart.read.map X), chart.over X⟩

private def pathLift (X : P.models.Obj) : (chart.pathMap X).Lift where
  lift := (chart.cartesian.lifts X).lift
  lift_parameter := (chart.cartesian.lifts X).lift_parameter
  lift_value := (chart.cartesian.lifts X).lift_value
  ext := (chart.cartesian.lifts X).ext

private def raisePath {T : Context.{u}} (X : P.models.Obj) (base : Map T (paths (R.space X)))
    (value : Map T (paths (E.family X).family.total))
    (fits : value.thenMap (applyPaths (E.family X).family.projection) = base.thenMap (applyPaths (q.map X))) :
    Map T (paths (F.family X).family.total) :=
  liftMap (chart.pathLift X) base value (fun point => congrArg (fun map => map.apply point) fits)

private theorem raisePath_base {T : Context.{u}} (X : P.models.Obj) (base : Map T (paths (R.space X)))
    (value : Map T (paths (E.family X).family.total))
    (fits : value.thenMap (applyPaths (E.family X).family.projection) = base.thenMap (applyPaths (q.map X)))
    {d : Nat} (point : T.At d) :
    (F.family X).family.projection.apply ((chart.raisePath X base value fits).apply point) = base.apply point :=
  (chart.pathLift X).lift_parameter _ _ (congrArg (fun map => map.apply point) fits)

private theorem raisePath_reads {T : Context.{u}} (X : P.models.Obj) (base : Map T (paths (R.space X)))
    (value : Map T (paths (E.family X).family.total))
    (fits : value.thenMap (applyPaths (E.family X).family.projection) = base.thenMap (applyPaths (q.map X)))
    {d : Nat} (point : T.At d) :
    (chart.read.map X).apply ((chart.raisePath X base value fits).apply point) = value.apply point :=
  (chart.pathLift X).lift_value _ _ (congrArg (fun map => map.apply point) fits)

variable (resolution : Resolution A)

section Reflect

variable {lifted : Endpoint resolution.arity} {moveUp : Motions lifted}
  (comparison : Comparison resolution.toArgument motion moveUp)

private abbrev centre (X : P.models.Obj) := (resolution.uniform X).contractedFibres.centre

private theorem centre_reads (X : P.models.Obj) {d : Nat} (point : (A.space X).At d) :
    (resolution.toArgument.map X).apply ((centre resolution X).apply point) = point :=
  (resolution.uniform X).contractedFibres.sectionAt point

section Naming

variable {X Y : P.models.Obj} (f : P.models.Hom X Y) {T : Context.{u}}
  (request : Request E f T)

private abbrev centreBase := request.base.thenMap (centre resolution (P.paths f).apex)
private abbrev capBase := (centreBase resolution f request).thenMap (resolution.arity.change (P.paths f).left)
private abbrev fullBase := (centreBase resolution f request).thenMap (resolution.arity.motion f)

private theorem capFits : request.cap.thenMap (E.family X).family.projection =
    (capBase resolution f request).thenMap (resolution.toArgument.map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  let p := (centreBase resolution f request).apply point
  exact (congrArg (fun map => map.apply point) request.cap_over).trans
    ((congrArg (A.change (P.paths f).left).apply
      (centre_reads resolution (P.paths f).apex (request.base.apply point))).symm.trans
      (congrArg (fun map => map.apply p) (resolution.toArgument.natural (P.paths f).left)))

private theorem fullFits : request.full.thenMap (applyPaths (E.family Y).family.projection) =
    (fullBase resolution f request).thenMap (applyPaths (resolution.toArgument.map Y)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let p := (centreBase resolution f request).apply point
  exact (congrArg (fun map => map.apply point) request.full_over).trans
    ((congrArg (A.motion f).apply (centre_reads resolution (P.paths f).apex (request.base.apply point))).symm.trans
      (congrArg (fun map => map.apply p) (resolution.toArgument.preserves f)))

private abbrev raisedCap := comparison.raise X (capBase resolution f request) request.cap (capFits resolution f request)
private abbrev raisedFull := comparison.raisePath Y (fullBase resolution f request) request.full (fullFits resolution f request)

private def raisedRequest : Request lifted f T where
  base := centreBase resolution f request
  cap := raisedCap resolution comparison f request
  full := raisedFull resolution comparison f request
  cap_over := Map.equal_of_apply_eq (comparison.raise_base X _ _ _)
  full_over := Map.equal_of_apply_eq (comparison.raisePath_base Y _ _ _)
  starts := by
    apply Map.equal_of_apply_eq
    intro d point
    let cap := (raisedCap resolution comparison f request).apply point
    let full := (raisedFull resolution comparison f request).apply point
    apply (comparison.cartesian.lifts Y).ext
    · exact (((lifted.family Y).family.projection.natural full (CubeSub.close false)).symm.trans
        ((congrArg (BrownMappingPaths.endpoint (resolution.arity.space Y) false).apply
          (comparison.raisePath_base Y _ _ _ point)).trans
          (congrArg (fun map => map.apply ((centreBase resolution f request).apply point))
            (resolution.arity.motion_lower f)))).trans
        (((lifted.change f).over cap).trans (congrArg (resolution.arity.change f).apply
          (comparison.raise_base X _ _ _ point))).symm
    · exact ((comparison.read.map Y).natural full (CubeSub.close false)).symm.trans
        ((congrArg (BrownMappingPaths.endpoint (E.family Y).family.total false).apply
          (comparison.raisePath_reads Y _ _ (fullFits resolution f request) point)).trans
          ((congrArg (fun map => map.apply point) request.starts).trans
            ((congrArg (E.change f).value.apply (comparison.raise_reads X _ _ (capFits resolution f request) point)).symm.trans
              (comparison.change_reads f cap).symm)))

variable (named : Naming lifted moveUp)

private abbrev raisedValue := named.value f (raisedRequest resolution comparison f request)

private def value : Map T (E.family (P.paths f).apex).family.total :=
  (raisedValue resolution comparison f request named).thenMap (comparison.read.map (P.paths f).apex)

private theorem value_base : (value resolution comparison f request named).thenMap (E.family (P.paths f).apex).family.projection =
    request.base := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (comparison.over (P.paths f).apex ((raisedValue resolution comparison f request named).apply point)).trans
    ((congrArg (resolution.toArgument.map (P.paths f).apex).apply
      (congrArg (fun map => map.apply point) (named.atBase f (raisedRequest resolution comparison f request)))).trans
      (centre_reads resolution (P.paths f).apex (request.base.apply point)))

private theorem value_cap : (value resolution comparison f request named).thenMap (E.change (P.paths f).left).value = request.cap := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (comparison.change_reads (P.paths f).left ((raisedValue resolution comparison f request named).apply point)).symm.trans
    ((congrArg (comparison.read.map X).apply
      (congrArg (fun map => map.apply point) (named.atCap f (raisedRequest resolution comparison f request)))).trans
      (comparison.raise_reads X _ _ (capFits resolution f request) point))

private theorem value_full : (value resolution comparison f request named).thenMap (motion.value f) = request.full := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (comparison.motion_reads f ((raisedValue resolution comparison f request named).apply point)).symm.trans
    ((congrArg (comparison.read.map Y).apply
      (congrArg (fun map => map.apply point) (named.atFull f (raisedRequest resolution comparison f request)))).trans
      (comparison.raisePath_reads Y _ _ (fullFits resolution f request) point))

include comparison named in
private theorem unique_of_lift {d : Nat} {a b : (E.family (P.paths f).apex).family.total.At d}
    (bases : (E.family (P.paths f).apex).family.projection.apply a = (E.family (P.paths f).apex).family.projection.apply b)
    (cap : (E.change (P.paths f).left).value.apply a = (E.change (P.paths f).left).value.apply b)
    (full : (motion.value f).apply a = (motion.value f).apply b) : a = b := by
  let L := comparison.cartesian.lifts (P.paths f).apex
  let parameter := (centre resolution (P.paths f).apex).apply ((E.family (P.paths f).apex).family.projection.apply a)
  have leftFit := (centre_reads resolution (P.paths f).apex ((E.family (P.paths f).apex).family.projection.apply a)).symm
  have rightFit := bases.symm.trans leftFit
  let first := L.lift parameter a leftFit
  let next := L.lift parameter b rightFit
  have base : (lifted.family (P.paths f).apex).family.projection.apply first =
      (lifted.family (P.paths f).apex).family.projection.apply next :=
    (L.lift_parameter _ _ leftFit).trans (L.lift_parameter _ _ rightFit).symm
  have eqCap : (lifted.change (P.paths f).left).value.apply first = (lifted.change (P.paths f).left).value.apply next := by
    apply (comparison.cartesian.lifts X).ext
    · exact ((lifted.change (P.paths f).left).over first).trans
        ((congrArg (resolution.arity.change (P.paths f).left).apply base).trans
          ((lifted.change (P.paths f).left).over next).symm)
    · exact (comparison.change_reads (P.paths f).left first).trans
        ((congrArg (E.change (P.paths f).left).value.apply (L.lift_value _ _ leftFit)).trans
          (cap.trans ((congrArg (E.change (P.paths f).left).value.apply (L.lift_value _ _ rightFit)).symm.trans
            (comparison.change_reads (P.paths f).left next).symm)))
  have eqFull : (moveUp.value f).apply first = (moveUp.value f).apply next := by
    apply (comparison.cartesian.lifts Y).ext
    · exact (congrArg (fun map => map.apply first) (moveUp.projects f)).trans
        ((congrArg (resolution.arity.motion f).apply base).trans
          (congrArg (fun map => map.apply next) (moveUp.projects f)).symm)
    · exact (comparison.motion_reads f first).trans
        ((congrArg (motion.value f).apply (L.lift_value _ _ leftFit)).trans
          (full.trans ((congrArg (motion.value f).apply (L.lift_value _ _ rightFit)).symm.trans
            (comparison.motion_reads f next).symm)))
  exact (L.lift_value _ _ leftFit).symm.trans
    ((congrArg (comparison.read.map (P.paths f).apex).apply (named.ext f base eqCap eqFull)).trans (L.lift_value _ _ rightFit))

end Naming

/-- Lift the common base once at the actual path apex. Both sides and the
    entire trajectory follow by the Cartesian geometry, so naming and
    uniqueness reflect through the original resolution. -/
def reflectNaming (named : Naming lifted moveUp) : Naming E motion where
  value {_ _} f {_} request := value resolution comparison f request named
  atBase {_ _} f {_} request := value_base resolution comparison f request named
  atCap {_ _} f {_} request := value_cap resolution comparison f request named
  atFull {_ _} f {_} request := value_full resolution comparison f request named
  ext f := unique_of_lift resolution comparison f named

/-- A unique terminal output over each cube on the resolution gives a
    unique terminal output at the original caller's index. -/
def reflectTerminal (terminal : SingletonAlong (lifted.family P.terminal.obj).family.projection (Map.identityMap _)) :
    SingletonAlong (E.family P.terminal.obj).family.projection (Map.identityMap _) where
  chosen point := by
    let base := (centre resolution P.terminal.obj).apply point
    let lifted := terminal.chosen base
    exact ⟨(comparison.read.map P.terminal.obj).apply lifted.val,
      (comparison.over P.terminal.obj lifted.val).trans
        ((congrArg (resolution.toArgument.map P.terminal.obj).apply lifted.property).trans
          (centre_reads resolution P.terminal.obj point))⟩
  thin {_} point {first next} firstAt nextAt := by
    let base := (centre resolution P.terminal.obj).apply point
    let geometry := comparison.cartesian.lifts P.terminal.obj
    let same := centre_reads resolution P.terminal.obj point
    let firstFit := firstAt.trans same.symm
    let nextFit := nextAt.trans same.symm
    exact (geometry.lift_value _ _ firstFit).symm.trans
      ((congrArg (comparison.read.map P.terminal.obj).apply
        (terminal.thin base (geometry.lift_parameter _ _ firstFit) (geometry.lift_parameter _ _ nextFit))).trans
          (geometry.lift_value _ _ nextFit))

section Matching

variable {X Y Z : P.models.Obj} (a : P.models.Hom X Z) (b : P.models.Hom Y Z) (fib : P.Fibration b)
  (baseSupport : P.Supported A) (upstairs : EndpointSupport P lifted)

private abbrev cone := (P.pullback a b fib).1.cone
private abbrev matching := ((E.change b).value).pullback (E.change a).value
private abbrev left : Map (matching (E := E) a b) (E.family X).family.total :=
  (E.change b).value.pullbackProjection (E.change a).value
private abbrev right : Map (matching (E := E) a b) (E.family Y).family.total :=
  (E.change b).value.pullbackForget (E.change a).value

private theorem baseSquare :
    ((left a b).thenMap (E.family X).family.projection).thenMap (A.change a) =
      ((right a b).thenMap (E.family Y).family.projection).thenMap (A.change b) :=
  Map.equal_of_apply_eq fun point =>
    ((E.change a).over point.val.1).symm.trans
      ((congrArg (E.family Z).family.projection.apply point.property.symm).trans
        ((E.change b).over point.val.2))

private abbrev lowerBase := (baseSupport a b fib).lift ((left a b).thenMap (E.family X).family.projection)
  ((right a b).thenMap (E.family Y).family.projection) (baseSquare a b)
private abbrev upperBase := (lowerBase (E := E) a b fib baseSupport).thenMap (centre resolution (cone a b fib).apex)
private abbrev leftBase := (upperBase (E := E) resolution a b fib baseSupport).thenMap (resolution.arity.change (cone a b fib).left)
private abbrev rightBase := (upperBase (E := E) resolution a b fib baseSupport).thenMap (resolution.arity.change (cone a b fib).right)

private theorem leftFits : (left a b).thenMap (E.family X).family.projection =
    (leftBase (E := E) resolution a b fib baseSupport).thenMap (resolution.toArgument.map X) := by
  let leg := (cone a b fib).left
  have parameter := (baseSupport a b fib).lift_left ((left a b).thenMap (E.family X).family.projection)
    ((right a b).thenMap (E.family Y).family.projection) (baseSquare a b)
  apply Map.equal_of_apply_eq
  intro d point
  let r := (upperBase (E := E) resolution a b fib baseSupport).apply point
  exact (congrArg (fun map => map.apply point) parameter).symm.trans
    ((congrArg (A.change leg).apply (centre_reads resolution (cone a b fib).apex
      ((lowerBase (E := E) a b fib baseSupport).apply point))).symm.trans
        (congrArg (fun map => map.apply r) (resolution.toArgument.natural leg)))

private theorem rightFits : (right a b).thenMap (E.family Y).family.projection =
    (rightBase (E := E) resolution a b fib baseSupport).thenMap (resolution.toArgument.map Y) := by
  let leg := (cone a b fib).right
  have parameter := (baseSupport a b fib).lift_right ((left a b).thenMap (E.family X).family.projection)
    ((right a b).thenMap (E.family Y).family.projection) (baseSquare a b)
  apply Map.equal_of_apply_eq
  intro d point
  let r := (upperBase (E := E) resolution a b fib baseSupport).apply point
  exact (congrArg (fun map => map.apply point) parameter).symm.trans
    ((congrArg (A.change leg).apply (centre_reads resolution (cone a b fib).apex
      ((lowerBase (E := E) a b fib baseSupport).apply point))).symm.trans
        (congrArg (fun map => map.apply r) (resolution.toArgument.natural leg)))

private abbrev raisedLeft := comparison.raise X (leftBase (E := E) resolution a b fib baseSupport)
  (left a b) (leftFits resolution a b fib baseSupport)
private abbrev raisedRight := comparison.raise Y (rightBase (E := E) resolution a b fib baseSupport)
  (right a b) (rightFits resolution a b fib baseSupport)

private theorem raisedSquare :
    (raisedLeft resolution comparison a b fib baseSupport).thenMap (lifted.change a).value =
      (raisedRight resolution comparison a b fib baseSupport).thenMap (lifted.change b).value := by
  have base : (resolution.arity.change (cone a b fib).left).thenMap (resolution.arity.change a) =
      (resolution.arity.change (cone a b fib).right).thenMap (resolution.arity.change b) :=
    (resolution.arity.change_comp _ _).symm.trans
      ((congrArg (fun move => resolution.arity.change move) (cone a b fib).square).trans (resolution.arity.change_comp _ _))
  apply Map.equal_of_apply_eq
  intro d point
  let l := (raisedLeft resolution comparison a b fib baseSupport).apply point
  let r := (raisedRight resolution comparison a b fib baseSupport).apply point
  apply (comparison.cartesian.lifts Z).ext
  · exact (((lifted.change a).over l).trans (congrArg (resolution.arity.change a).apply
      (comparison.raise_base X _ _ (leftFits resolution a b fib baseSupport) point))).trans
        ((congrArg (fun map => map.apply ((upperBase (E := E) resolution a b fib baseSupport).apply point)) base).trans
          (((lifted.change b).over r).trans (congrArg (resolution.arity.change b).apply
            (comparison.raise_base Y _ _ (rightFits resolution a b fib baseSupport) point))).symm)
  · exact ((comparison.change_reads a l).trans (congrArg (E.change a).value.apply
      (comparison.raise_reads X _ _ (leftFits resolution a b fib baseSupport) point))).trans
        (point.property.symm.trans
          (((comparison.change_reads b r).trans (congrArg (E.change b).value.apply
            (comparison.raise_reads Y _ _ (rightFits resolution a b fib baseSupport) point))).symm))

private abbrev upperJoin := (upstairs a b fib).lift (raisedLeft resolution comparison a b fib baseSupport)
  (raisedRight resolution comparison a b fib baseSupport) (raisedSquare resolution comparison a b fib baseSupport)

private def join : Map (matching (E := E) a b) (E.family (cone a b fib).apex).family.total :=
  (upperJoin resolution comparison a b fib baseSupport upstairs).thenMap (comparison.read.map (cone a b fib).apex)

private theorem join_left :
    (join resolution comparison a b fib baseSupport upstairs).thenMap (E.change (cone a b fib).left).value = left a b := by
  apply Map.equal_of_apply_eq
  intro d point
  let over := upperJoin resolution comparison a b fib baseSupport upstairs
  have legacy := (upstairs a b fib).lift_left (raisedLeft resolution comparison a b fib baseSupport)
    (raisedRight resolution comparison a b fib baseSupport) (raisedSquare resolution comparison a b fib baseSupport)
  exact (comparison.change_reads (cone a b fib).left (over.apply point)).symm.trans
    ((congrArg (comparison.read.map X).apply (congrArg (fun map => map.apply point) legacy)).trans
      (comparison.raise_reads X _ _ (leftFits resolution a b fib baseSupport) point))

private theorem join_right :
    (join resolution comparison a b fib baseSupport upstairs).thenMap (E.change (cone a b fib).right).value = right a b := by
  apply Map.equal_of_apply_eq
  intro d point
  let over := upperJoin resolution comparison a b fib baseSupport upstairs
  have legacy := (upstairs a b fib).lift_right (raisedLeft resolution comparison a b fib baseSupport)
    (raisedRight resolution comparison a b fib baseSupport) (raisedSquare resolution comparison a b fib baseSupport)
  exact (comparison.change_reads (cone a b fib).right (over.apply point)).symm.trans
    ((congrArg (comparison.read.map Y).apply (congrArg (fun map => map.apply point) legacy)).trans
      (comparison.raise_reads Y _ _ (rightFits resolution a b fib baseSupport) point))

include comparison upstairs baseSupport in
private theorem jointlyMono {d : Nat} {first next : (E.family (cone a b fib).apex).family.total.At d}
    (sameLeft : (E.change (cone a b fib).left).value.apply first = (E.change (cone a b fib).left).value.apply next)
    (sameRight : (E.change (cone a b fib).right).value.apply first = (E.change (cone a b fib).right).value.apply next) :
    first = next := by
  let W := (cone a b fib).apex
  let geometry := comparison.cartesian.lifts W
  let prior := (E.family W).family.projection.apply first
  have sameBase : prior = (E.family W).family.projection.apply next := by
    apply (baseSupport a b fib).ext_at
    · exact ((E.change (cone a b fib).left).over first).symm.trans
        ((congrArg (E.family X).family.projection.apply sameLeft).trans ((E.change (cone a b fib).left).over next))
    · exact ((E.change (cone a b fib).right).over first).symm.trans
        ((congrArg (E.family Y).family.projection.apply sameRight).trans ((E.change (cone a b fib).right).over next))
  let base := (centre resolution W).apply prior
  have firstFit := (centre_reads resolution W prior).symm
  have nextFit := sameBase.symm.trans firstFit
  let firstUp := geometry.lift base first firstFit
  let nextUp := geometry.lift base next nextFit
  have baseEq := (geometry.lift_parameter _ _ firstFit).trans (geometry.lift_parameter _ _ nextFit).symm
  have compatible {T : P.models.Obj} (move : P.models.Hom W T)
      (same : (E.change move).value.apply first = (E.change move).value.apply next) :
      (lifted.change move).value.apply firstUp = (lifted.change move).value.apply nextUp := by
    apply (comparison.cartesian.lifts T).ext
    · exact ((lifted.change move).over firstUp).trans
        ((congrArg (resolution.arity.change move).apply baseEq).trans ((lifted.change move).over nextUp).symm)
    · exact (comparison.change_reads move firstUp).trans
        ((congrArg (E.change move).value.apply (geometry.lift_value _ _ firstFit)).trans
          (same.trans
            (((comparison.change_reads move nextUp).trans
              (congrArg (E.change move).value.apply (geometry.lift_value _ _ nextFit))).symm)))
  exact (geometry.lift_value _ _ firstFit).symm.trans
    ((congrArg (comparison.read.map W).apply ((upstairs a b fib).ext_at
      (compatible (cone a b fib).left sameLeft) (compatible (cone a b fib).right sameRight))).trans
        (geometry.lift_value _ _ nextFit))

end Matching

/-- Exact endpoint pullback support reflects across the actual uniform
    arity resolution. Only the caller's arity has to preserve the cone:
    the lifted cone legs are both taken from one lifted apex. -/
def reflectSupport (baseSupport : P.Supported A) (upstairs : EndpointSupport P lifted) : EndpointSupport P E :=
  fun {_ _ _} a b fib => by
    let c := (P.pullback a b fib).1.cone
    have square : (E.change c.left).value.thenMap (E.change a).value =
        (E.change c.right).value.thenMap (E.change b).value :=
      (E.map_comp _ _).symm.trans ((congrArg (fun move => (E.change move).value) c.square).trans (E.map_comp _ _))
    refine ⟨square, join resolution comparison a b fib baseSupport upstairs,
      join_left resolution comparison a b fib baseSupport upstairs,
      join_right resolution comparison a b fib baseSupport upstairs, ?_⟩
    intro d point
    let pair : (matching (E := E) a b).At d := ⟨((E.change c.left).value.apply point, (E.change c.right).value.apply point),
      (congrArg (fun map => map.apply point) square).symm⟩
    exact jointlyMono resolution comparison a b fib baseSupport upstairs
      (congrArg (fun map => map.apply pair) (join_left resolution comparison a b fib baseSupport upstairs))
      (congrArg (fun map => map.apply pair) (join_right resolution comparison a b fib baseSupport upstairs))

/-- Recover the original named endpoint certificate from the actually
    chosen localized certificate, with all chosen field operations kept. -/
def reflect (baseSupport : P.Supported A) (certificate : FibreCertificate (P := P) lifted moveUp) :
    FibreCertificate (P := P) E motion where
  naming := reflectNaming resolution comparison certificate.naming
  support := reflectSupport resolution comparison baseSupport certificate.support
  terminal := reflectTerminal resolution comparison certificate.terminal

end Reflect
end Comparison
end
end NatCubical.Glue.Sections.SignatureNativeEndpointCertificateDescent
