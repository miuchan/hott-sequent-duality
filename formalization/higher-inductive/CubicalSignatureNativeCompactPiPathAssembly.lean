import CubicalSignatureNativePiClockComparison
import CubicalSignatureNativePrefixProductBinderSections

namespace NatCubical.Glue.Sections.SignatureNativeCompactPiPathAssembly

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap readLine)
open SignatureNativeCodeLineGeometry (cylinderMap readLine_reindex)
open SignatureNativePiClockComparison (evaluate evaluate_signed evaluate_post)
open SignatureNativePrefixProductBinderSections (curryMap curry_weaken weakenOpened)
open SmallDisplayedProducts (fibrant encodeMap decodeMap decodeMap_encodeMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths constant)

universe u

noncomputable section

def drop (S : Context.{u}) : Map (Cylinder S) S := ⟨Prod.fst, fun _ _ => rfl⟩

def readPath {S E : Context.{u}} (named : Map (Cylinder S) E) : Map S (paths E) :=
  ⟨(readLine named).value, (readLine named).natural⟩

theorem readPath_end {S E : Context.{u}} (named : Map (Cylinder S) E) (side : Bool) :
    (readPath named).thenMap (endpoint E side) = (endpointMap S side).thenMap named :=
  Map.equal_of_apply_eq fun point => (readLine named).end_at point side

theorem readPath_pre {S T E : Context.{u}} (change : Map T S) (named : Map (Cylinder S) E) :
    readPath ((cylinderMap change).thenMap named) = change.thenMap (readPath named) :=
  Map.equal_of_apply_eq fun point => congrArg (fun line => line.value point) (readLine_reindex named change)

theorem readPath_post {S E K : Context.{u}} (named : Map (Cylinder S) E) (map : Map E K) :
    readPath (named.thenMap map) = (readPath named).thenMap (applyPaths map) := rfl

theorem readPath_constant {S E : Context.{u}} (map : Map S E) :
    readPath ((drop S).thenMap map) = map.thenMap (constant E) :=
  Map.equal_of_apply_eq fun point => (map.natural point CubeSub.weaken).symm

theorem evaluate_constant {S E : Context.{u}} (map : Map S E) :
    evaluate (map.thenMap (constant E)) = (drop S).thenMap map := by
  apply Map.equal_of_apply_eq
  rintro d ⟨point, clock⟩
  induction clock using Quot.ind with
  | mk name =>
    change E.restrict (E.restrict (map.apply point) CubeSub.weaken)
      (substituteNewest (name 0)) = map.apply point
    rw [E.compose]
    exact E.identity _

variable {S D : Context.{u}} {V : Fibrant.{u+1,u} D} {Y : Fibrant.{u+1,u} V.family.total}
  (base : Map S D)

abbrev Arguments {V : Fibrant.{u+1,u} D} (base : Map S D) := V.family.projection.pullback base
abbrev argument {V : Fibrant.{u+1,u} D} (base : Map S D) := V.family.projection.pullbackForget base

section Evaluation

variable (named : Map S (fibrant V Y).family.total)
  (projects : named.thenMap (fibrant V Y).family.projection = base)

abbrev decoded := named.thenMap (encodeMap V.family Y.family)

include projects in
private theorem fitsArgument {d : Nat} (point : (Arguments (V := V) base).At d) :
    V.family.projection.apply point.val.2 = ((decoded named).apply point.val.1).1 :=
  point.property.trans (congrArg (fun map => map.apply point.val.1) projects).symm

/-- Evaluate a compact function at the actual requested argument. -/
def atArgument : Map (Arguments (V := V) base) Y.family.total where
  apply point := DependentProduct.evaluate ((decoded named).apply point.val.1) point.val.2
    (fitsArgument base named projects point)
  natural point sub := by
    let selected := (decoded named).apply point.val.1
    let arg := point.val.2
    have moved : V.family.projection.apply (V.family.total.restrict arg sub) =
        ((DependentProduct.displayed V.family.projection Y.family.projection).total.restrict selected sub).1 :=
      (V.family.projection.natural arg sub).symm.trans
        (congrArg (fun place => D.restrict place sub) (fitsArgument base named projects point))
    exact (DependentProduct.evaluate_natural selected arg (fitsArgument base named projects point) sub moved).trans
      (DependentProduct.evaluate_eq ((decoded named).natural point.val.1 sub) rfl moved _)

theorem atArgument_projects : (atArgument base named projects).thenMap Y.family.projection = argument (V := V) base :=
  Map.equal_of_apply_eq fun point => DependentProduct.evaluate_at _ _ (fitsArgument base named projects point)

theorem atArgument_probe {d e : Nat} (site : S.At d) (sub : CubeSub d e) (arg : V.family.total.At e)
    (fit : V.family.projection.apply arg = D.restrict (named.apply site).1 sub)
    (requested : V.family.projection.apply arg = base.apply (S.restrict site sub)) :
    (atArgument base named projects).apply ⟨(S.restrict site sub, arg), requested⟩ =
      ((decoded named).apply site).2.apply sub arg fit := by
  let selected := (decoded named).apply site
  let here : (Arguments (V := V) base).At e := ⟨(S.restrict site sub, arg), requested⟩
  refine (DependentProduct.evaluate_eq ((decoded named).natural site sub).symm rfl
    (fitsArgument base named projects here) fit).trans ?_
  have same : CubeEquivalent (sub.thenDo CubeSub.identity) sub := by
    rw [cube_right_identity]
    intro _ _
    rfl
  have shifted : V.family.projection.apply arg = D.restrict selected.1 (sub.thenDo CubeSub.identity) :=
    fit.trans (congrArg (D.restrict selected.1) (cube_right_identity sub).symm)
  change selected.2.apply (sub.thenDo CubeSub.identity) arg shifted = selected.2.apply sub arg fit
  exact selected.2.congruent same arg shifted fit

end Evaluation

section Movement

open DependentProduct (ArgumentSection compactMapWithSection compactMapWithSection_probe)

variable {A : Context.{u}} {U : Fibrant.{u+1,u} A} {X : Fibrant.{u+1,u} U.family.total}
  {change : Map A D} (lower : FamilyMap U.family.projection V.family.projection change)
  (upper : FamilyMap X.family.projection Y.family.projection lower.value) (choice : ArgumentSection lower)

/-- Evaluating a moved section uses the chosen argument at the current
    cube, with both literal projection equations. -/
theorem evaluate_moved {d : Nat} (value : (fibrant U X).family.total.At d) (arg : V.family.total.At d)
    (fits : V.family.projection.apply arg = change.apply value.1) :
    let request : (Arguments (V := V) change).At d := ⟨(value.1, arg), fits⟩
    let move := compactMapWithSection lower upper choice
    DependentProduct.evaluate ((encodeMap V.family Y.family).apply (move.value.apply value)) arg
        (fits.trans (move.over value).symm) =
      upper.value.apply (DependentProduct.evaluate ((encodeMap U.family X.family).apply value)
        (choice.choose.apply request) (choice.parameter request)) := by
  let request : (Arguments (V := V) change).At d := ⟨(value.1, arg), fits⟩
  have fitting := fits.trans (D.identity (change.apply value.1)).symm
  let atIdentity : (Arguments (V := V) change).At d :=
    ⟨(A.restrict value.1 CubeSub.identity, arg), fitting.trans (change.natural value.1 CubeSub.identity)⟩
  have same : atIdentity = request := Subtype.ext (Prod.ext (A.identity value.1) rfl)
  have probe := compactMapWithSection_probe lower upper choice value CubeSub.identity arg fitting
  refine probe.trans (congrArg upper.value.apply ?_)
  exact DependentProduct.Section.apply_arg_eq ((encodeMap U.family X.family).apply value).2 CubeSub.identity
    (congrArg choice.choose.apply same) (choice.parameter atIdentity)
    ((choice.parameter request).trans (A.identity value.1).symm)

end Movement

section Abstraction

variable (body : Map (Arguments (V := V) base) Y.family.total)
  (over : body.thenMap Y.family.projection = argument (V := V) base)

def abstract : Map S (fibrant V Y).family.total :=
  (curryMap V.family.projection Y.family.projection base body over).thenMap (decodeMap V.family Y.family)

theorem abstract_projects : (abstract base body over).thenMap (fibrant V Y).family.projection = base :=
  Map.equal_of_apply_eq fun _ => rfl

theorem abstract_pre {T : Context.{u}} (change : Map T S) :
    change.thenMap (abstract base body over) = abstract (change.thenMap base)
      ((weakenOpened V.family.projection base change).thenMap body)
      (congrArg (weakenOpened V.family.projection base change).thenMap over) :=
  congrArg (fun map => map.thenMap (decodeMap V.family Y.family)) (curry_weaken _ _ base body over change).symm

end Abstraction

private theorem abstract_congr {first next : Map (Arguments (V := V) base) Y.family.total}
    (same : first = next) (one : first.thenMap Y.family.projection = argument (V := V) base)
    (two : next.thenMap Y.family.projection = argument (V := V) base) :
    abstract base first one = abstract base next two := by
  cases same
  rfl

theorem abstract_evaluation (named : Map S (fibrant V Y).family.total)
    (projects : named.thenMap (fibrant V Y).family.projection = base) :
    abstract base (atArgument base named projects) (atArgument_projects base named projects) = named := by
  apply Map.equal_of_apply_eq
  intro d point
  let namedBody := curryMap V.family.projection Y.family.projection base (atArgument base named projects)
    (atArgument_projects base named projects)
  have param : (namedBody.apply point).1 = (named.apply point).1 :=
    (congrArg (fun map => map.apply point) projects).symm
  have same : namedBody.apply point = (decoded named).apply point := by
    apply Sigma.ext param
    apply DependentProduct.Section.dependent_ext param
    intro e sub arg formed expected
    have request := formed.trans (base.natural point sub)
    exact atArgument_probe base named projects point sub arg expected request
  exact (congrArg (decodeMap V.family Y.family).apply same).trans (decodeMap_encodeMap V.family Y.family _)

section Assembly

variable (bodyPath : Map (Arguments (V := V) base) (paths Y.family.total))
  (projects : bodyPath.thenMap (applyPaths Y.family.projection) =
    (argument (V := V) base).thenMap (constant V.family.total))

private abbrev clockBase := (drop S).thenMap base

private def takeClock : Map (Arguments (V := V) (clockBase base)) (Cylinder (Arguments (V := V) base)) where
  apply point := (⟨(point.val.1.1, point.val.2), point.property⟩, point.val.1.2)
  natural _ _ := rfl

private def timedBody := (takeClock (V := V) base).thenMap (evaluate bodyPath)

include projects in
private theorem timedBody_over : (timedBody base bodyPath).thenMap Y.family.projection = argument (V := V) (clockBase base) :=
  (congrArg (takeClock (V := V) base).thenMap (evaluate_post bodyPath Y.family.projection).symm).trans
    ((congrArg (fun map => (takeClock (V := V) base).thenMap (evaluate map)) projects).trans
      (congrArg (takeClock (V := V) base).thenMap (evaluate_constant (argument (V := V) base))))

private def timed := abstract (clockBase base) (timedBody base bodyPath) (timedBody_over base bodyPath projects)

/-- A natural family of whole dependent body paths is abstracted to a
    whole path in the actual compact product over the fixed parameters. -/
def assemble : Map S (paths (fibrant V Y).family.total) := readPath (timed base bodyPath projects)

theorem assemble_projects : (assemble base bodyPath projects).thenMap (applyPaths (fibrant V Y).family.projection) =
    base.thenMap (constant D) :=
  (readPath_post (timed base bodyPath projects) (fibrant V Y).family.projection).symm.trans
    (readPath_constant base)

private theorem atFace (side : Bool) :
    (weakenOpened V.family.projection (clockBase base) (endpointMap S side)).thenMap (timedBody base bodyPath) =
      bodyPath.thenMap (endpoint Y.family.total side) :=
  Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point) (evaluate_signed bodyPath side)

theorem assemble_endpoint (side : Bool) (named : Map S (fibrant V Y).family.total)
    (over : named.thenMap (fibrant V Y).family.projection = base)
    (same : bodyPath.thenMap (endpoint Y.family.total side) = atArgument base named over) :
    (assemble base bodyPath projects).thenMap (endpoint (fibrant V Y).family.total side) = named := by
  have restrict := abstract_pre (clockBase base) (timedBody base bodyPath) (timedBody_over base bodyPath projects)
    (endpointMap S side)
  have endpointBody := (atFace base bodyPath side).trans same
  have namedEndpoint : (endpointMap S side).thenMap (timed base bodyPath projects) =
      abstract base (atArgument base named over) (atArgument_projects base named over) :=
    restrict.trans (abstract_congr base endpointBody _ _)
  exact (readPath_end (timed base bodyPath projects) side).trans (namedEndpoint.trans (abstract_evaluation base named over))

end Assembly
end
end NatCubical.Glue.Sections.SignatureNativeCompactPiPathAssembly
