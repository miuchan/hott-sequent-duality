import CubicalSignatureNativePrefixExternalPiPathNames

namespace NatCubical.Glue.Sections.SignatureNativePrefixExternalPiPathRequests

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointPathNames (Request)
open SignatureNativePrefixExternalEndpointArguments (opened lower upper lowerMotions)
open SignatureNativePrefixExternalPiPathProbes (Arg Body Compact encode running)
open SignatureNativePrefixExternalPiPathNames (changed_at changed_probe)
open DependentProduct (displayed evaluate evaluate_at evaluate_natural evaluate_eq)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (paths applyPaths endpoint)
open BoundSides (CubeSub)

universe u x y

noncomputable section

section Evaluation

variable {Q A E V : Context.{u}} {a : Map A Q} {b : Map E A}

/-- Read a generalized probe by evaluating the restricted section at its
    actual argument. -/
theorem evaluate_probe {d e : Nat} (sectionValue : (displayed a b).total.At d)
    (sub : CubeSub d e) (arg : A.At e) (fits : a.apply arg = Q.restrict sectionValue.1 sub) :
    evaluate ((displayed a b).total.restrict sectionValue sub) arg fits = sectionValue.2.apply sub arg fits := by
  apply sectionValue.2.congruent _ arg _ fits
  rw [cube_right_identity]
  exact fun _ _ => rfl

def evalMap (sectionValue : Map V (displayed a b).total) (argument : Map V A)
    (fits : ∀ {d} (point : V.At d), a.apply (argument.apply point) = (sectionValue.apply point).1) : Map V E where
  apply point := evaluate (sectionValue.apply point) (argument.apply point) (fits point)
  natural point sub := by
    have atRestrict : a.apply (A.restrict (argument.apply point) sub) =
        ((displayed a b).total.restrict (sectionValue.apply point) sub).1 :=
      (a.natural _ _).symm.trans (congrArg (fun base => Q.restrict base sub) (fits point))
    exact (evaluate_natural (sectionValue.apply point) (argument.apply point) (fits point) sub atRestrict).trans
      (evaluate_eq (sectionValue.natural point sub) (argument.natural point sub) atRestrict (fits _))

def evalLine (sectionValue : Map V (paths (displayed a b).total)) (argument : Map V (paths A))
    (fits : ∀ {d} (point : V.At d), a.apply (argument.apply point) = (sectionValue.apply point).1) : Map V (paths E) where
  apply {d} point := evaluate (d := d+1) (sectionValue.apply point) (argument.apply point) (fits point)
  natural point sub := by
    have atRestrict : a.apply (A.restrict (argument.apply point) sub.lift) =
        ((displayed a b).total.restrict (sectionValue.apply point) sub.lift).1 :=
      (a.natural _ _).symm.trans (congrArg (fun base => Q.restrict base sub.lift) (fits point))
    exact (evaluate_natural (sectionValue.apply point) (argument.apply point) (fits point) sub.lift atRestrict).trans
      (evaluate_eq (sectionValue.natural point sub) (argument.natural point sub) atRestrict (fits _))

end Evaluation

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} (site : Site P scope) (domain : Fibrant.{u+1,u} scope.base)
  (body : Endpoint (opened site domain).input) {X Y : C.Obj} (f : C.Hom X Y)
  {V : Context.{u}} (request : Request (Compact site domain body) f V)

private abbrev Low {U W : C.Obj} (g : C.Hom U W) := (lower site domain).change g
private abbrev Up {U W : C.Obj} (g : C.Hom U W) := (upper site domain body).change g
private abbrev Base (Z : C.Obj) := site.input.space Z
private abbrev Raw (Z : C.Obj) := displayed (Arg site domain Z).projection (Body site domain body Z).projection
private abbrev UpperEndpoint := SignatureNativePrefixSigmaEndpoints.upperEndpoint
  (lower site domain) (upper site domain body) (lowerMotions site domain)

/-- Each request names a whole argument context over its input parameters
    at the actual earlier path apex. -/
abbrev Arguments := (Arg site domain (P f).apex).projection.pullback request.base

abbrev parameter : Map (Arguments site domain body f request) V :=
  (Arg site domain (P f).apex).projection.pullbackProjection request.base

abbrev argument : Map (Arguments site domain body f request) (Arg site domain (P f).apex).total where
  apply point := point.val.2
  natural _ _ := rfl

abbrev capArgument := (argument site domain body f request).thenMap (Low site domain (P f).left).value
abbrev lineArgument := (argument site domain body f request).thenMap ((lowerMotions site domain).value f)

abbrev capTable := ((parameter site domain body f request).thenMap request.cap).thenMap (encode site domain body X)
abbrev lineTable := ((parameter site domain body f request).thenMap request.full).thenMap (applyPaths (encode site domain body Y))

theorem cap_fits {d : Nat} (point : (Arguments site domain body f request).At d) :
    (Arg site domain X).projection.apply ((capArgument site domain body f request).apply point) =
      ((capTable site domain body f request).apply point).1 :=
  ((Low site domain (P f).left).over point.val.2).trans
    ((congrArg (site.input.change (P f).left).apply point.property).trans
      (congrArg (fun map => map.apply point.val.1) request.cap_over).symm)

theorem line_fits {d : Nat} (point : (Arguments site domain body f request).At d) :
    (Arg site domain Y).projection.apply ((lineArgument site domain body f request).apply point) =
      ((lineTable site domain body f request).apply point).1 :=
  (congrArg (fun map => map.apply point.val.2) ((lowerMotions site domain).projects f)).trans
    ((congrArg (site.input.motion f).apply point.property).trans
      (congrArg (fun map => map.apply point.val.1) request.full_over).symm)

abbrev capValue := evalMap (capTable site domain body f request) (capArgument site domain body f request)
  (cap_fits site domain body f request)
abbrev lineValue := evalLine (lineTable site domain body f request) (lineArgument site domain body f request)
  (line_fits site domain body f request)

private theorem cap_starts {d : Nat} (point : (Arguments site domain body f request).At d) :
    (Body site domain body Y).total.restrict ((lineValue site domain body f request).apply point) (CubeSub.close false) =
      (Up site domain body f).value.apply ((capValue site domain body f request).apply point) := by
  let whole := (lineTable site domain body f request).apply point
  let run := (lineArgument site domain body f request).apply point
  let cap := (capTable site domain body f request).apply point
  let arg := (capArgument site domain body f request).apply point
  let start := request.cap.apply point.val.1
  let time := (CubeSub.close false : CubeSub (d+1) d)
  have readTable : (Raw site domain body Y).total.restrict whole time =
      (encode site domain body Y).apply (((Compact site domain body).change f).value.apply start) :=
    ((encode site domain body Y).natural (request.full.apply point.val.1) time).trans
      (congrArg (encode site domain body Y).apply (congrArg (fun map => map.apply point.val.1) request.starts))
  have readArg : (Arg site domain Y).total.restrict run time = (Low site domain f).value.apply arg :=
    congrArg (fun map => map.apply point.val.2) ((lowerMotions site domain).lower f)
  have restrictFit : (Arg site domain Y).projection.apply ((Arg site domain Y).total.restrict run time) =
      ((Raw site domain body Y).total.restrict whole time).1 :=
    ((Arg site domain Y).projection.natural run time).symm.trans
      (congrArg (fun base => (Base site Y).restrict base time) (line_fits site domain body f request point))
  have atCap : (Arg site domain X).projection.apply arg = (Base site X).restrict start.1 CubeSub.identity :=
    (cap_fits site domain body f request point).trans ((Base site X).identity start.1).symm
  have movedFit : (Arg site domain Y).projection.apply ((Low site domain f).value.apply arg) =
      ((encode site domain body Y).apply (((Compact site domain body).change f).value.apply start)).1 :=
    ((Low site domain f).over arg).trans (congrArg (site.input.change f).apply (cap_fits site domain body f request point))
  change (Body site domain body Y).total.restrict (evaluate whole run (line_fits site domain body f request point)) time =
    (Up site domain body f).value.apply (evaluate cap arg (cap_fits site domain body f request point))
  exact (evaluate_natural whole run (line_fits site domain body f request point) time restrictFit).trans
    ((evaluate_eq readTable readArg restrictFit movedFit).trans (changed_probe site domain body f start CubeSub.identity arg atCap))

/-- Evaluate the cap and the full product trajectory on every actual
    argument of the request, with the required lower boundary equation. -/
def bodyRequest : Request (UpperEndpoint site domain body) f (Arguments site domain body f request) where
  base := argument site domain body f request
  cap := capValue site domain body f request
  full := lineValue site domain body f request
  cap_over := Map.equal_of_apply_eq fun {d} point =>
    evaluate_at (d := d) ((capTable site domain body f request).apply point)
      ((capArgument site domain body f request).apply point) (cap_fits site domain body f request point)
  full_over := Map.equal_of_apply_eq fun {d} point =>
    evaluate_at (d := d+1) ((lineTable site domain body f request).apply point)
      ((lineArgument site domain body f request).apply point) (line_fits site domain body f request point)
  starts := Map.equal_of_apply_eq (cap_starts site domain body f request)

end
end NatCubical.Glue.Sections.SignatureNativePrefixExternalPiPathRequests
