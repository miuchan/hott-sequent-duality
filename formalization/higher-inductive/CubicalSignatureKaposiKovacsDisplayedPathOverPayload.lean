import CubicalSignatureKaposiKovacsDisplayedPathOverChange
import CubicalSignatureKaposiKovacsDisplayedMemberPayload

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathOverChange

open SignatureKaposiKovacsDisplayedRecursiveArgument (compare_displayed_payload)
open BoundSides (CubeSub)

universe u v w x y z

noncomputable section

variable {Old : Presheaf.{v}} {Next : Presheaf.{w}} {Shared : Presheaf.{x}} {A : Presheaf.{y}}
  (old : Fibrant.{v,u} Old) (next : Fibrant.{w,u} Next) (shared : Fibrant.{x,u} Shared)
  (toOld : Map Shared Old) (toNext : Map Shared Next)
  (oldAmbient : old.reindex toOld = shared) (nextAmbient : next.reindex toNext = shared)
  (before : Fibrant.{max v u,z} old.family.total) (after : Fibrant.{max w u,z} next.family.total)
  (common : Fibrant.{max x u,z} shared.family.total)

variable (oldPredicate : before.reindex (ambientMap old shared toOld oldAmbient).value = common)
  (nextPredicate : after.reindex (ambientMap next shared toNext nextAmbient).value = common)
  (left : PathLine A before.family.projection) (right : PathLine A after.family.projection)

private theorem endpoint_at_restriction {B : Presheaf.{v}} {C : Presheaf.{w}} {D : Presheaf.{x}} {T : Presheaf.{y}}
    {projection : Map C B} (path : PathLine T projection) (read : Map D B)
    {d : Nat} (entry : T.At d) (cube : D.At (d+1))
    (whole : read.apply cube = path.line entry) (side : Bool) :
    projection.apply ((path.endpoint side).apply entry) =
      read.apply (D.restrict cube (CubeSub.close side)) :=
  (path.endpoint_at side entry).trans
    ((congrArg (fun value => B.restrict value (CubeSub.close side)) whole.symm).trans
      (read.natural cube (CubeSub.close side)))

include oldPredicate nextPredicate in
/-- Pull back both chosen display predicates to the same ambient.
The common whole cube gives the parameter for each signed endpoint
comparison, so only the displayed endpoint fibre values must be
compared separately. -/
theorem equal_with_endpoint_payload
    (site : ∀ {d : Nat}, A.At d → Shared.At (d+1))
    (siteNatural : ∀ {d e : Nat} (entry : A.At d) (sub : CubeSub d e),
      Shared.restrict (site entry) sub.lift = site (A.restrict entry sub))
    (leftOver : ∀ {d} (entry : A.At d), old.family.projection.apply (left.line entry) = toOld.apply (site entry))
    (rightOver : ∀ {d} (entry : A.At d), next.family.projection.apply (right.line entry) = toNext.apply (site entry))
    (whole : ∀ {d} (entry : A.At d),
      (Russell.classifyTotal next).value.apply (right.line entry) = (Russell.classifyTotal old).value.apply (left.line entry))
    (endpoints : ∀ {d} (entry : A.At d) (side : Bool),
      HEq ((left.endpoint side).apply entry).2 ((right.endpoint side).apply entry).2) :
    SmallDisplayedPaths.fibrant before left = SmallDisplayedPaths.fibrant after right := by
  let readOld := (ambientMap old shared toOld oldAmbient).value
  let readNext := (ambientMap next shared toNext nextAmbient).value
  let cubes := sharedCubes old next shared toOld toNext oldAmbient nextAmbient site left.line right.line
    siteNatural right.natural leftOver rightOver whole
  refine equal_via_shared_line before after common readOld readNext oldPredicate nextPredicate
    left right cubes.value cubes.natural cubes.beforeAt cubes.afterAt ?_
  intro d entry side
  let endpointSite := shared.family.total.restrict (cubes.value entry) (CubeSub.close side)
  let leftValue := (left.endpoint side).apply entry
  let rightValue := (right.endpoint side).apply entry
  have leftAt : leftValue.1 = readOld.apply endpointSite :=
    endpoint_at_restriction left readOld entry (cubes.value entry) (cubes.beforeAt entry) side
  have rightAt : rightValue.1 = readNext.apply endpointSite :=
    endpoint_at_restriction right readNext entry (cubes.value entry) (cubes.afterAt entry) side
  exact compare_displayed_payload before after common readOld readNext oldPredicate nextPredicate
    endpointSite leftValue rightValue leftAt rightAt (endpoints entry side)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathOverChange
