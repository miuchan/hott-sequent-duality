import CubicalSignatureNativeTransportFactorizationContraction

namespace NatCubical.Glue.Sections.SignatureNativeOneTargetFactorization

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingTransportRoutes (Way)
open SignatureNativeMarkedTransportRowLifts (earlierSpan earlierLine)
open SignatureMarkedRowCartesianLifts (baseArrow baseArrow_comp)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open RoofNerves
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {source : JointSpan ends} {target : Model ends} (goal : Way source target)

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev transport' := transport ends
private abbrev sourceOld := source.span.middle.old

/-- An original varying span route factors into a signed-line
map with the actual earlier model held at the factorization
apex. The outgoing earlier map is arbitrary. -/
structure Object where
  apex : Model ends
  route : Way source apex
  leg : Arrow apex target
  triangle : spans.thenDo route (transport'.map leg) = goal
  apexOld : apex.old = sourceOld
  routeOld : baseArrow (earlierSpan ends) (X := source) (Y := transport'.obj apex)
    rfl apexOld route = P.models.id sourceOld

structure Move (first next : Object goal) where
  value : Arrow first.apex next.apex
  route : spans.thenDo first.route (transport'.map value) = next.route
  leg : lines.thenDo value next.leg = first.leg

theorem Move.ext {first next : Object goal} {f g : Move goal first next}
    (same : f.value = g.value) : f = g := by
  cases f
  cases g
  cases same
  rfl

def category : SortCategory.{u+1,u+1} where
  Obj := Object goal
  Hom := Move goal
  id x := ⟨lines.id x.apex, (congrArg (spans.thenDo x.route) (transport'.map_id _)).trans (spans.then_id _),
    lines.id_then _⟩
  thenDo {x _ _} f g := ⟨lines.thenDo f.value g.value,
    (congrArg (spans.thenDo x.route) (transport'.map_comp _ _)).trans
      ((spans.assoc _ _ _).symm.trans ((congrArg (fun m => spans.thenDo m (transport'.map g.value)) f.route).trans g.route)),
    (lines.assoc _ _ _).trans ((congrArg (lines.thenDo f.value) g.leg).trans f.leg)⟩
  id_then f := Move.ext goal (lines.id_then f.value)
  then_id f := Move.ext goal (lines.then_id f.value)
  assoc f g h := Move.ext goal (lines.assoc f.value g.value h.value)

/-- The outgoing earlier arrow is exactly the original route's
earlier component under the prescribed held-source name. -/
theorem legOld (x : Object goal) :
    baseArrow (earlierLine ends) x.apexOld rfl x.leg = goal.middle.old := by
  let p := earlierSpan ends
  have factor := baseArrow_comp p (X := source) (Y := transport'.obj x.apex) (Z := transport'.obj target)
    rfl x.apexOld rfl x.route (transport'.map x.leg)
  have read := (congrArg (baseArrow p (X := source) (Y := transport'.obj target) rfl rfl) x.triangle)
  exact (P.models.id_then _).symm.trans
    ((congrArg (fun a => P.models.thenDo a
      (baseArrow p (X := transport'.obj x.apex) (Y := transport'.obj target)
        x.apexOld rfl (transport'.map x.leg))) x.routeOld).symm.trans
      (factor.symm.trans read))

/-- Every strict refinement takes place over the actual earlier
identity. This is forced by the original route triangle. -/
theorem moveOld {x y : Object goal} (f : Move goal x y) :
    baseArrow (earlierLine ends) x.apexOld y.apexOld f.value = P.models.id sourceOld := by
  let p := earlierSpan ends
  have factor := baseArrow_comp p (X := source) (Y := transport'.obj x.apex) (Z := transport'.obj y.apex)
    rfl x.apexOld y.apexOld x.route (transport'.map f.value)
  have read := congrArg (baseArrow p (X := source) (Y := transport'.obj y.apex) rfl y.apexOld) f.route
  exact (P.models.id_then _).symm.trans
    ((congrArg (fun a => P.models.thenDo a
      (baseArrow p (X := transport'.obj x.apex) (Y := transport'.obj y.apex)
        x.apexOld y.apexOld (transport'.map f.value))) x.routeOld).symm.trans
      (factor.symm.trans (read.trans y.routeOld)))

private abbrev both := fun _ : Bool => target
private abbrev goals := fun _ : Bool => goal
private abbrev fixed := SignatureNativeTransportFactorizationEvaluation.Fixed source (goals goal)
private abbrev paired := SignatureStrictTransportFactorizations.category (fixed goal)

/-- Duplicate the same actual target leg in the paired strict
factorization. This changes neither the native apex nor its route. -/
def duplicate : Functor (category goal) (paired goal) where
  obj x := ⟨⟨x.apex, x.route, fun _ => x.leg, fun _ => x.triangle⟩, ⟨x.apexOld, x.routeOld⟩⟩
  map f := ⟨f.value, f.route, fun _ => f.leg⟩
  map_id _ := SignatureStrictTransportFactorizations.Move.ext rfl
  map_comp _ _ := SignatureStrictTransportFactorizations.Move.ext rfl

def forgetDuplicate : Functor (paired goal) (category goal) where
  obj x := ⟨x.val.apex, x.val.route, x.val.leg false, x.val.agrees false, x.property.apex, x.property.route⟩
  map f := ⟨f.value, f.route, f.side false⟩
  map_id _ := Move.ext goal rfl
  map_comp _ _ := Move.ext goal rfl

theorem duplicate_forget : (duplicate goal).comp (forgetDuplicate goal) = Nerve.identity (category goal) :=
  rfl

/-- The actual one-target strict factorization nerve is contractible
after native realization. The retraction of the existing paired
factorization keeps the arbitrary outgoing earlier arrow exactly. -/
def realizedPoint : Inverse (nativeRealization.roofPoint (category goal)) :=
  nativeRealization.retractPoint (SignatureNativeTransportFactorizationContraction.realizedPoint source (goals goal))
    (duplicate goal) (forgetDuplicate goal) ((duplicate_forget goal).symm ▸ .refl _)

end
end NatCubical.Glue.Sections.SignatureNativeOneTargetFactorization
