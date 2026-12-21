import CubicalSignatureNativeOneTargetExtension
import CubicalSignatureNativeEarlierIdentityComma

namespace NatCubical.Glue.Sections.SignatureNativeTransportChainComma

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingTransportRoutes (Way)
open SignatureNativeMarkedTransportRowLifts (earlierLine earlierSpan)
open SignatureMarkedRowCartesianLifts (baseArrow baseArrow_comp)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev transport' := transport ends

/-- A finite string of original span maps. Every edge is the
actual native map, with its own arbitrary earlier arrow. -/
inductive Chain : JointSpan ends → Type (u+1) where
  | singleton (source : JointSpan ends) : Chain source
  | cons {source next : JointSpan ends}
      (edge : (spans (ends := ends)).Hom source next) (tail : Chain next) : Chain source

/-- The strict refinements of a finite span string by transported
line strings, with every component of the incoming route over
the original earlier identity. The displayed target functor reads
the first signed line and its complete refinement maps. -/
structure Room (source : JointSpan ends) where
  category : SortCategory.{u+1,u+1}
  targets : Functor category (lines (ends := ends))
  route : ∀ X : category.Obj, Way source (targets.obj X)
  natural : ∀ {X Y : category.Obj} (move : category.Hom X Y),
    spans.thenDo (route X) (transport'.map (targets.map move)) = route Y
  held : ∀ X : category.Obj, (targets.obj X).old = source.span.middle.old
  routeOld : ∀ X : category.Obj,
    baseArrow (earlierSpan ends) (X := source) (Y := transport'.obj (targets.obj X))
      rfl (held X) (route X) = P.models.id source.span.middle.old
  realizedPoint : Inverse (nativeRealization.roofPoint category)

def singleton (source : JointSpan ends) : Room source where
  category := SignatureNativeEarlierIdentityComma.category source
  targets := SignatureNativeEarlierIdentityComma.targets source
  route X := X.route.val
  natural f := congrArg Subtype.val f.property
  held X := X.model.property
  routeOld X := X.route.property
  realizedPoint := SignatureNativeEarlierIdentityComma.realizedPoint source

variable {source next : JointSpan ends} (edge : (spans (ends := ends)).Hom source next) (tail : Room next)

abbrev goals (X : tail.category.Obj) : Way source (tail.targets.obj X) :=
  spans.thenDo edge (tail.route X)

theorem goals_natural {X Y : tail.category.Obj} (move : tail.category.Hom X Y) :
    spans.thenDo (goals edge tail X) (transport'.map (tail.targets.map move)) = goals edge tail Y :=
  (spans.assoc _ _ _).trans (congrArg (spans.thenDo edge) (tail.natural move))

abbrev firstCategory :=
  SignatureNativeOneTargetExtension.category tail.targets (goals edge tail)

private theorem baseArrow_target {C D : SortCategory.{u+1,u+1}} (p : Functor C D)
    {A B : C.Obj} {a b c : D.Obj} (left : p.obj A = a) (right : p.obj B = b)
    (rename : b = c) (f : C.Hom A B) :
    baseArrow p left (right.trans rename) f =
      Eq.ndrec (motive := D.Hom a) (baseArrow p left right f) rename := by
  cases rename
  rfl

/-- Prepend one real original edge, enforcing its complete naturality
square by the factorization equation. Refiner maps are exactly the
pair of actual line and tail maps satisfying their strict squares. -/
def prepend : Room source where
  category := firstCategory edge tail
  targets := ⟨fun X => X.factor.apex, fun f => f.value, fun _ => rfl, fun _ _ => rfl⟩
  route X := X.factor.route
  natural f := f.route
  held X := X.factor.apexOld
  routeOld X := X.factor.routeOld
  realizedPoint := nativeRealization.pointAlong
    (SignatureNativeOneTargetExtension.projection tail.targets (goals edge tail))
    (SignatureNativeOneTargetExtension.realizedProjection tail.targets (goals edge tail) (goals_natural edge tail))
    tail.realizedPoint

/-- The actual new horizontal line arrow reads the original earlier
map of this edge, including if that earlier map is unmarked. -/
theorem prepend_legOld (X : (firstCategory edge tail).Obj) :
    baseArrow (earlierLine ends) (X := X.factor.apex) (Y := tail.targets.obj X.tail)
      X.factor.apexOld (tail.held X.tail) X.factor.leg = edge.middle.old := by
  let p := earlierSpan ends
  have triangle := baseArrow_comp p (X := source) (Y := next) (Z := transport'.obj (tail.targets.obj X.tail))
    rfl rfl (tail.held X.tail) edge (tail.route X.tail)
  have readGoal := (triangle.trans
    ((congrArg (P.models.thenDo edge.middle.old) (tail.routeOld X.tail)).trans (P.models.then_id _)))
  have step := SignatureNativeOneTargetFactorization.legOld (goals edge tail X.tail) X.factor
  refine (baseArrow_target (earlierLine ends) X.factor.apexOld rfl (tail.held X.tail) X.factor.leg).trans ?_
  refine (congrArg (fun f => Eq.ndrec (motive := P.models.Hom source.span.middle.old) f
    (tail.held X.tail)) step).trans ?_
  exact (baseArrow_target p (A := source) (B := transport'.obj (tail.targets.obj X.tail))
    rfl rfl (tail.held X.tail) (goals edge tail X.tail)).symm.trans readGoal

/-- The complete recursively presented strict comma over every
actual finite string has contractible realized nerve. -/
def compile : {source : JointSpan ends} → Chain source → Room source
  | _, .singleton source => singleton source
  | _, .cons edge rest => prepend edge (compile rest)

def realizedPoint {source : JointSpan ends} (chain : Chain source) :
    Inverse (nativeRealization.roofPoint (compile chain).category) :=
  (compile chain).realizedPoint

variable (room : Room source)

/-- The earlier mark of a vertical refinement is the actual
identity mark. This follows from the whole strict route square. -/
theorem moveOld {X Y : room.category.Obj} (move : room.category.Hom X Y) :
    baseArrow (earlierLine ends) (X := room.targets.obj X) (Y := room.targets.obj Y)
      (room.held X) (room.held Y) (room.targets.map move) = P.models.id source.span.middle.old := by
  let p := earlierSpan ends
  let earlier := baseArrow (earlierLine ends) (X := room.targets.obj X) (Y := room.targets.obj Y)
      (room.held X) (room.held Y) (room.targets.map move)
  have factor := baseArrow_comp p (X := source) (Y := transport'.obj (room.targets.obj X))
    (Z := transport'.obj (room.targets.obj Y)) rfl (room.held X) (room.held Y)
    (room.route X) (transport'.map (room.targets.map move))
  have read := congrArg (baseArrow p (X := source) (Y := transport'.obj (room.targets.obj Y))
    rfl (room.held Y)) (room.natural move)
  exact (P.models.id_then earlier).symm.trans
    ((congrArg (fun a => P.models.thenDo a earlier) (room.routeOld X)).symm.trans
      (factor.symm.trans (read.trans (room.routeOld Y))))

end
end NatCubical.Glue.Sections.SignatureNativeTransportChainComma
