import CubicalSignatureNativeOneTargetFactorization
import CubicalSignatureRelativeQuillenOverRealization

namespace NatCubical.Glue.Sections.SignatureNativeOneTargetExtension

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Arrow)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingTransportRoutes (Way)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse Transformation)
open RoofNerves
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureCocycleNerveInitiality (Contraction)
open SyntacticCwF.QuillenB (fibre FibreObject FibreMove)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths}
  {ends : Bool → Endpoint S} {source : JointSpan ends} {Tail : SortCategory.{u+1,u+1}}
  (targets : Functor Tail (SignatureNativePrefixCodeLineModels.category ends))
  (goals : ∀ t : Tail.Obj, Way source (targets.obj t))

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev transport' := transport ends

local infixr:70 " ≫ₗ " => lines.thenDo
local infixr:70 " ≫ₛ " => spans.thenDo

variable (natural : ∀ {t s : Tail.Obj} (f : Tail.Hom t s),
  goals t ≫ₛ (transport ends).map (targets.map f) = goals s)

/-- A step before an arbitrary tail: factor the actual route into
the tail's first signed line without changing the earlier source
object or the earlier map of the original route. -/
structure Object where
  tail : Tail.Obj
  factor : SignatureNativeOneTargetFactorization.Object (goals tail)

structure Move (x y : Object targets goals) where
  tail : Tail.Hom x.tail y.tail
  value : Arrow x.factor.apex y.factor.apex
  route : x.factor.route ≫ₛ transport'.map value = y.factor.route
  leg : x.factor.leg ≫ₗ targets.map tail = value ≫ₗ y.factor.leg

theorem Move.ext {x y : Object targets goals} {f g : Move targets goals x y}
    (old : f.tail = g.tail) (same : f.value = g.value) : f = g := by
  cases f
  cases g
  cases old
  cases same
  rfl

def category : SortCategory.{u+1,u+1} where
  Obj := Object targets goals
  Hom := Move targets goals
  id x := ⟨Tail.id x.tail, lines.id x.factor.apex,
    (congrArg (spans.thenDo x.factor.route) (transport'.map_id _)).trans (spans.then_id _),
    (congrArg (lines.thenDo x.factor.leg) (targets.map_id _)).trans
      ((lines.then_id _).trans (lines.id_then _).symm)⟩
  thenDo {x y z} f g := ⟨Tail.thenDo f.tail g.tail, f.value ≫ₗ g.value,
    (congrArg (spans.thenDo x.factor.route) (transport'.map_comp _ _)).trans
      ((spans.assoc _ _ _).symm.trans ((congrArg (· ≫ₛ transport'.map g.value) f.route).trans g.route)),
    by
      calc
        x.factor.leg ≫ₗ targets.map (Tail.thenDo f.tail g.tail) =
            x.factor.leg ≫ₗ targets.map f.tail ≫ₗ targets.map g.tail :=
          congrArg (lines.thenDo x.factor.leg) (targets.map_comp _ _)
        _ = (x.factor.leg ≫ₗ targets.map f.tail) ≫ₗ targets.map g.tail := (lines.assoc _ _ _).symm
        _ = (f.value ≫ₗ y.factor.leg) ≫ₗ targets.map g.tail := congrArg (· ≫ₗ targets.map g.tail) f.leg
        _ = f.value ≫ₗ y.factor.leg ≫ₗ targets.map g.tail := lines.assoc _ _ _
        _ = f.value ≫ₗ g.value ≫ₗ z.factor.leg := congrArg (lines.thenDo f.value) g.leg
        _ = (f.value ≫ₗ g.value) ≫ₗ z.factor.leg := (lines.assoc _ _ _).symm⟩
  id_then f := Move.ext targets goals (Tail.id_then f.tail) (lines.id_then f.value)
  then_id f := Move.ext targets goals (Tail.then_id f.tail) (lines.then_id f.value)
  assoc f g h := Move.ext targets goals (Tail.assoc f.tail g.tail h.tail) (lines.assoc f.value g.value h.value)

/-- Forget just the first factorization step. -/
def projection : Functor (category targets goals) Tail :=
  ⟨Object.tail, Move.tail, fun _ => rfl, fun _ _ => rfl⟩

variable {targets goals}

/-- Strict pushforward along a tail refinement changes exactly the
outgoing leg, by postcomposition. -/
def post {t s : Tail.Obj} (x : SignatureNativeOneTargetFactorization.Object (goals t))
    (f : Tail.Hom t s) : SignatureNativeOneTargetFactorization.Object (goals s) where
  apex := x.apex
  route := x.route
  leg := x.leg ≫ₗ targets.map f
  triangle := (congrArg (spans.thenDo x.route) (transport'.map_comp _ _)).trans
    ((spans.assoc _ _ _).symm.trans ((congrArg (· ≫ₛ transport'.map (targets.map f)) x.triangle).trans (natural f)))
  apexOld := x.apexOld
  routeOld := x.routeOld

variable (targets goals) (s : Tail.Obj)

private abbrev factors := SignatureNativeOneTargetFactorization.category (goals s)
private abbrev comma := fibre (projection targets goals) s

/-- The strict projection fibre embeds into its actual over-comma
by giving the tail its identity route. -/
def includeFibre : Functor (factors targets goals s) (comma targets goals s) where
  obj x := ⟨⟨s, x⟩, Tail.id s⟩
  map f := ⟨⟨Tail.id s, f.value, f.route,
    (congrArg (lines.thenDo _) (targets.map_id _)).trans ((lines.then_id _).trans f.leg.symm)⟩, Tail.id_then _⟩
  map_id _ := FibreMove.ext (Move.ext targets goals rfl rfl)
  map_comp _ _ := FibreMove.ext (Move.ext targets goals (Tail.id_then _).symm rfl)

/-- An arbitrary tail route in the over-comma is absorbed into the
outgoing leg. The earlier source and the entire incoming span route
remain fixed. -/
def projectFibre : Functor (comma targets goals s) (factors targets goals s) where
  obj x := post natural x.source.factor x.route
  map {x y} f := ⟨f.source.value, f.source.route, by
    change f.source.value ≫ₗ y.source.factor.leg ≫ₗ targets.map y.route =
      x.source.factor.leg ≫ₗ targets.map x.route
    calc
      f.source.value ≫ₗ y.source.factor.leg ≫ₗ targets.map y.route =
          (f.source.value ≫ₗ y.source.factor.leg) ≫ₗ targets.map y.route := (lines.assoc _ _ _).symm
      _ = (x.source.factor.leg ≫ₗ targets.map f.source.tail) ≫ₗ targets.map y.route :=
        congrArg (· ≫ₗ targets.map y.route) f.source.leg.symm
      _ = x.source.factor.leg ≫ₗ targets.map f.source.tail ≫ₗ targets.map y.route := lines.assoc _ _ _
      _ = x.source.factor.leg ≫ₗ targets.map (Tail.thenDo f.source.tail y.route) :=
        congrArg (lines.thenDo x.source.factor.leg) (targets.map_comp _ _).symm
      _ = x.source.factor.leg ≫ₗ targets.map x.route :=
        congrArg (fun h => x.source.factor.leg ≫ₗ targets.map h) f.square⟩
  map_id _ := SignatureNativeOneTargetFactorization.Move.ext (goals s) rfl
  map_comp _ _ := SignatureNativeOneTargetFactorization.Move.ext (goals s) rfl

/-- Moving to the fixed tail is natural even when the original
horizontal route changes earlier prefixes by an unmarked map. -/
def retarget :
    Transformation (Nerve.identity (comma targets goals s))
      ((projectFibre targets goals natural s).comp (includeFibre targets goals s)) where
  component x := ⟨⟨x.route, lines.id x.source.factor.apex,
    (congrArg (spans.thenDo x.source.factor.route) (transport'.map_id _)).trans (spans.then_id _),
    (lines.id_then _).symm⟩, Tail.then_id _⟩
  natural _f := FibreMove.ext (Move.ext targets goals
    (_f.square.trans (Tail.then_id _).symm) ((lines.then_id _).trans (lines.id_then _).symm))

def realizedComma : Inverse (nativeRealization.roofPoint (comma targets goals s)) :=
  nativeRealization.retractPoint (SignatureNativeOneTargetFactorization.realizedPoint (goals s))
    (projectFibre targets goals natural s) (includeFibre targets goals s)
    (.reverse (.step (Nerve.transformationHomotopy (retarget targets goals natural s))))

private def targetContraction : Contraction (fibre (Nerve.identity Tail) s) :=
  ⟨⟨s, Tail.id s⟩, .step (Nerve.transformationHomotopy {
    component x := ⟨x.route, Tail.then_id _⟩
    natural f := FibreMove.ext (f.square.trans (Tail.then_id _).symm) })⟩

private def identityComparison :
    Transformation ((projection targets goals).comp (Nerve.identity Tail)) (projection targets goals) where
  component x := Tail.id x.tail
  natural _ := (Tail.then_id _).trans (Tail.id_then _).symm

/-- Quillen comparison for dropping the first factorization from
an arbitrary compatible tail category, via actual strict over-commas. -/
def realizedProjection : Inverse (nativeRealization.nerveFunctor.map (projection targets goals)) := by
  let F := projection targets goals
  let K := Nerve.identity Tail
  let change := identityComparison targets goals
  apply SignatureRelativeQuillenOverRealization.realizedInverse F K F change nativeRealization
  intro t
  let comparison := SignatureRelativeQuillenOverRealization.onFibre F K F change t
  let eqn := nativeRealization.pointNaturality comparison
  let C := SignatureSimplicialKanHomotopyCategory.category
  exact GuardedCarrierReflection.InvertibleSquare.top (eqn.trans (C.then_id _).symm)
    (realizedComma targets goals natural t) (nativeRealization.nervePoint (targetContraction t))
    ⟨C.id _, C.id_then _, C.id_then _⟩

end
end NatCubical.Glue.Sections.SignatureNativeOneTargetExtension
