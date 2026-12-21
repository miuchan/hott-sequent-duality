import CubicalSignatureMarkedComma
import CubicalSignatureCocycleNerveInitiality

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.SignatureTransportCommaContraction

open RoofLocalization (Functor Transformation)
open GuardedCarrierReflection RoofNerves
open SignatureCocycleNerveInitiality (Contraction constant)

universe u v w x

variable {C : SortCategory.{u,v}} {D : SortCategory.{w,x}}
  (F : Functor C D) (d : D.Obj)

abbrev Comma := MarkedComma.category F d

/-- A new route into a functorially chosen target, strictly natural
    along every original comma move. -/
structure RouteLift (P : Functor C C) where
  route : ∀ X : MarkedComma.Object F d, D.Hom d (F.obj (P.obj X.model))
  natural : ∀ {X Y : MarkedComma.Object F d} (move : MarkedComma.Arrow X Y),
    D.thenDo (route X) (F.map (P.map move.val)) = route Y

namespace RouteLift

variable {F d} {P Q : Functor C C} (L : RouteLift F d P)

/-- Keep the original comma's strict arrow and replace its entire
    structure map by the specified natural route. -/
def functor : Functor (Comma F d) (Comma F d) where
  obj X := ⟨P.obj X.model, L.route X⟩
  map move := ⟨P.map move.val, L.natural move⟩
  map_id X := Subtype.ext (P.map_id X.model)
  map_comp first next := Subtype.ext (P.map_comp first.val next.val)

/-- An underlying natural map yields a literal comma transformation
    once its route has the prescribed endpoint. -/
def project (T : RouteLift F d Q) (map : Transformation P Q)
    (reads : ∀ X, D.thenDo (L.route X) (F.map (map.component X.model)) = T.route X) :
    Transformation L.functor T.functor where
  component X := ⟨map.component X.model, reads X⟩
  natural move := Subtype.ext (map.natural move.val)

/-- Read either endpoint of a natural path route. -/
def endpoint (map : Transformation P Q) : RouteLift F d Q where
  route X := D.thenDo (L.route X) (F.map (map.component X.model))
  natural {X Y} move :=
    (D.assoc _ _ _).trans
      ((congrArg (D.thenDo (L.route X)) ((F.map_comp _ _).symm.trans
        ((congrArg F.map (map.natural move.val).symm).trans (F.map_comp _ _)))).trans
        ((D.assoc _ _ _).symm.trans (congrArg (fun p => D.thenDo p (F.map (map.component Y.model))) (L.natural move))))

end RouteLift

variable {F d}

private def original : RouteLift F d (Nerve.identity C) :=
  ⟨MarkedComma.Object.route, fun move => move.property⟩

/-- The chosen signed realization need only supply arrows out of its
    center naturally in the receiving line. A third route condition
    is supplied later by the two actual path comparisons. -/
structure CenterChoice (F : Functor C D) (d : D.Obj) where
  center : MarkedComma.Object F d
  choose : ∀ X : MarkedComma.Object F d, C.Hom center.model X.model
  natural : ∀ {X Y : MarkedComma.Object F d} (move : MarkedComma.Arrow X Y),
    C.thenDo (choose X) move.val = choose Y

namespace CenterChoice

variable (chosen : CenterChoice F d)

def atCenter : RouteLift F d (Nerve.identity C) where
  route X := D.thenDo chosen.center.route (F.map (chosen.choose X))
  natural move :=
    (D.assoc _ _ _).trans (congrArg (D.thenDo chosen.center.route)
      ((F.map_comp _ _).symm.trans (congrArg F.map (chosen.natural move))))

/-- The chosen natural arrows commute with the structure routes by
    the exact definition of the new receiving routes. -/
def centerTransformation : Transformation (constant (Comma F d) (Comma F d) chosen.center) chosen.atCenter.functor where
  component X := ⟨chosen.choose X, rfl⟩
  natural {_ Y} move := Subtype.ext ((C.id_then (chosen.choose Y)).trans (chosen.natural move).symm)

end CenterChoice

variable (chosen : CenterChoice F d) (P : Functor C C)
  (e₀ e₁ : Transformation P (Nerve.identity C))

/-- Two paths from the chosen route to the given route, with an exact
    middle reading at every object. Naturality is included in each
    entire path route, including on the original strict refinements. -/
structure TwoPaths where
  first : RouteLift F d P
  next : RouteLift F d P
  start : ∀ X, (first.endpoint e₀).route X = chosen.atCenter.route X
  together : ∀ X, (next.endpoint e₀).route X = (first.endpoint e₁).route X
  finish : ∀ X, (next.endpoint e₁).route X = X.route

namespace TwoPaths

variable {chosen P e₀ e₁} (paths : TwoPaths chosen P e₀ e₁)

abbrev middle := (paths.first.endpoint e₁).functor

def firstLow : Transformation paths.first.functor chosen.atCenter.functor :=
  paths.first.project chosen.atCenter e₀ paths.start

def firstHigh : Transformation paths.first.functor paths.middle :=
  paths.first.project (paths.first.endpoint e₁) e₁ (fun _ => rfl)

def nextLow : Transformation paths.next.functor paths.middle :=
  paths.next.project (paths.first.endpoint e₁) e₀ paths.together

def nextHigh : Transformation paths.next.functor (Nerve.identity (Comma F d)) :=
  paths.next.project original e₁ paths.finish

/-- All five natural transformations induce actual simplicial
    homotopies, with ordinal restrictions, faces and degeneracies. -/
def contraction : Contraction (Comma F d) :=
  ⟨chosen.center,
    .trans (.reverse (.step (Nerve.transformationHomotopy paths.nextHigh)))
      (.trans (.step (Nerve.transformationHomotopy paths.nextLow))
        (.trans (.reverse (.step (Nerve.transformationHomotopy paths.firstHigh)))
          (.trans (.step (Nerve.transformationHomotopy paths.firstLow))
            (.reverse (.step (Nerve.transformationHomotopy chosen.centerTransformation))))))⟩

end TwoPaths

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.SignatureTransportCommaContraction
