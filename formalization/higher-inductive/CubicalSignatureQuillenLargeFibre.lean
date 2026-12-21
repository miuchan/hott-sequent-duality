import CubicalSignatureQuillenLargeSimplex
import CubicalSignatureSimplicialLocalToGlobalFibre

namespace SyntacticCwF.QuillenB.Large

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)
open NatCubical.Glue.Sections.SignatureSimplicialMappingObject (sample simplexMap)
open NatCubical.Glue.Sections.SignatureSimplicialDependentSections (pullMap)
open NatCubical.Glue.Sections.SignatureSimplicialFibreFromBaseVertex (strictFibre strictToHomotopy)
open NatCubical.Glue.Sections.SignatureSimplicialLocalToGlobalFibre (SimplexLocal realizedFibre)

universe u

variable {A B : SortCategory.{u,u}} (F : Functor A B)

abbrev baseNerve : Simplicial.Map (Simplicial.nerve (resolution F)) (Simplicial.nerve B) :=
  Simplicial.nerveMap (base F (Nerve.identity B))

variable (b : B.Obj)
local infixr:70 " ≫ " => B.thenDo

private abbrev strict := strictFibre (baseNerve F) (Simplicial.vertex b)

/-- The original strict over-comma maps to the actual pointwise
    fibre of the global resolution projection at the given vertex. -/
def strictVertexChart : Simplicial.Map (Simplicial.nerve (fibre F b)) (strict F b) where
  apply simplex := ⟨(Nerve.map (atVertex F (Nerve.identity B) b) simplex, PUnit.unit), rfl⟩
  natural shape simplex := Subtype.ext (Prod.ext (Nerve.map_restrict _ simplex shape) rfl)

private theorem baseRead {rank : Nat} (point : (strict F b).grade rank) (i : Fin (rank+1)) :
    (point.val.1.obj i).base = b :=
  congrArg (fun chain => chain.obj i) point.property

private def routeCast {S T U : B.Obj} (same : T = U) (route : B.Hom S T) : B.Hom S U :=
  same ▸ route

private theorem routeCast_heq {S T U : B.Obj} (same : T = U) (route : B.Hom S T) :
    HEq (routeCast same route) route := by cases same; rfl

private theorem routeSquare {S T P Q : B.Obj} (atStart : P = b) (atEnd : Q = b)
    {f : B.Hom S T} {g : B.Hom P Q} {lower : B.Hom S P} {upper : B.Hom T Q}
    (base : HEq g (B.id b)) (square : f ≫ upper = lower ≫ g) :
    f ≫ routeCast atEnd upper = routeCast atStart lower := by
  cases atStart
  cases atEnd
  cases eq_of_heq base
  exact square.trans (B.then_id _)

private theorem mapHEq {J : SortCategory.{0,0}} {K : SortCategory.{u,u}} {first next : Functor J K} (same : first = next)
    {i j : J.Obj} (f : J.Hom i j) : HEq (first.map f) (next.map f) := by
  cases same
  rfl

private def readVertex {rank : Nat} (point : (strict F b).grade rank) : Nerve.Simplex (fibre F b) rank where
  obj i := ⟨(point.val.1.obj i).source, routeCast (baseRead F b point i) (point.val.1.obj i).route⟩
  map {i j} arrow :=
    let actual := point.val.1.map arrow
    ⟨actual.source, routeSquare b (baseRead F b point i) (baseRead F b point j)
      (mapHEq point.property arrow) actual.square⟩
  map_id i := FibreMove.ext
    (congrArg (fun move : (resolution F).Hom (point.val.1.obj i) (point.val.1.obj i) => move.source) (point.val.1.map_id i))
  map_comp {i _j k} f g := FibreMove.ext
    (congrArg (fun move : (resolution F).Hom (point.val.1.obj i) (point.val.1.obj k) => move.source)
      (point.val.1.map_comp f g))

private theorem resolutionObjectExt {first next : (resolution F).Obj} (base : first.base = next.base)
    (source : first.source = next.source) (route : HEq first.route next.route) : first = next := by
  cases first
  cases next
  cases base
  cases source
  cases route
  rfl

private theorem chart_reads {rank : Nat} (point : (strict F b).grade rank) :
    (strictVertexChart F b).apply (readVertex F b point) = point := by
  apply Subtype.ext
  apply Prod.ext
  · have objects (i : Fin (rank+1)) :
        (Nerve.map (atVertex F (Nerve.identity B) b) (readVertex F b point)).obj i = point.val.1.obj i :=
      resolutionObjectExt F (baseRead F b point i).symm rfl (routeCast_heq _ _)
    exact Functor.ext_pointwise objects (fun {i j} arrow =>
      Move.heq (objects i) (objects j) (mapHEq point.property arrow).symm HEq.rfl)
  · exact (show (_ : PUnit) = _ from Subsingleton.elim _ _)

private theorem read_chart {rank : Nat} (simplex : Nerve.Simplex (fibre F b) rank) :
    readVertex F b ((strictVertexChart F b).apply simplex) = simplex := rfl

/-- The strict fibre is the whole nerve of the actual over-comma, with
    inverse that commutes on every original simplex. -/
def strictVertexChartInverse : Inverse (E := Simplicial.category) (strictVertexChart F b) := by
  have injective (rank : Nat) : Function.Injective ((strictVertexChart F b).apply (n := rank)) := by
    intro first next same
    exact (read_chart F b first).symm.trans ((congrArg (readVertex F b) same).trans (read_chart F b next))
  let back : Simplicial.Map (strict F b) (Simplicial.nerve (fibre F b)) :=
    { apply := readVertex F b
      natural := fun shape x => injective _
        ((chart_reads F b _).trans ((((strictVertexChart F b).natural shape (readVertex F b x)).trans
          (congrArg _ (chart_reads F b x))).symm)) }
  exact ⟨back, Simplicial.Map.ext (read_chart F b), Simplicial.Map.ext (chart_reads F b)⟩

/-- Yoneda for the actual simplicial representable, retaining its
    original map into the given nerve. -/
private theorem simplexSample {Y : Simplicial.{u}} {n : Nat} (map : Simplicial.Map
    (NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment.representable n) Y) :
    sample (map.apply ⟨Nerve.OrdinalMap.identity n⟩) = map := by
  apply Simplicial.Map.ext
  intro rank shape
  exact (map.natural shape.down ⟨Nerve.OrdinalMap.identity n⟩).symm

/-- Actual inversion of every over-comma transition gives the
    simplex-local criterion for the global resolution projection. -/
noncomputable def resolutionLocal
    (transitions : ∀ {first next : B.Obj} (edge : B.Hom first next),
      Inverse (nativeRealization.functor.map (Simplicial.nerveMap (transport F edge)))) :
    SimplexLocal (baseNerve F) := by
  intro n actual
  let simplex := actual.apply ⟨Nerve.OrdinalMap.identity n⟩
  have reads : sample (X := Simplicial.nerve B) simplex = actual := simplexSample actual
  rw [← reads]
  intro m shape
  let i : Fin (m+1) := 0
  let changed := Nerve.restrict simplex shape
  have named := realizedSimplexChange F simplex nativeRealization shape i
    (realizedVertexIntoSimplex F changed nativeRealization i (transitions (changed.map (lastArrow m i))))
    (realizedVertexIntoSimplex F simplex nativeRealization (shape.value i)
      (transitions (simplex.map (lastArrow n (shape.value i)))))
  exact named

/-- Native Quillen-B comparison for the global comma resolution.
    Every original over-comma maps to the chosen actual Kan homotopy
    fibre. All glue beyond the original weak transitions is constructed. -/
noncomputable def realizedCommaFibre
    (transitions : ∀ {first next : B.Obj} (edge : B.Hom first next),
      Inverse (nativeRealization.functor.map (Simplicial.nerveMap (transport F edge)))) :
    Inverse (nativeRealization.functor.map
      ((strictVertexChart F b).thenMap (strictToHomotopy (baseNerve F) (Simplicial.vertex b)))) := by
  let strictIso := strictVertexChartInverse F b
  exact nativeRealization.composed (nativeRealization.strictInverse _ strictIso.inv strictIso.forward_inv strictIso.inv_forward)
    (realizedFibre (baseNerve F) (Simplicial.vertex b) (resolutionLocal F transitions))

end SyntacticCwF.QuillenB.Large
