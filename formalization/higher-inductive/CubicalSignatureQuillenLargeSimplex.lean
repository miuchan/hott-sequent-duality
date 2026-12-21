import SyntacticCwFQuillenBFiniteSimplex
import CubicalSignatureSimplicialMappingObject

namespace SyntacticCwF.QuillenB.Large

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open NatCubical.Glue.Sections.SignatureSimplicialMappingObject (sample sample_restrict simplexMap)
open NatCubical.Glue.Sections.SignatureSimplicialDependentSections (pullback pullMap)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

universe u v w

/-- The same finite ordinal, in the universe of the native cubical
    models. The ordinary nerve still uses the original small ordinal. -/
private abbrev raisedOrdinal (n : Nat) : SortCategory.{u,u} where
  Obj := ULift.{u} (Fin (n+1))
  Hom a b := ULift.{u} (PLift (a.down ≤ b.down))
  id _ := ⟨⟨Nat.le_refl _⟩⟩
  thenDo first next := ⟨⟨Nat.le_trans first.down.down next.down.down⟩⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private def lowerOrdinal (n : Nat) : Functor (raisedOrdinal.{u} n) (Nerve.ordinal n) where
  obj := ULift.down
  map f := f.down
  map_id _ := rfl
  map_comp _ _ := rfl

private def liftIndex {m n : Nat} (index : Nerve.OrdinalMap m n) :
    Functor (Nerve.ordinal m) (raisedOrdinal.{u} n) where
  obj i := ⟨index.value i⟩
  map f := ⟨⟨index.mono f.down⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

variable {A B : SortCategory.{u,u}} (F : Functor A B) {n : Nat} (σ : Nerve.Simplex B n)
local infixr:70 " ≫ " => B.thenDo

private def ordinalOf {rank : Nat} (chain : Nerve.Simplex (raisedOrdinal.{u} n) rank) : Nerve.OrdinalMap rank n :=
  ⟨fun i => (chain.obj i).down, fun step => (chain.map ⟨step⟩).down.down⟩

private theorem ordinalOf_reads {rank : Nat} (chain : Nerve.Simplex (raisedOrdinal.{u} n) rank) :
    (ordinalOf chain).functor = chain.comp (lowerOrdinal n) :=
  Functor.ext_pointwise (fun _ => rfl) (fun {_ _} _ => heq_of_eq (Subsingleton.elim _ _))

private theorem ordinalOf_natural {p q : Nat} (shape : Nerve.OrdinalMap p q)
    (chain : Nerve.Simplex (raisedOrdinal.{u} n) q) :
    ordinalOf (Nerve.restrict chain shape) = shape.comp (ordinalOf chain) := rfl

private theorem objectHEq {J : SortCategory.{u,u}} {G : Functor J B}
    {first next : Object F G} (base : first.base = next.base) (source : first.source = next.source)
    (same : HEq first.route next.route) : first = next := by
  cases first
  cases next
  cases base
  cases source
  cases same
  rfl

/-- The literal simplicial inverse image of a chosen base simplex
    under the global comma resolution. -/
abbrev simplexPullback :=
  pullback (Simplicial.nerveMap (base F (Nerve.identity B))) (sample σ)

private abbrev liftedSimplex := (lowerOrdinal n).comp σ

private abbrev localTotal := total F (liftedSimplex σ)

private def toGlobal : Functor (localTotal F σ) (resolution F) :=
  reindex F (G := Nerve.identity B) (liftedSimplex σ)

private theorem chart_agrees {rank : Nat} (chain : Nerve.Simplex (localTotal F σ) rank) :
    Nerve.map (base F (Nerve.identity B)) (Nerve.map (toGlobal F σ) chain) =
      (sample (X := Simplicial.nerve B) σ).apply ⟨ordinalOf (Nerve.map (base F (liftedSimplex σ)) chain)⟩ :=
  congrArg (Functor.comp · σ) (ordinalOf_reads (Nerve.map (base F (liftedSimplex σ)) chain)).symm

/-- The nerve of the chosen finite base diagram is the actual
    strict inverse image chart of that simplex. -/
def simplexChart : Simplicial.Map (Simplicial.nerve (localTotal F σ)) (simplexPullback F σ) where
  apply chain :=
    ⟨(Nerve.map (toGlobal F σ) chain, ⟨ordinalOf (Nerve.map (base F (liftedSimplex σ)) chain)⟩),
      chart_agrees F σ chain⟩
  natural shape chain := Subtype.ext (Prod.ext
    (Nerve.map_restrict (toGlobal F σ) chain shape)
    (congrArg ULift.up (ordinalOf_natural shape (Nerve.map (base F (liftedSimplex σ)) chain))))

private def transportRoute {a b b' : B.Obj} (same : b = b') (route : B.Hom a b) : B.Hom a b' :=
  same ▸ route

private theorem transportRoute_heq {a b b' : B.Obj} (same : b = b') (route : B.Hom a b) :
    HEq (transportRoute same route) route := by
  cases same
  rfl

private theorem moveSquare {a a' b b' c c' : B.Obj} (first : b = b') (next : c = c')
    {f : B.Hom a a'} {g : B.Hom b c} {g' : B.Hom b' c'}
    {left : B.Hom a b} {right : B.Hom a' c}
    (read : HEq g g') (commutes : f ≫ right = left ≫ g) :
    f ≫ transportRoute next right = transportRoute first left ≫ g' := by
  cases first
  cases next
  cases eq_of_heq read
  exact commutes

private theorem mapHEq {J : SortCategory.{0,0}} {K : SortCategory.{u,u}} {first next : Functor J K} (same : first = next)
    {i j : J.Obj} (f : J.Hom i j) : HEq (first.map f) (next.map f) := by
  cases same
  rfl

private abbrev localBase {rank : Nat} (point : (simplexPullback F σ).grade rank) :=
  point.val.2.down

private theorem baseRead {rank : Nat} (point : (simplexPullback F σ).grade rank) (i : Fin (rank+1)) :
    (point.val.1.obj i).base = σ.obj ((localBase F σ point).value i) :=
  congrArg (fun chain => chain.obj i) point.property

private def readObject {rank : Nat} (point : (simplexPullback F σ).grade rank) (i : Fin (rank+1)) :
    (localTotal F σ).Obj :=
  ⟨⟨(localBase F σ point).value i⟩, (point.val.1.obj i).source,
    transportRoute (baseRead F σ point i) (point.val.1.obj i).route⟩

private def readSimplex {rank : Nat} (point : (simplexPullback F σ).grade rank) :
    Nerve.Simplex (localTotal F σ) rank where
  obj := readObject F σ point
  map {i j} edge :=
    let move := point.val.1.map edge
    ⟨(liftIndex (localBase F σ point)).map edge, move.source,
      moveSquare (baseRead F σ point i) (baseRead F σ point j) (mapHEq point.property edge) move.square⟩
  map_id i := Move.ext (Subsingleton.elim _ _)
    (congrArg (fun move : (total F (Nerve.identity B)).Hom (point.val.1.obj i) (point.val.1.obj i) => move.source)
      (point.val.1.map_id i))
  map_comp {i _j k} f g := Move.ext (Subsingleton.elim _ _)
    (congrArg (fun move : (total F (Nerve.identity B)).Hom (point.val.1.obj i) (point.val.1.obj k) => move.source)
      (point.val.1.map_comp f g))

private theorem chart_reads {rank : Nat} (point : (simplexPullback F σ).grade rank) :
    (simplexChart F σ).apply (readSimplex F σ point) = point := by
  apply Subtype.ext
  apply Prod.ext
  · have objects (i : Fin (rank+1)) :
        (Nerve.map (toGlobal F σ) (readSimplex F σ point)).obj i = point.val.1.obj i :=
      objectHEq F (baseRead F σ point i).symm rfl (transportRoute_heq _ _)
    exact Functor.ext_pointwise objects (fun {i j} arrow =>
      Move.heq (objects i) (objects j) (mapHEq point.property arrow).symm HEq.rfl)
  · rfl

private theorem read_chart {rank : Nat} (chain : Nerve.Simplex (localTotal F σ) rank) :
    readSimplex F σ ((simplexChart F σ).apply chain) = chain := by
  have objects (i : Fin (rank+1)) : (readSimplex F σ ((simplexChart F σ).apply chain)).obj i = chain.obj i :=
    objectHEq F rfl rfl
      (transportRoute_heq (baseRead F σ ((simplexChart F σ).apply chain) i) (chain.obj i).route)
  exact Functor.ext_pointwise objects (fun {i j} _ => Move.heq (objects i) (objects j) HEq.rfl HEq.rfl)

/-- The actual inverse of the full finite simplex-pullback chart
    commutes with every original simplicial operator. -/
def simplexChartInverse : Inverse (E := Simplicial.category) (simplexChart F σ) := by
  let compare := simplexChart F σ
  have injective (rank : Nat) : Function.Injective (compare.apply (n := rank)) := by
    intro first next same
    exact (read_chart F σ first).symm.trans ((congrArg (readSimplex F σ) same).trans (read_chart F σ next))
  let back : Simplicial.Map (simplexPullback F σ) (Simplicial.nerve (localTotal F σ)) :=
    { apply := readSimplex F σ
      natural := fun shape point => injective _
        ((chart_reads F σ _).trans (((compare.natural shape (readSimplex F σ point)).trans
          (congrArg _ (chart_reads F σ point))).symm)) }
  exact ⟨back, Simplicial.Map.ext (read_chart F σ), Simplicial.Map.ext (chart_reads F σ)⟩

/-- The actual map from a vertex over-comma nerve into the literal
    strict inverse image of the original base simplex. -/
def vertexIntoSimplex (i : Fin (n+1)) :=
  (Simplicial.nerveMap (atVertex F (liftedSimplex σ) ⟨i⟩)).thenMap (simplexChart F σ)

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

/-- A finite local piece of the homotopy-fibre comparison: every
    vertex over-comma realizes as this entire simplex preimage,
    when its actual transition to the terminal vertex is inverted. -/
def realizedVertexIntoSimplex (i : Fin (n+1))
    (changeInv : Inverse (eval.functor.map (Simplicial.nerveMap (transport F (σ.map (lastArrow n i)))))) :
    Inverse (eval.functor.map (vertexIntoSimplex F σ i)) := by
  let chart := simplexChartInverse F σ
  let final := (⟨Fin.last n⟩ : (raisedOrdinal.{u} n).Obj)
  let last (a : (raisedOrdinal.{u} n).Obj) : (raisedOrdinal.{u} n).Hom a final :=
    ⟨⟨Nat.le_of_lt_succ a.down.isLt⟩⟩
  exact eval.composed
    (realizedVertex F (liftedSimplex σ) ⟨i⟩ final last (fun _ _ => Subsingleton.elim _ _) eval changeInv)
    (eval.strictInverse _ chart.inv chart.forward_inv chart.inv_forward)

/-- A change of base simplex acts on its literal inverse image by
    the actual morphism of representable simplices. -/
def simplexChange {m : Nat} (shape : Nerve.OrdinalMap m n) :
    Simplicial.Map (simplexPullback F (Nerve.restrict σ shape)) (simplexPullback F σ) :=
  pullMap (Simplicial.nerveMap (base F (Nerve.identity B))) (simplexMap shape)
    (sample_restrict (X := Simplicial.nerve B) shape σ).symm

/-- The local comparison with a vertex commutes strictly with every
    original change of simplex, including degeneracies. -/
theorem vertexIntoSimplex_change {m : Nat} (shape : Nerve.OrdinalMap m n) (i : Fin (m+1)) :
    (vertexIntoSimplex F (Nerve.restrict σ shape) i).thenMap (simplexChange F σ shape) =
      vertexIntoSimplex F σ (shape.value i) := by
  apply Simplicial.Map.ext
  intro rank chain
  apply Subtype.ext
  exact Prod.ext rfl rfl

/-- Both vertex comparisons identify this actual change of simplex
    inverse images as an inverted map, with finite degree arbitrary. -/
def realizedSimplexChange {m : Nat} (shape : Nerve.OrdinalMap m n) (i : Fin (m+1))
    (first : Inverse (eval.functor.map (vertexIntoSimplex F (Nerve.restrict σ shape) i)))
    (next : Inverse (eval.functor.map (vertexIntoSimplex F σ (shape.value i)))) :
    Inverse (eval.functor.map (simplexChange F σ shape)) := by
  let S := eval.functor
  let firstMap := vertexIntoSimplex F (Nerve.restrict σ shape) i
  let nextMap := vertexIntoSimplex F σ (shape.value i)
  let changeMap := simplexChange F σ shape
  have reads : T.thenDo (S.map firstMap) (S.map changeMap) = S.map nextMap :=
    (S.map_comp firstMap changeMap).symm.trans (congrArg S.map (vertexIntoSimplex_change F σ shape i))
  exact InvertibleSquare.bottom ((T.then_id (S.map nextMap)).trans reads.symm)
    first ⟨_, T.id_then _, T.id_then _⟩ next

end SyntacticCwF.QuillenB.Large
