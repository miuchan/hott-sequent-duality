import CubicalSignatureNativeCodeLineGeometry
import CubicalSignatureCodeIdentityMapPullback

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineCoherentChange

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context CodeIdentity)
open SignatureNativeAlgebraMaps (IdentityField)
open SignatureCodeIdentityMapCubes (Square squares restrict postStrict factor factor_unique factor_projection factor_restrict)
open SignatureAlgebraMapCubes (constant thenMap thenMap_restrict constant_restrict)

universe u

noncomputable section

variable {before source target : IdentityField.{u}} {first : Map before.base source.base}
  {base : Map source.base target.base} {rank : Nat}

/-- Whisker an arbitrary coherent comparison by the strict source square,
    retaining every point of its coherence cube. -/
def preStrict (previous : IdentityField.Square before source first) (cube : Square (source := source) (target := target) base rank) :
    Square (source := before) (target := target) (first.thenMap base) rank where
  lower := thenMap (constant previous.lower) cube.lower
  upper := thenMap (constant previous.upper) cube.upper
  path := thenMap (constant previous.lower) cube.path
  atFalse := by
    refine (thenMap_restrict (constant previous.lower) cube.path (CubeSub.close false)).trans ?_
    rw [constant_restrict, cube.atFalse]
    exact FamilyMap.equal_of_value_eq fun _ => rfl
  atTrue := by
    refine (thenMap_restrict (constant previous.lower) cube.path (CubeSub.close true)).trans ?_
    rw [constant_restrict, cube.atTrue]
    apply FamilyMap.equal_of_value_eq
    intro d point
    exact congrArg (fun member => cube.upper.value.apply (member, point.2))
      (congrArg (fun value => value.apply point.1) previous.commutes)

theorem preStrict_restrict (previous : IdentityField.Square before source first)
    (cube : Square (source := source) (target := target) base rank) {degree : Nat} (sub : CubeSub rank degree) :
    restrict (preStrict previous cube) sub = preStrict previous (restrict cube sub) :=
  Square.ext
    ((thenMap_restrict (constant previous.lower) cube.lower sub).trans
      (congrArg (fun one => thenMap one (SignatureAlgebraMapCubes.restrict cube.lower sub)) (constant_restrict _ _)))
    ((thenMap_restrict (constant previous.upper) cube.upper sub).trans
      (congrArg (fun one => thenMap one (SignatureAlgebraMapCubes.restrict cube.upper sub)) (constant_restrict _ _)))
    ((thenMap_restrict (constant previous.lower) cube.path sub.lift).trans
      (congrArg (fun one => thenMap one (SignatureAlgebraMapCubes.restrict cube.path sub.lift)) (constant_restrict _ _)))

section Change

variable {A B : Context.{u}} (left : Map A source.base) (right : Map B target.base) (next : Map A B)
  (agrees : left.thenMap base = next.thenMap right)
  (cube : Square (source := source) (target := target) base rank)

private def overBase {first next : Map before.base target.base} (same : first = next)
    (cube : Square (source := before) (target := target) first rank) : Square (source := before) (target := target) next rank :=
  cast (congrArg (fun base => Square (source := before) (target := target) base rank) same) cube

private theorem overBase_restrict {first next : Map before.base target.base} (same : first = next)
    (cube : Square (source := before) (target := target) first rank) {degree : Nat} (sub : CubeSub rank degree) :
    restrict (overBase same cube) sub = overBase same (restrict cube sub) := by
  cases same
  rfl

/-- Pull back both code lines along an external commutative square.
    The same original higher coherence is used at all generalized probes. -/
def pullBoth : Square (source := source.pull left) (target := target.pull right) next rank :=
  factor right next (overBase agrees (preStrict (source.projection left) cube))

theorem pullBoth_projects :
    postStrict (pullBoth left right next agrees cube) (target.projection right) =
      overBase agrees (preStrict (source.projection left) cube) :=
  factor_projection (source := source.pull left) (target := target) right next _

theorem pullBoth_unique (other : Square (source := source.pull left) (target := target.pull right) next rank)
    (reads : postStrict other (target.projection right) = overBase agrees (preStrict (source.projection left) cube)) :
    other = pullBoth left right next agrees cube :=
  factor_unique (source := source.pull left) (target := target) right next _ other reads

theorem pullBoth_restrict {degree : Nat} (sub : CubeSub rank degree) :
    restrict (pullBoth left right next agrees cube) sub = pullBoth left right next agrees (restrict cube sub) :=
  (factor_restrict (source := source.pull left) (target := target) right next _ sub).trans
    (congrArg (factor right next)
      ((overBase_restrict agrees (preStrict (source.projection left) cube) sub).trans
        (congrArg (overBase agrees) (preStrict_restrict (source.projection left) cube sub))))

end Change

/-- Simultaneous external reindexing acts on the entire comparison presheaf. -/
def pullBothMap {A B : Context.{u}} (left : Map A source.base) (right : Map B target.base) (next : Map A B)
    (agrees : left.thenMap base = next.thenMap right) :
    Map (squares (source := source) (target := target) base)
      (squares (source := source.pull left) (target := target.pull right) next) :=
  ⟨pullBoth left right next agrees, fun cube sub => pullBoth_restrict left right next agrees cube sub⟩
section Realized

open ConstructorIdentityIntegration (NamedLine)
open SignatureNativeCodeLineGeometry (Realized)

variable {X Y A B : Context.{u}} {oldType : CodeIdentity X} {newType : CodeIdentity Y}
  (old : Realized oldType) (new : Realized newType) (base : Map X Y)
  (left : Map A X) (right : Map B Y) (next : Map A B)

private theorem target_chart :
    squares (source := old.field.pull left) (target := new.field.pull right) next =
      squares (source := (old.reindex left).field) (target := (new.reindex right).field) next :=
  (congrArg (fun line : NamedLine A russellUniverse.{u} =>
    squares (source := ⟨A, line⟩) (target := new.field.pull right) next) (old.reindex_line left).symm).trans
      (congrArg (fun line : NamedLine B russellUniverse.{u} =>
        squares (source := (old.reindex left).field) (target := ⟨B, line⟩) next) (new.reindex_line right).symm)

/-- The coherent change uses the actual reindexed models obtained by
    classifying the pulled whole displayed families. -/
def realizedPullBoth (agrees : left.thenMap base = next.thenMap right) :
    Map (squares (source := old.field) (target := new.field) base)
      (squares (source := (old.reindex left).field) (target := (new.reindex right).field) next) :=
  cast (congrArg (Map (squares (source := old.field) (target := new.field) base))
    (target_chart old new left right next)) (pullBothMap (source := old.field) (target := new.field) (base := base) left right next agrees)

end Realized


end
end NatCubical.Glue.Sections.SignatureNativeCodeLineCoherentChange
