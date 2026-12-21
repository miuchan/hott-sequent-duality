import CubicalSignatureNativePrefixArityLimits
import CubicalSignatureNativePrefixMatchingLimits

namespace NatCubical.Glue.Sections.SignatureNativePrefixShapePullbacks

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixMatchingLimits (Selected)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism indices totals external weaken)
open SignatureNativePrefixArityLimits (pathShape product pullback)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (applyPaths)
open OperationalHypercovers (Pullback)
open RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {X Y Z : C.Obj} {a : C.Hom X Z} {b : C.Hom Y Z}

/-- The actual source arity square over a selected prefix pullback. -/
abbrev AtPullback (S : Shape P) (cone : Pullback a b) :=
  TotalPullback (S.change a) (S.change b) (S.change cone.left) (S.change cone.right)

def index_pullback (selected : Selected carrier a b) :
    AtPullback (indices P) selected.cone := selected.atIndex

def total_pullback (selected : Selected carrier a b) :
    AtPullback (totals P) selected.cone := selected.atTotal

variable (cone : Pullback a b)

/-- A fixed external factor keeps its one common parameter in the pullback. -/
def external_pullback (K : Context.{u}) : AtPullback (external P K) cone where
  square := rfl
  unpack := (Map.identityMap K).pullbackProjection (Map.identityMap K)
  unpack_left := rfl
  unpack_right := Map.equal_of_apply_eq fun point => point.property.symm
  unpack_pair _ := rfl

def path_pullback {S : Shape P} (selected : AtPullback S cone) :
    AtPullback (pathShape S) cone where
  square := congrArg applyPaths selected.square
  unpack := applyPaths selected.unpack
  unpack_left := congrArg applyPaths selected.unpack_left
  unpack_right := congrArg applyPaths selected.unpack_right
  unpack_pair point := selected.unpack_pair point

section Product

variable {J : Type u} (part : J → Shape P) (selected : ∀ j, AtPullback (part j) cone)

private def coordinate {d : Nat}
    (point : (((product part).change b).pullback ((product part).change a)).At d) (j : J) :
    (((part j).change b).pullback ((part j).change a)).At d :=
  ⟨(point.val.1 j, point.val.2 j), congrFun point.property j⟩

/-- Each actual coordinate is paired by its original selected pullback. -/
def product_pullback : AtPullback (product part) cone where
  square := Map.equal_of_apply_eq fun point => funext fun j =>
    congrArg (fun map => map.apply (point j)) (selected j).square
  unpack := ⟨fun point j => (selected j).unpack.apply (coordinate part point j),
    fun point sub => funext fun j => (selected j).unpack.natural (coordinate part point j) sub⟩
  unpack_left := Map.equal_of_apply_eq fun point => funext fun j =>
    congrArg (fun map => map.apply (coordinate part point j)) (selected j).unpack_left
  unpack_right := Map.equal_of_apply_eq fun point => funext fun j =>
    congrArg (fun map => map.apply (coordinate part point j)) (selected j).unpack_right
  unpack_pair point := funext fun j => (selected j).unpack_pair (point j)

end Product

section Compatibility

variable {L R D : Shape P} (l : Morphism L D) (r : Morphism R D)
  (ls : AtPullback L cone) (rs : AtPullback R cone) (ds : AtPullback D cone)

private abbrev Source := ((pullback l r).change b).pullback ((pullback l r).change a)

private def leftProbe {d : Nat} (point : (Source (a := a) (b := b) l r).At d) :
    ((L.change b).pullback (L.change a)).At d :=
  ⟨(point.val.1.val.1, point.val.2.val.1), congrArg (fun read => read.val.1) point.property⟩

private def rightProbe {d : Nat} (point : (Source (a := a) (b := b) l r).At d) :
    ((R.change b).pullback (R.change a)).At d :=
  ⟨(point.val.1.val.2, point.val.2.val.2), congrArg (fun read => read.val.2) point.property⟩

include ds in
private theorem reads_match {d : Nat} (point : (Source (a := a) (b := b) l r).At d) :
    (r.map cone.apex).apply (rs.unpack.apply (rightProbe l r point)) =
      (l.map cone.apex).apply (ls.unpack.apply (leftProbe l r point)) := by
  apply ds.ext_at
  · calc
      _ = (r.map X).apply (point.val.1.val.2) :=
        (congrArg (fun map => map.apply (rs.unpack.apply (rightProbe l r point))) (r.natural cone.left)).trans
          (congrArg (r.map X).apply (congrArg (fun map => map.apply (rightProbe l r point)) rs.unpack_left))
      _ = (l.map X).apply (point.val.1.val.1) := point.val.1.property
      _ = _ :=
        ((congrArg (fun map => map.apply (ls.unpack.apply (leftProbe l r point))) (l.natural cone.left)).trans
          (congrArg (l.map X).apply (congrArg (fun map => map.apply (leftProbe l r point)) ls.unpack_left))).symm
  · calc
      _ = (r.map Y).apply (point.val.2.val.2) :=
        (congrArg (fun map => map.apply (rs.unpack.apply (rightProbe l r point))) (r.natural cone.right)).trans
          (congrArg (r.map Y).apply (congrArg (fun map => map.apply (rightProbe l r point)) rs.unpack_right))
      _ = (l.map Y).apply (point.val.2.val.1) := point.val.2.property
      _ = _ :=
        ((congrArg (fun map => map.apply (ls.unpack.apply (leftProbe l r point))) (l.natural cone.right)).trans
          (congrArg (l.map Y).apply (congrArg (fun map => map.apply (leftProbe l r point)) ls.unpack_right))).symm

/-- Literal compatibility with a third expression preserves the selected
    pullback whenever all three expressions preserve it. -/
def compatibility_pullback : AtPullback (pullback l r) cone where
  square := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point.val.1) ls.square)
    (congrArg (fun map => map.apply point.val.2) rs.square))
  unpack := ⟨fun point =>
      ⟨(ls.unpack.apply (leftProbe l r point), rs.unpack.apply (rightProbe l r point)),
        reads_match cone l r ls rs ds point⟩,
    fun point sub => Subtype.ext (Prod.ext (ls.unpack.natural (leftProbe l r point) sub)
      (rs.unpack.natural (rightProbe l r point) sub))⟩
  unpack_left := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply (leftProbe l r point)) ls.unpack_left)
    (congrArg (fun map => map.apply (rightProbe l r point)) rs.unpack_left))
  unpack_right := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply (leftProbe l r point)) ls.unpack_right)
    (congrArg (fun map => map.apply (rightProbe l r point)) rs.unpack_right))
  unpack_pair point := Subtype.ext (Prod.ext (ls.unpack_pair point.val.1) (rs.unpack_pair point.val.2))

end Compatibility

end
end NatCubical.Glue.Sections.SignatureNativePrefixShapePullbacks
