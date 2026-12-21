import CubicalPresheafSigmaBaseChange
import CubicalSignatureNativePrefixCodeLineEndpointReindex

namespace NatCubical.Glue.Sections.SignatureNativePrefixSigmaEndpoints

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

section Pairs

variable {A D : Context.{u}} (first : Fibrant.{u+1,u} A) (second : Fibrant.{u+1,u} first.family.total)

/-- Regroup a nested pair into the actual small dependent sum. -/
def pack : Map second.family.total (first.sigma second).family.total :=
  ⟨fun point => ⟨point.1.1, ⟨point.1.2, point.2⟩⟩, fun _ _ => rfl⟩

/-- The sum reads precisely the original nested pair. -/
abbrev unpack : Map (first.sigma second).family.total second.family.total :=
  (first.family.sigmaNested second.family).value

theorem unpack_pack {d : Nat} (point : second.family.total.At d) :
    (unpack first second).apply ((pack first second).apply point) = point :=
  rfl

theorem pack_unpack {d : Nat} (point : (first.sigma second).family.total.At d) :
    (pack first second).apply ((unpack first second).apply point) = point :=
  rfl

theorem pack_over :
    (pack first second).thenMap (first.sigma second).family.projection =
      second.family.projection.thenMap first.family.projection :=
  rfl

variable {first second} {next : Fibrant.{u+1,u} D} {body : Fibrant.{u+1,u} next.family.total}
  {change : Map A D}
  (head : FamilyMap first.family.projection next.family.projection change)
  (tail : FamilyMap second.family.projection body.family.projection head.value)

/-- Act on a dependent pair by the chosen higher map, including the first
    component that it reads in the target display. -/
def pairMap : FamilyMap (first.sigma second).family.projection (next.sigma body).family.projection change where
  value := ((unpack first second).thenMap tail.value).thenMap (pack next body)
  over point := (DependentSum.changeFamily head tail).over ((unpack first second).apply point)

theorem pairMap_reads :
    (pairMap head tail).value.thenMap (unpack next body) = (unpack first second).thenMap tail.value :=
  rfl

theorem pairMap_first :
    (pairMap head tail).value.thenMap ((unpack next body).thenMap body.family.projection) =
      ((unpack first second).thenMap second.family.projection).thenMap head.value :=
  Map.equal_of_apply_eq fun point => tail.over ((unpack first second).apply point)

theorem pairMap_preserves (headAt : head.Preserves first.kan next.kan) (tailAt : tail.Preserves second.kan body.kan) :
    (pairMap head tail).Preserves (first.sigma second).kan (next.sigma body).kan := by
  intro d box visible
  let sourceNested := first.family.sigmaNested second.family
  let into := next.family.sigmaNested body.family
  let mapped := pairMap head tail
  let nested := DependentSum.changeFamily head tail
  have boxes : into.mapBox (mapped.mapBox box) = nested.mapBox (sourceNested.mapBox box) := by
    apply Box.ext_components rfl rfl rfl
    intros
    rfl
  have before := first.family.sigmaKan_nested second.family first.kan second.kan box visible
  have after := next.family.sigmaKan_nested body.family next.kan body.kan (mapped.mapBox box) visible
  have moves := DependentSum.change_preserves head tail headAt tailAt (sourceNested.mapBox box) visible
  have nestedEq := (congrArg tail.value.apply before).trans
    (moves.trans (((DependentSum.composedKan next.kan body.kan).compose_equal boxes.symm _ _).trans after.symm))
  exact congrArg (pack next body).apply nestedEq

end Pairs

section Diagram

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {paths : Paths carrier}
  {S : Shape paths} (first : Endpoint S)

/-- The upper display of a dependent pair has the genuine total of the
    first display as its base. Its arrows preserve that dependency. -/
structure Over where
  family : ∀ X, Fibrant.{u+1,u} (first.family X).family.total
  change : ∀ {X Y} (f : C.Hom X Y),
    FamilyMap (family X).family.projection (family Y).family.projection (first.change f).value
  map_id : ∀ X, (change (C.id X)).value = Map.identityMap (family X).family.total
  map_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    (change (C.thenDo f g)).value = (change f).value.thenMap (change g).value

variable (second : Over first)

/-- The dependent sum of chosen endpoint displays, with strict maps at
    every old model arrow. -/
def sigma : Endpoint S where
  family X := (first.family X).sigma (second.family X)
  change f := pairMap (first.change f) (second.change f)
  map_id X := Map.equal_of_apply_eq fun point =>
    congrArg (fun map : Map (second.family X).family.total (second.family X).family.total =>
      (pack (first.family X) (second.family X)).apply
      (map.apply ((unpack (first.family X) (second.family X)).apply point))) (second.map_id X)
  map_comp {X _ Z} f g := Map.equal_of_apply_eq fun point =>
    congrArg (fun map : Map (second.family X).family.total (second.family Z).family.total =>
      (pack (first.family Z) (second.family Z)).apply
      (map.apply ((unpack (first.family X) (second.family X)).apply point))) (second.map_comp f g)

theorem sigma_reads {X Y : C.Obj} (f : C.Hom X Y) :
    ((sigma first second).change f).value.thenMap (unpack (first.family Y) (second.family Y)) =
      (unpack (first.family X) (second.family X)).thenMap (second.change f).value :=
  pairMap_reads (first.change f) (second.change f)

theorem sigma_first {X Y : C.Obj} (f : C.Hom X Y) :
    ((sigma first second).change f).value.thenMap
      ((unpack (first.family Y) (second.family Y)).thenMap (second.family Y).family.projection) =
    ((unpack (first.family X) (second.family X)).thenMap (second.family X).family.projection).thenMap
      (first.change f).value :=
  pairMap_first (first.change f) (second.change f)

/-- Pull back both actual components of the chosen sum along an evaluated
    arity. The equality includes the chosen Kan operation. -/
theorem family_reindex {A : Shape paths} (along : Morphism A S) (X : C.Obj) :
    ((sigma first second).family X).reindex (along.map X) =
      ((first.family X).reindex (along.map X)).sigma
        ((second.family X).reindex (((first.family X).family.reindexFamilyMap (along.map X)).value)) :=
  ((first.family X).sigma_reindex (second.family X) (along.map X)).symm

end Diagram

section Pullbacks

variable {B : Context.{u}} (old : Prefix B) {S : Shape old.paths}
  (first : Endpoint S) (second : Over first)

/-- Preservation of the chosen prior pullbacks by the actual upper total. -/
abbrev OverSupport :=
  ∀ {X Y Z : old.models.Obj} (a : old.models.Hom X Z) (b : old.models.Hom Y Z) (fib : old.Fibration b),
    TotalPullback (second.change a).value (second.change b).value
      (second.change (old.pullback a b fib).1.cone.left).value
      (second.change (old.pullback a b fib).1.cone.right).value

/-- The sum's total is the original nested total with its coordinates
    regrouped. Thus it retains both chosen legs of each old pullback. -/
def sigmaSupport (upper : OverSupport old first second) : EndpointSupport old (sigma first second) :=
  fun {_ _ _} a b fib => by
    let cone := (old.pullback a b fib).1.cone
    let sum := sigma first second
    let top := upper a b fib
    let reads := fun X => unpack (first.family X) (second.family X)
    let writes := fun X => pack (first.family X) (second.family X)
    have square : (sum.change cone.left).value.thenMap (sum.change a).value =
        (sum.change cone.right).value.thenMap (sum.change b).value :=
      (sum.map_comp cone.left a).symm.trans
        ((congrArg (fun f => (sum.change f).value) cone.square).trans (sum.map_comp cone.right b))
    let compare : Map ((sum.change b).value.pullback (sum.change a).value)
        ((second.change b).value.pullback (second.change a).value) :=
      ⟨fun point => ⟨((reads _).apply point.val.1, (reads _).apply point.val.2),
        congrArg (reads _).apply point.property⟩,
       fun point sub => Subtype.ext (Prod.ext ((reads _).natural point.val.1 sub) ((reads _).natural point.val.2 sub))⟩
    refine ⟨square, (compare.thenMap top.unpack).thenMap (writes cone.apex), ?_, ?_, ?_⟩
    · apply Map.equal_of_apply_eq
      intro d point
      exact congrArg (writes _).apply (congrArg (fun map => map.apply (compare.apply point)) top.unpack_left)
    · apply Map.equal_of_apply_eq
      intro d point
      exact congrArg (writes _).apply (congrArg (fun map => map.apply (compare.apply point)) top.unpack_right)
    · intro d point
      exact congrArg (writes _).apply (top.unpack_pair ((reads _).apply point))

end Pullbacks

end
end NatCubical.Glue.Sections.SignatureNativePrefixSigmaEndpoints
