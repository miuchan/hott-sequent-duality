import CubicalSignatureNativeGuardedCellModels
import CubicalSignatureNativeGuardedCellCorners
import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCellModels

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters time)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedCellCorners (onePoint fixedRequest fixedChoices corner precompose)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}} {carrier : Functor C (SignatureNativeDependentSorts.category B)}
  {rule : Rule carrier} (source target : Model rule) (arrow : C.Hom source.old target.old)

set_option hygiene false in
local notation "S" => (rule.arity.space source.old)
set_option hygiene false in
local notation "D" => ((carrier.obj target.old).index.family.total)
set_option hygiene false in
local notation "U" => ((carrier.obj target.old).total.family.total)
set_option hygiene false in
local notation "πmap" => ((carrier.obj target.old).projection.value)
set_option hygiene false in
local notation "face" => (rule.arity.face source.old)

/-- The right index uses the same actual native lower map and actual computed source index. -/
def comparisonIndex : Map S D := (rule.index source.old).thenMap (carrier.map arrow).index.value

def comparisonBoundary : Map (faceContext face) U :=
  (rule.boundary source.old).thenMap (carrier.map arrow).total.value

theorem comparisonBoundary_over :
    (comparisonBoundary source target arrow).thenMap πmap =
      (inclusion face).thenMap (comparisonIndex source target arrow) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((carrier.map arrow).commutes_at ((rule.boundary source.old).apply point)).symm.trans
    (congrArg (carrier.map arrow).index.value.apply
      (congrArg (fun map => map.apply point) (rule.boundary_over source.old)))

def fromValue : Map S U := source.value.thenMap (carrier.map arrow).total.value

def toValue : Map S U := (rule.arity.change arrow).thenMap target.value

private theorem from_over : (fromValue source target arrow).thenMap πmap = comparisonIndex source target arrow :=
  Map.equal_of_apply_eq fun point =>
    ((carrier.map arrow).commutes_at (source.value.apply point)).symm.trans
      (congrArg (carrier.map arrow).index.value.apply (congrArg (fun map => map.apply point) source.over))

private theorem to_over : (toValue source target arrow).thenMap πmap = comparisonIndex source target arrow :=
  (congrArg (rule.arity.change arrow).thenMap target.over).trans (rule.index_natural arrow).symm

private theorem from_boundary :
    (inclusion face).thenMap (fromValue source target arrow) = comparisonBoundary source target arrow :=
  congrArg (fun map => map.thenMap (carrier.map arrow).total.value) source.onBoundary

private theorem to_boundary :
    (inclusion face).thenMap (toValue source target arrow) = comparisonBoundary source target arrow :=
  (congrArg (rule.arity.guardMap arrow).thenMap target.onBoundary).trans (rule.boundary_natural arrow).symm

/-- The literal space of possible result values at this strict prefix arrow and its old guard. -/
abbrev values : Context.{u} :=
  fixedChoices face πmap (comparisonIndex source target arrow) (comparisonBoundary source target arrow)
    (comparisonBoundary_over source target arrow)

private def namedValue (map : Map S U) (over : map.thenMap πmap = comparisonIndex source target arrow)
    (guard : (inclusion face).thenMap map = comparisonBoundary source target arrow) :
    Map onePoint.{u+1} (values source target arrow) where
  apply {d} _ := ⟨(PUnit.unit, (SignatureAlgebraMapCubes.forget S d).thenMap map), Subtype.ext (Prod.ext
    (congrArg (SignatureAlgebraMapCubes.forget S d).thenMap over) (congrArg (SignatureAlgebraMapCubes.forget (faceContext face) d).thenMap guard))⟩
  natural _ _ := Subtype.ext rfl

def sourceValue : Map onePoint.{u+1} (values source target arrow) :=
  namedValue source target arrow (fromValue source target arrow) (from_over source target arrow) (from_boundary source target arrow)

def targetValue : Map onePoint.{u+1} (values source target arrow) :=
  namedValue source target arrow (toValue source target arrow) (to_over source target arrow) (to_boundary source target arrow)

def two (V : Context.{u}) : Context.{u} where
  At d := Bool → V.At d
  restrict value sub := fun side => V.restrict (value side) sub
  identity value := funext fun side => V.identity (value side)
  compose value first next := funext fun side => V.compose (value side) first next
  congruent value _ _ same := funext fun side => V.congruent (value side) same

def endRead (V : Context.{u}) : Map (paths V) (two V) :=
  ⟨fun line side => (endpoint V side).apply line, fun line sub =>
    funext fun side => (endpoint V side).natural line sub⟩

def ends : Map onePoint.{u+1} (two (values source target arrow)) :=
  ⟨fun x side => if side then (targetValue source target arrow).apply x else (sourceValue source target arrow).apply x,
    fun x sub => funext fun side => by
      cases side
      · exact (sourceValue source target arrow).natural x sub
      · exact (targetValue source target arrow).natural x sub⟩

/-- The full preservation witnesses are a joint endpoint fibre in the literal guarded value presheaf. -/
abbrev witnesses : Context.{u} := (endRead (values source target arrow)).pullback (ends source target arrow)

abbrev read {rank : Nat} (witness : (witnesses source target arrow).At rank) :
    Map (Parameters S (rank+1)) U := witness.val.2.val.2

theorem read_index {rank : Nat} (witness : (witnesses source target arrow).At rank) :
    (read source target arrow witness).thenMap πmap =
      (SignatureAlgebraMapCubes.forget S (rank+1)).thenMap (comparisonIndex source target arrow) :=
  congrArg (fun value => value.val.1) witness.val.2.property

theorem read_boundary {rank : Nat} (witness : (witnesses source target arrow).At rank) :
    (precompose (inclusion face) U).apply (read source target arrow witness) =
      (SignatureAlgebraMapCubes.forget (faceContext face) (rank+1)).thenMap (comparisonBoundary source target arrow) :=
  congrArg (fun value => value.val.2) witness.val.2.property

theorem read_endpoint {rank : Nat} (witness : (witnesses source target arrow).At rank) (side : Bool) :
    (time S (CubeSub.close side)).thenMap (read source target arrow witness) =
      (SignatureAlgebraMapCubes.forget S rank).thenMap (if side then toValue source target arrow else fromValue source target arrow) := by
  have equal := congrArg (fun move => (move side).val.2) witness.property
  cases side <;> exact equal

theorem read_restrict {rank degree : Nat} (witness : (witnesses source target arrow).At rank)
    (sub : CubeSub rank degree) :
    read source target arrow ((witnesses source target arrow).restrict witness sub) =
      (time S sub.lift).thenMap (read source target arrow witness) :=
  rfl

def name {rank : Nat} (line : Map (Parameters S (rank+1)) U)
    (index : line.thenMap πmap = (SignatureAlgebraMapCubes.forget S (rank+1)).thenMap (comparisonIndex source target arrow))
    (boundary : (precompose (inclusion face) U).apply line =
      (SignatureAlgebraMapCubes.forget (faceContext face) (rank+1)).thenMap (comparisonBoundary source target arrow))
    (endsAt : ∀ side, (time S (CubeSub.close side)).thenMap line =
      (SignatureAlgebraMapCubes.forget S rank).thenMap (if side then toValue source target arrow else fromValue source target arrow)) :
    (witnesses source target arrow).At rank :=
  ⟨(PUnit.unit, ⟨(PUnit.unit, line), Subtype.ext (Prod.ext index boundary)⟩),
    funext fun side => by
      apply Subtype.ext
      apply Prod.ext
      · cases side <;> rfl
      · cases side
        · exact endsAt false
        · exact endsAt true⟩

theorem read_name {rank : Nat} (line : Map (Parameters S (rank+1)) U)
    (index : line.thenMap πmap = (SignatureAlgebraMapCubes.forget S (rank+1)).thenMap (comparisonIndex source target arrow))
    (boundary : (precompose (inclusion face) U).apply line =
      (SignatureAlgebraMapCubes.forget (faceContext face) (rank+1)).thenMap (comparisonBoundary source target arrow))
    (endsAt : ∀ side, (time S (CubeSub.close side)).thenMap line =
      (SignatureAlgebraMapCubes.forget S rank).thenMap (if side then toValue source target arrow else fromValue source target arrow)) :
    read source target arrow (name source target arrow line index boundary endsAt) = line := rfl

theorem name_read {rank : Nat} (witness : (witnesses source target arrow).At rank) :
    name source target arrow (read source target arrow witness) (read_index source target arrow witness)
      (read_boundary source target arrow witness) (read_endpoint source target arrow witness) = witness :=
  Subtype.ext (Prod.ext (by cases witness.val.1; rfl) (Subtype.ext (Prod.ext (by cases witness.val.2.val.1; rfl) rfl)))

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCellModels
