import CubicalSignatureNativePrefixGuardRestrictionKan
import CubicalSignatureNativeGuardedCellMappingFibresKan
import CubicalSignatureNativePrefixGuardedEndpoints

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedMappingSections

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (forget time)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeGuardedCellModels (two endRead endReadKan)
open SignatureNativePrefixRelativeMapSpaces (Space atZero fromZero)
open SignatureNativePrefixGuardRestrictionKan (restriction guardIndex)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint)
open BrownMappingPathFibration (pullbackKan)

universe u x y

noncomputable section

section Geometry

variable {S E A : Context.{u}} (face : CofibrantParameterFace Cofibrations.original S)
  (index : Map S A) (over : Map E A) (boundary : Map (faceContext face) E)
  (agrees : boundary.thenMap over = (inclusion face).thenMap index)

/-- A section with exactly its written index and original guard. -/
structure Section where
  value : Map S E
  atIndex : value.thenMap over = index
  atGuard : (inclusion face).thenMap value = boundary

def constantBoundary : Map onePoint.{u+1} (Space (guardIndex face index) over) where
  apply {d} _ := ⟨(forget (faceContext face) d).thenMap boundary,
    congrArg (forget (faceContext face) d).thenMap agrees⟩
  natural _ _ := Subtype.ext rfl

abbrev Values := (restriction face index over).pullback (constantBoundary face index over boundary agrees)

abbrev valuesOver : Map (Values face index over boundary agrees) onePoint.{u+1} :=
  (restriction face index over).pullbackProjection (constantBoundary face index over boundary agrees)

/-- Relative guarded values form the actual Kan fibre of the restriction. -/
def valuesKan (chosen : Kan Cofibrations.original over) :
    Kan Cofibrations.original (valuesOver face index over boundary agrees) :=
  pullbackKan (restriction face index over) (constantBoundary face index over boundary agrees)
    (SignatureNativePrefixGuardRestrictionKan.kan face index over chosen)

variable (sectionValue : Section face index over boundary)

def point : Map onePoint.{u+1} (Values face index over boundary agrees) where
  apply {d} coordinate := ⟨(coordinate, ⟨(forget S d).thenMap sectionValue.value,
    congrArg (forget S d).thenMap sectionValue.atIndex⟩),
    Subtype.ext (congrArg (forget (faceContext face) d).thenMap sectionValue.atGuard)⟩
  natural _ _ := Subtype.ext rfl

variable (first next : Section face index over boundary)

def signed : Map onePoint.{u+1} (two (Values face index over boundary agrees)) where
  apply x side := if side then (point face index over boundary agrees next).apply x
    else (point face index over boundary agrees first).apply x
  natural x sub := funext fun side => by
    cases side
    · exact (point face index over boundary agrees first).natural x sub
    · exact (point face index over boundary agrees next).natural x sub

/-- The whole preservation space, including every higher relative
    homotopy between the two original guarded sections. -/
abbrev Witnesses :=
  (endRead (Values face index over boundary agrees)).pullback (signed face index over boundary agrees first next)

def witnessKan (chosen : Kan Cofibrations.original over) :
    Kan Cofibrations.original ((endRead _).pullbackProjection (signed face index over boundary agrees first next)) :=
  pullbackKan (endRead _) (signed face index over boundary agrees first next)
    (endReadKan (valuesOver face index over boundary agrees) (valuesKan face index over boundary agrees chosen))

section Cubes

variable {d : Nat} (witness : (Witnesses face index over boundary agrees first next).At d)

abbrev read : Map (SignatureAlgebraMapCubes.Parameters S (d+1)) E := witness.val.2.val.2.val

theorem read_index :
    (read face index over boundary agrees first next witness).thenMap over =
      (forget S (d+1)).thenMap index :=
  witness.val.2.val.2.property

theorem read_guard :
    (SignatureNativePrefixRelativeMapSpaces.parameterInclusion (inclusion face) (d+1)).thenMap
      (read face index over boundary agrees first next witness) = (forget (faceContext face) (d+1)).thenMap boundary :=
  congrArg Subtype.val witness.val.2.property

theorem read_end (side : Bool) :
    (time S (CubeSub.close side)).thenMap (read face index over boundary agrees first next witness) =
      (forget S d).thenMap (if side then next.value else first.value) := by
  have named := congrArg (fun values => (values side).val.2.val) witness.property
  cases side
  · exact named
  · exact named

theorem read_restrict {e : Nat} (sub : CubeSub d e) :
    read face index over boundary agrees first next
      ((Witnesses face index over boundary agrees first next).restrict witness sub) =
    (time S sub.lift).thenMap (read face index over boundary agrees first next witness) := rfl

end Cubes

def name {d : Nat} (line : Map (SignatureAlgebraMapCubes.Parameters S (d+1)) E)
    (atIndex : line.thenMap over = (forget S (d+1)).thenMap index)
    (guard : (SignatureNativePrefixRelativeMapSpaces.parameterInclusion (inclusion face) (d+1)).thenMap line =
      (forget (faceContext face) (d+1)).thenMap boundary)
    (ends : ∀ side, (time S (CubeSub.close side)).thenMap line = (forget S d).thenMap
      (if side then next.value else first.value)) :
    (Witnesses face index over boundary agrees first next).At d :=
  ⟨(PUnit.unit, ⟨(PUnit.unit, ⟨line, atIndex⟩), Subtype.ext guard⟩),
    funext fun side => Subtype.ext (Prod.ext (by cases side <;> rfl) (Subtype.ext (by
      cases side
      · exact ends false
      · exact ends true)))⟩

theorem name_read {d : Nat} (witness : (Witnesses face index over boundary agrees first next).At d) :
    name face index over boundary agrees first next (read face index over boundary agrees first next witness)
      (read_index face index over boundary agrees first next witness)
      (read_guard face index over boundary agrees first next witness)
      (read_end face index over boundary agrees first next witness) = witness :=
  Subtype.ext (Prod.ext (by cases witness.val.1; rfl)
    (Subtype.ext (Prod.ext (by cases witness.val.2.val.1; rfl) (Subtype.ext rfl))))

end Geometry

section Rule

open PrincipalMatching (SortCategory)
open RoofLocalization (Functor)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion}
  (source target : Model rule) (arrow : C.Hom source.old target.old)

abbrev output := (entry.family target.old).family.projection
abbrev guard := rule.originalArity.face source.old
abbrev index := (rule.result.map source.old).thenMap (D.change arrow)
abbrev boundary := (rule.boundary.map source.old).thenMap (entry.change arrow).value

theorem boundary_over :
    (boundary source target arrow).thenMap (output target) =
      (inclusion (guard source)).thenMap (index source target arrow) :=
  Map.equal_of_apply_eq fun point =>
    ((entry.change arrow).over ((rule.boundary.map source.old).apply point)).trans
      (congrArg (D.change arrow).apply (congrArg (fun map => (map.map source.old).apply point) rule.describes))

def pushSource : Section (guard source) (index source target arrow) (output target) (boundary source target arrow) where
  value := source.value.thenMap (entry.change arrow).value
  atIndex := Map.equal_of_apply_eq fun point =>
    ((entry.change arrow).over (source.value.apply point)).trans
      (congrArg (D.change arrow).apply (congrArg (fun map => map.apply point) source.over))
  atGuard := congrArg (fun map => map.thenMap (entry.change arrow).value) source.onBoundary

def pullTarget : Section (guard source) (index source target arrow) (output target) (boundary source target arrow) where
  value := (rule.input.change arrow).thenMap target.value
  atIndex := (congrArg (rule.input.change arrow).thenMap target.over).trans (rule.result.natural arrow).symm
  atGuard := (congrArg (fun map => map.thenMap target.value) (rule.includeGuard.natural arrow).symm).trans
    ((congrArg (rule.guard.change arrow).thenMap target.onBoundary).trans (rule.boundary.natural arrow).symm)

/-- A fixed earlier arrow in any guarded endpoint rule has its own actual
    relative space of coherent preservation equations. -/
abbrev GuardedWitnesses := Witnesses (guard source) (index source target arrow) (output target) (boundary source target arrow)
  (boundary_over source target arrow) (pushSource source target arrow) (pullTarget source target arrow)

def guardedWitnessKan :=
  witnessKan (guard source) (index source target arrow) (output target) (boundary source target arrow)
    (boundary_over source target arrow) (pushSource source target arrow) (pullTarget source target arrow) (entry.family target.old).kan

end Rule
end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedMappingSections
