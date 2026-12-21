import CubicalSignatureNativePrefixEndpointTotals
import CubicalSignatureNativePrefixResolutionDescent

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedEndpoints

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixRuleCompilation (arity guardShape guardInclusion)
open SignatureNativePrefixResolutionDescent (Guard Cover Overlap glue glue_reads enter enter_inclusion signed)
open SignatureNativePrefixSignedClockSystems (ClockCube Clause face boundary)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y z

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} (entry : Endpoint D) (motion : Motions entry)

/-- A guarded value may land in any interpreted small result family
    with an evaluated total and its own dependent result index. -/
structure Rule where
  profile : Context.{u}
  input : Shape P
  parameter : Morphism input (external P profile)
  face : Guard profile
  result : Morphism input D
  boundary : Morphism (guardShape input parameter face) (total entry motion)
  describes : boundary.thenMap (projection entry motion) = (guardInclusion input parameter face).thenMap result

namespace Rule

variable {entry motion} (rule : Rule entry motion)

abbrev guard := guardShape rule.input rule.parameter rule.face

abbrev includeGuard := guardInclusion rule.input rule.parameter rule.face

abbrev originalArity := arity rule.input rule.parameter rule.face

end Rule

/-- An actual guarded constructor value in the literal result family. -/
structure Model {entry : Endpoint D} {motion : Motions entry} (rule : Rule entry motion) where
  old : C.Obj
  value : Map (rule.input.space old) (entry.family old).family.total
  over : value.thenMap (entry.family old).family.projection = rule.result.map old
  onBoundary : (rule.includeGuard.map old).thenMap value = rule.boundary.map old

variable {entry motion} {rule : Rule entry motion}

/-- A strict model arrow has the original arrow and the equation
    preserving the actual guarded value. -/
structure Arrow (first next : Model rule) where
  old : C.Hom first.old next.old
  preserves : first.value.thenMap (entry.change old).value = (rule.input.change old).thenMap next.value

namespace Arrow

variable {first next last : Model rule}

theorem ext {firstArrow nextArrow : Arrow first next} (same : firstArrow.old = nextArrow.old) :
    firstArrow = nextArrow := by
  cases firstArrow
  cases nextArrow
  cases same
  rfl

theorem preserves_at (move : Arrow first next) {d : Nat} (point : (rule.input.space first.old).At d) :
    (entry.change move.old).value.apply (first.value.apply point) =
      next.value.apply ((rule.input.change move.old).apply point) :=
  congrArg (fun map => map.apply point) move.preserves

def id (model : Model rule) : Arrow model model where
  old := C.id model.old
  preserves := (congrArg model.value.thenMap (entry.map_id model.old)).trans
    (congrArg (fun map => map.thenMap model.value) (rule.input.change_id model.old)).symm

def thenMap (firstArrow : Arrow first next) (secondArrow : Arrow next last) : Arrow first last where
  old := C.thenDo firstArrow.old secondArrow.old
  preserves :=
    (congrArg first.value.thenMap (entry.map_comp firstArrow.old secondArrow.old)).trans
      ((congrArg (fun map => map.thenMap (entry.change secondArrow.old).value) firstArrow.preserves).trans
        ((congrArg (rule.input.change firstArrow.old).thenMap secondArrow.preserves).trans
          (congrArg (fun map => map.thenMap last.value)
            (rule.input.change_comp firstArrow.old secondArrow.old)).symm))

end Arrow

variable (rule)

def category : SortCategory where
  Obj := Model rule
  Hom := Arrow
  id := Arrow.id
  thenDo := Arrow.thenMap
  id_then f := Arrow.ext (C.id_then f.old)
  then_id f := Arrow.ext (C.then_id f.old)
  assoc f g h := Arrow.ext (C.assoc f.old g.old h.old)

def forget : Functor (category rule) C where
  obj model := model.old
  map move := move.old
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The extension keeps the earlier native carrier functor. The new
    guarded value lands in its independently evaluated result family. -/
abbrev earlierCarrier := (forget rule).comp carrier

section Faces

variable {K : Context.{u}} {S : Shape P} (parameter : Morphism S (external P K))
  (result : Morphism S D) {I : Type z} {full : Guard K} {faces : I → Guard K} (cover : Cover full faces)
  (pieces : ∀ i, Morphism (guardShape S parameter (faces i)) (total entry motion))
  (overlap : Overlap parameter pieces)
  (typed : ∀ i, (pieces i).thenMap (projection entry motion) = (guardInclusion S parameter (faces i)).thenMap result)

include typed in
private theorem glue_over :
    (glue parameter cover pieces overlap).thenMap (projection entry motion) =
      (guardInclusion S parameter full).thenMap result := by
  apply SignatureNativePrefixResolutionDescent.ext parameter cover
  intro i
  exact (congrArg (fun map => map.thenMap (projection entry motion)) (glue_reads parameter cover pieces overlap i)).trans
    ((typed i).trans
      (congrArg (fun map => map.thenMap result) (enter_inclusion parameter cover i)).symm)

/-- Glue actual checked faces in the arbitrary dependent result family,
    preserving the common output index and all full motions. -/
def compileBoundary : Rule entry motion where
  profile := K
  input := S
  parameter := parameter
  face := full
  result := result
  boundary := glue parameter cover pieces overlap
  describes := glue_over parameter result cover pieces overlap typed

theorem boundary_reads (i : I) :
    (enter parameter cover i).thenMap (compileBoundary parameter result cover pieces overlap typed).boundary = pieces i :=
  glue_reads parameter cover pieces overlap i

end Faces

section Signed

variable {n : Nat} {S : Shape P} (parameter : Morphism S (external P (ClockCube.{u} n))) (result : Morphism S D)
  (pieces : ∀ id : Clause n, Morphism (guardShape S parameter (face id.1 id.2)) (total entry motion))
  (overlap : Overlap parameter pieces)
  (typed : ∀ id, (pieces id).thenMap (projection entry motion) =
    (guardInclusion S parameter (face id.1 id.2)).thenMap result)

/-- Use the literal original signed cube boundary, also in rank zero. -/
def compileSigned : Rule entry motion :=
  compileBoundary parameter result (signed n) pieces overlap typed

theorem signed_face_reads (id : Clause n) :
    (enter parameter (signed n) id).thenMap (compileSigned parameter result pieces overlap typed).boundary = pieces id :=
  boundary_reads parameter result (signed n) pieces overlap typed id

end Signed
end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedEndpoints
