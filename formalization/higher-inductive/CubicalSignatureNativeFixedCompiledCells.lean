import CubicalSignatureNativeCompiledAttachmentTower
import CubicalSignatureNativePrefixCellAttachmentCubes
import CubicalSignatureNativePrefixDirectedBaseChange
import CubicalSignatureNativePrefixCodeLineEmptyArity

namespace NatCubical.Glue.Sections.SignatureNativeFixedCompiledCells

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature)
open SignatureNativeRecursiveAlgebraMapSpaces (constantCube)
open SignatureNativeGuardRelativeAlgebraMaps (pre)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixCellAttachment (pushout seed cell over glue Cocone)
open SignatureNativePrefixCellAttachmentCubes (CubeBoundary cubeBoundaries relativeIso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u x y z

noncomputable section

variable {A : Context.{u}}

/-- The carrier already receives a map from the specified raw seed.
    This is the ordinary category under that object in the result slice. -/
structure Seeded (S : Object A) where
  carrier : Object A
  seed : Move S carrier

namespace Seeded

variable {S : Object A}

structure Arrow (X Y : Seeded S) where
  move : Move X.carrier Y.carrier
  keeps : X.seed.thenDo move = Y.seed

def original (S : Object A) : Seeded S :=
  ⟨S, Move.id S⟩

end Seeded

variable {S : Object A}

/-- A fixed arity and a fixed monic guard over the actual declared
    result. The written boundary is evaluated on the original seed. -/
structure FixedRule (S : Object A) where
  input : Object A
  guard : Object A
  includeGuard : Move guard input
  originalBoundary : Move guard S
  mono : Mono includeGuard.val

variable (rule : FixedRule S)

def boundary (X : Seeded S) : Move rule.guard X.carrier :=
  rule.originalBoundary.thenDo X.seed

theorem boundary_natural {X Y : Seeded S} (f : Seeded.Arrow X Y) :
    (boundary rule X).thenDo f.move = boundary rule Y :=
  congrArg rule.originalBoundary.thenDo f.keeps

structure Algebra where
  old : Seeded S
  operation : Move rule.input old.carrier
  agrees : rule.includeGuard.thenDo operation = boundary rule old

namespace Algebra

variable {rule}

structure Arrow (X Y : Algebra rule) where
  old : Seeded.Arrow X.old Y.old
  keeps : X.operation.thenDo old.move = Y.operation

end Algebra

section First

variable (X : Seeded S)

private theorem base_eq :
    (boundary rule X).val.thenMap X.carrier.project = rule.includeGuard.val.thenMap rule.input.project :=
  (boundary rule X).property.trans rule.includeGuard.property.symm

def attached : Object A :=
  ⟨pushout rule.includeGuard.val (boundary rule X).val, over rule.includeGuard.val (boundary rule X).val
    X.carrier.project rule.input.project (base_eq rule X)⟩

def unit : Move X.carrier (attached rule X) :=
  ⟨seed rule.includeGuard.val (boundary rule X).val, rfl⟩

def operation : Move rule.input (attached rule X) :=
  ⟨cell rule.includeGuard.val (boundary rule X).val, rfl⟩

theorem unit_mono : Mono (unit rule X).val :=
  SignatureNativePrefixCellAttachment.seed_mono rule.includeGuard.val (boundary rule X).val rule.mono

/-- For this fixed rule the first guarded attachment is already the
    complete free raw operation. -/
def free : Algebra rule :=
  ⟨⟨attached rule X, X.seed.thenDo (unit rule X)⟩, operation rule X,
    Subtype.ext (glue rule.includeGuard.val (boundary rule X).val).symm⟩

variable (target : Algebra rule) (incoming : Seeded.Arrow X target.old)

def cocone : Cocone rule.includeGuard.val (boundary rule X).val X.carrier.project rule.input.project target.old.carrier.project where
  onSeed := incoming.move.val
  onCell := target.operation.val
  seedOver := incoming.move.property
  cellOver := target.operation.property
  agrees := congrArg Subtype.val ((boundary_natural rule incoming).trans target.agrees.symm)

def extend : Algebra.Arrow (free rule X) target where
  old := {
    move := let named := Cocone.name rule.includeGuard.val (boundary rule X).val (base_eq rule X) (cocone rule X target incoming)
      ⟨named.value, Map.equal_of_apply_eq named.over⟩
    keeps := incoming.keeps }
  keeps := rfl

theorem extend_seed : (unit rule X).thenDo (extend rule X target incoming).old.move = incoming.move := rfl

theorem extend_cell : (operation rule X).thenDo (extend rule X target incoming).old.move = target.operation := rfl

theorem extend_unique (candidate : Algebra.Arrow (free rule X) target)
    (same : (unit rule X).thenDo candidate.old.move = incoming.move) :
    candidate = extend rule X target incoming := by
  have values : candidate.old.move.val = (extend rule X target incoming).old.move.val :=
    SignatureNativePrefixCellAttachment.ext rule.includeGuard.val (boundary rule X).val
      (congrArg Subtype.val same) (congrArg Subtype.val candidate.keeps)
  have moves : candidate.old.move = (extend rule X target incoming).old.move := Subtype.ext values
  cases candidate
  case mk old kept =>
    cases old
    case mk map keptSeed =>
      cases moves
      rfl

end First

section Cubes

variable (X Y : Seeded S)

/-- Whole carrier map cubes fixing the specified original seed. -/
def SeedMaps : Context.{u} where
  At d := {cube : (Space X.carrier.project Y.carrier.project).At d //
    (pre X.seed).apply cube = constantCube d Y.seed}
  restrict point sub := ⟨(Space X.carrier.project Y.carrier.project).restrict point.val sub,
    ((pre X.seed).natural point.val sub).symm.trans
      (congrArg (fun cube => (Space S.project Y.carrier.project).restrict cube sub) point.property)⟩
  identity point := Subtype.ext ((Space X.carrier.project Y.carrier.project).identity point.val)
  compose point first next := Subtype.ext ((Space X.carrier.project Y.carrier.project).compose point.val first next)
  congruent := fun {_ _} point {_ _} same =>
    Subtype.ext ((Space X.carrier.project Y.carrier.project).congruent point.val same)

variable {X Y}

/-- Whole strict algebra map cubes fix the original seed and the
    entire named operation at the same exterior clock. -/
def AlgebraMaps (first next : Algebra rule) : Context.{u} where
  At d := {cube : (SeedMaps first.old next.old).At d //
    (pre first.operation).apply cube.val = constantCube d next.operation}
  restrict point sub := ⟨(SeedMaps first.old next.old).restrict point.val sub,
    ((pre first.operation).natural point.val.val sub).symm.trans
      (congrArg (fun cube => (Space rule.input.project next.old.carrier.project).restrict cube sub) point.property)⟩
  identity point := Subtype.ext ((SeedMaps first.old next.old).identity point.val)
  compose point first next := Subtype.ext ((SeedMaps _ _).compose point.val first next)
  congruent := fun {_ _} point {_ _} same => Subtype.ext ((SeedMaps _ _).congruent point.val same)

variable (X) (target : Algebra rule)

private abbrev facesIso := relativeIso rule.includeGuard.val (boundary rule X).val
  X.carrier.project rule.input.project (base_eq rule X) target.old.carrier.project

private theorem cubes_agree {d : Nat} (cube : (SeedMaps X target.old).At d) :
    (pre (boundary rule X)).apply cube.val = (pre rule.includeGuard).apply (constantCube d target.operation) :=
  (congrArg (pre rule.originalBoundary).apply cube.property).trans
    (congrArg (constantCube d) target.agrees.symm)

private def faces {d : Nat} (cube : (SeedMaps X target.old).At d) :
    CubeBoundary rule.includeGuard.val (boundary rule X).val X.carrier.project rule.input.project target.old.carrier.project d :=
  ⟨cube.val, constantCube d target.operation, congrArg Subtype.val (cubes_agree rule X target cube)⟩

def readFree {d : Nat} (cube : (AlgebraMaps rule (free rule X) target).At d) :
    (SeedMaps X target.old).At d :=
  ⟨(pre (unit rule X)).apply cube.val.val, cube.val.property⟩

def nameFree {d : Nat} (cube : (SeedMaps X target.old).At d) :
    (AlgebraMaps rule (free rule X) target).At d := by
  let map := (facesIso rule X target).backward.apply (faces rule X target cube)
  have reads := (facesIso rule X target).forward_backward (faces rule X target cube)
  have seedRead : (pre (unit rule X)).apply map = cube.val := congrArg CubeBoundary.old reads
  have cellRead : (pre (operation rule X)).apply map = constantCube d target.operation := congrArg CubeBoundary.added reads
  exact ⟨⟨map, (congrArg (pre X.seed).apply seedRead).trans cube.property⟩, cellRead⟩

theorem read_nameFree {d : Nat} (cube : (SeedMaps X target.old).At d) : readFree rule X target (nameFree rule X target cube) = cube :=
  Subtype.ext (congrArg CubeBoundary.old ((facesIso rule X target).forward_backward (faces rule X target cube)))

theorem name_readFree {d : Nat} (cube : (AlgebraMaps rule (free rule X) target).At d) :
    nameFree rule X target (readFree rule X target cube) = cube := by
  have same : faces rule X target (readFree rule X target cube) = (facesIso rule X target).forward.apply cube.val.val :=
    CubeBoundary.ext rule.includeGuard.val (boundary rule X).val
      (first := faces rule X target (readFree rule X target cube))
      (next := (facesIso rule X target).forward.apply cube.val.val) rfl cube.property.symm
  exact Subtype.ext (Subtype.ext ((congrArg (facesIso rule X target).backward.apply same).trans
    ((facesIso rule X target).backward_forward cube.val.val)))

/-- The strictly free attachment preserves its whole universal
    property on parameterized maps, at every exterior degree. -/
def freeIso : Iso (AlgebraMaps rule (free rule X) target) (SeedMaps X target.old) where
  forward := ⟨readFree rule X target, fun cube sub => Subtype.ext ((pre (unit rule X)).natural cube.val.val sub)⟩
  backward := ⟨nameFree rule X target, fun cube sub => Subtype.ext (Subtype.ext
    ((facesIso rule X target).backward.natural (faces rule X target cube) sub))⟩
  backward_forward := name_readFree rule X target
  forward_backward := read_nameFree rule X target

end Cubes

section AlreadyAssigned

variable (target : Algebra rule)

/-- Since the arity is fixed, the assigned part after the first
    operation is the entire input of the next attaching square. -/
def reassignedIso :
    Iso (pushout (Map.identityMap rule.input.total) target.operation.val) target.old.carrier.total where
  forward := SignatureNativePrefixCellAttachment.descend (Map.identityMap rule.input.total) target.operation.val
    (Map.identityMap target.old.carrier.total) target.operation.val rfl
  backward := seed (Map.identityMap rule.input.total) target.operation.val
  backward_forward point := by
    induction point using Quot.ind with
    | mk point =>
      cases point with
      | inl old => rfl
      | inr input =>
        exact congrArg (fun map => map.apply input) (glue (Map.identityMap rule.input.total) target.operation.val)
  forward_backward _ := rfl

end AlreadyAssigned

section Continuity

open PrincipalMatching (DirectedStages)
open SignatureNativePrefixDirectedSlice (Chain Cocone)

def constantStages (stages : DirectedStages.{z}) (value : Context.{u}) : Chain.{z,u+1} stages where
  stage _ := value
  advance _ := Map.identityMap value
  identity _ := rfl
  compose _ _ _ := rfl

private def constantCone (stages : DirectedStages.{z}) (value : Context.{u}) :
    Cocone (constantStages stages value) value where
  maps _ := Map.identityMap value
  compatible _ := rfl

/-- Every nonempty directed carrier diagram has the literal constant
    family as the colimit of its fixed-domain evaluations. -/
def constantContinuity (stages : DirectedStages.{z}) (value : Context.{u}) :
    Iso (constantStages stages value).colimit value where
  forward := (constantCone stages value).factor
  backward := (constantStages stages value).inclusion stages.start
  backward_forward point := by
    obtain ⟨stage, original, rfl⟩ := (constantStages stages value).represented point
    obtain ⟨later, fromStart, fromStage⟩ := stages.upper stages.start stage
    exact ((constantStages stages value).inclusion_equal_iff (a := stages.start) (b := stage) original original).mpr
      ⟨later, fromStart, fromStage, rfl⟩
  forward_backward _ := rfl

theorem constantContinuity_reads (stages : DirectedStages.{z}) (value : Context.{u}) (stage : stages.Stage) :
    ((constantStages stages value).inclusion stage).thenMap (constantContinuity stages value).forward = Map.identityMap value :=
  (constantCone stages value).factor_inclusion stage

abbrev inputContinuity (stages : DirectedStages.{z}) := constantContinuity stages rule.input.total
abbrev guardContinuity (stages : DirectedStages.{z}) := constantContinuity stages rule.guard.total

end Continuity

section Compiled

open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativeCompiledAttachmentTower (rawSeed rawCell rawGuard rawAttached rawInclusion rawBoundary seedLeg cellLeg)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (compiled : Rule entry motion) (X : C.Obj)

/-- Freeze the actual environment and result of the compiled rule.
    Its canonical raw fixed signature uses the original input, guard,
    and boundary over the old seed. -/
def ofCompiled : FixedRule (rawSeed (entry := entry) X) where
  input := rawCell compiled X
  guard := rawGuard compiled X
  includeGuard := rawInclusion compiled X
  originalBoundary := rawBoundary compiled X
  mono := SignatureNativePrefixGuardedCellAttachment.guard_mono compiled X

abbrev compiledSeed := Seeded.original (rawSeed (entry := entry) X)

def compiledInputIso : Iso (rawCell compiled X).total (ofCompiled compiled X).input.total :=
  ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩

def compiledGuardIso : Iso (rawGuard compiled X).total (ofCompiled compiled X).guard.total :=
  ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩

theorem compiled_attachment : attached (ofCompiled compiled X) (compiledSeed (entry := entry) X) = rawAttached compiled X := rfl

theorem compiled_seed_leg :
    (unit (ofCompiled compiled X) (compiledSeed (entry := entry) X)).val = (seedLeg compiled X).val := rfl

theorem compiled_cell_leg :
    (operation (ofCompiled compiled X) (compiledSeed (entry := entry) X)).val = (cellLeg compiled X).val := rfl

end Compiled

section Obstruction

open SignatureNativePrefixCodeLineEmptyArity (emptyContext)

/-- A fixed inhabited guard cannot extend to a raw signature on every
    carrier of a slice. The empty carrier would have to receive its
    boundary map. -/
theorem ambient_fixed_guard_impossible (theory : Signature A) (guard : Object A)
    (constant : ∀ carrier, theory.guard.obj carrier = guard) {d : Nat} (inhabited : guard.total.At d) : False := by
  let empty : Object A := ⟨emptyContext, ⟨fun point => point.elim, fun point _ => point.elim⟩⟩
  let point : (theory.guard.obj empty).total.At d :=
    cast (congrArg (fun obj : Object A => obj.total.At d) (constant empty)).symm inhabited
  exact ((theory.boundary empty).val.apply point).elim

end Obstruction
end
end NatCubical.Glue.Sections.SignatureNativeFixedCompiledCells
