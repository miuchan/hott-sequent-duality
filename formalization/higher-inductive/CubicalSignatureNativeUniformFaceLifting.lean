import CubicalSignatureNativePrefixCoherentLoopLifting

namespace NatCubical.Glue.Sections.SignatureNativeUniformFaceLifting

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellFilling (faceContext inclusion extend extend_over extend_on_face)
open SignatureNativePrefixCoherentLoopLifting (FaceLifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

noncomputable section

variable {S T : Context.{u}} (projection : Map S T)

/-- A generalized cube of the actual presheaf of original lifting
    requests, retaining its full partial boundary. -/
structure Problem (d : Nat) where
  extent : Extent d
  allowed : Cofibrations.original.allows extent
  goal : T.At d
  wall : Partial S extent
  over : CubeLifting.OnCube projection goal wall

namespace Problem

variable {projection} {d e : Nat}

def pull (request : Problem projection d) (sub : CubeSub d e) : Problem projection e where
  extent := request.extent.pull sub
  allowed := Cofibrations.original.pull request.allowed sub
  goal := T.restrict request.goal sub
  wall := request.wall.pull sub
  over next visible := (request.over (sub.thenDo next) visible).trans (T.compose request.goal sub next).symm

theorem ext {first next : Problem projection d} (face : first.extent = next.extent)
    (goal : first.goal = next.goal) (walls : HEq first.wall next.wall) : first = next := by
  cases first
  cases next
  cases face
  cases goal
  cases walls
  rfl

end Problem

private theorem sameCube {d e : Nat} {first next : CubeSub d e} (same : first = next) : CubeEquivalent first next :=
  fun coordinate valuation => congrArg (fun (probe : CubeSub d e) => (probe coordinate).erase.eval valuation) same

private theorem pull_id {d : Nat} (point : Problem projection d) : point.pull CubeSub.identity = point := by
  have faces : point.extent.pull CubeSub.identity = point.extent := by
    apply Extent.ext_holds
    intro e sub
    change point.extent.holds (CubeSub.identity.thenDo sub) ↔ point.extent.holds sub
    rw [cube_left_identity]
  apply Problem.ext (first := point.pull CubeSub.identity) (next := point) faces (T.identity point.goal)
  apply Partial.values_heq faces
  intro e sub first next
  exact point.wall.congruent (sameCube (cube_left_identity sub)) first next

private theorem pull_comp {d e f : Nat} (point : Problem projection d) (sub : CubeSub d e) (next : CubeSub e f) :
    (point.pull sub).pull next = point.pull (sub.thenDo next) := by
  have faces := point.extent.pull_compose_extent sub next
  apply Problem.ext faces (T.compose point.goal sub next)
  apply Partial.values_heq faces
  intro r probe first last
  exact point.wall.congruent (sameCube (cube_compose sub next probe).symm) first last

private theorem pull_congruent {d e : Nat} (point : Problem projection d) {sub next : CubeSub d e}
    (same : CubeEquivalent sub next) : point.pull sub = point.pull next := by
  have faces := point.extent.pull_congruent_extent same
  apply Problem.ext faces (T.congruent point.goal same)
  apply Partial.values_heq faces
  intro r probe first last
  exact point.wall.congruent (same.after probe) first last

def problems : Context.{u} where
  At := Problem projection
  restrict := Problem.pull
  identity := pull_id projection
  compose := pull_comp projection
  congruent := fun {_ _} point {_ _} same => pull_congruent projection point same

def visible : CofibrantParameterFace Cofibrations.original (problems projection) where
  extent point := point.extent
  pull _ _ := rfl
  allows point := point.allowed
  test _ _ := Classical.propDecidable _

def goals : Map (problems projection) T := ⟨Problem.goal, fun _ _ => rfl⟩

def prescribed : Map (faceContext (visible projection)) S where
  apply point := point.val.wall.value CubeSub.identity point.property
  natural point sub := (point.val.wall.natural CubeSub.identity sub point.property (point.val.extent.stable point.property sub)).trans
    (point.val.wall.congruent (sameCube ((cube_left_identity sub).trans (cube_right_identity sub).symm))
      (point.val.extent.stable point.property sub) ((visible projection).stable point.property sub))

theorem prescribed_over : (prescribed projection).thenMap projection = (inclusion (visible projection)).thenMap (goals projection) :=
  Map.equal_of_apply_eq fun point => (point.val.over CubeSub.identity point.property).trans (T.identity point.val.goal)

variable (lifts : FaceLifts projection)

private def selected : Map (problems projection) S :=
  Classical.choose (lifts (visible projection) (prescribed projection) (goals projection) (prescribed_over projection))

private theorem selected_reads : (inclusion (visible projection)).thenMap (selected projection lifts) = prescribed projection :=
  (Classical.choose_spec (lifts (visible projection) (prescribed projection) (goals projection) (prescribed_over projection))).1

private theorem selected_over : (selected projection lifts).thenMap projection = goals projection :=
  (Classical.choose_spec (lifts (visible projection) (prescribed projection) (goals projection) (prescribed_over projection))).2

/-- One lift on the actual presheaf of all requests selects fillers
    simultaneously and makes their cubical naturality strict. -/
def uniform : UniformFillers (over := projection) Cofibrations.original where
  lifts face allowed goal wall fits :=
    let problem := (⟨face, allowed, goal, wall, fits⟩ : Problem projection _)
    ⟨(selected projection lifts).apply problem, congrArg (fun map => map.apply problem) (selected_over projection lifts),
      fun sub active => by
        have visibleAt : ((visible projection).extent (problem.pull sub)).holds CubeSub.identity := by
          change face.holds (sub.thenDo CubeSub.identity)
          rwa [cube_right_identity]
        exact ((selected projection lifts).natural problem sub).trans
          ((congrArg (fun map => map.apply ⟨problem.pull sub, visibleAt⟩) (selected_reads projection lifts)).trans
            (wall.congruent (sameCube (cube_right_identity sub)) visibleAt active))⟩
  natural allowed goal wall fits change _ :=
    (selected projection lifts).natural ⟨_, allowed, goal, wall, fits⟩ change

theorem uniform_iff : Nonempty (UniformFillers (over := projection) Cofibrations.original) ↔ FaceLifts projection :=
  ⟨fun ⟨uniform⟩ {_} face side goal fits => ⟨extend face uniform goal side fits, extend_on_face face uniform goal side fits,
    extend_over face uniform goal side fits⟩, fun lifts => ⟨uniform projection lifts⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeUniformFaceLifting
