import CubicalSignatureNativeUniformFaceLifting
import CubicalSignatureNativeUniformNameMotion

namespace NatCubical.Glue.Sections.SignatureNativePartialNameClassifier

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniformFaceLifting (Problem problems visible prescribed goals)
open SignatureNativeGuardedCellFilling (faceContext inclusion extend extend_over extend_on_face)
open SignatureNativeUniformNameMotion (LiftsUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)

universe u

noncomputable section

variable {S T : Context.{u}} (original : Map S T)

private abbrev whole {d : Nat} : Extent d := Extent.formula .top

private theorem all_whole {d e : Nat} (sub : CubeSub d e) : (whole (d := d)).holds sub := by
  rw [Extent.formula_holds]
  rfl

private theorem restricted_whole {d e : Nat} (sub : CubeSub d e) : (whole.pull sub) = whole :=
  Extent.ext_holds (fun next => ⟨fun _ => all_whole next, fun _ => all_whole (sub.thenDo next)⟩)

private def entire {d : Nat} (value : S.At d) : Partial S (whole (d := d)) where
  value sub _ := S.restrict value sub
  natural sub next _ _ := S.compose value sub next
  congruent same _ _ := S.congruent value same

private def totalAt {d : Nat} (value : S.At d) : Problem original d :=
  ⟨whole, ⟨.top, rfl⟩, original.apply value, entire value, fun sub _ => (original.natural value sub).symm⟩

private theorem totalAt_natural {d e : Nat} (s : S.At d) (sub : CubeSub d e) :
    (totalAt original s).pull sub = totalAt original (S.restrict s sub) := by
  apply Problem.ext (restricted_whole sub) (original.natural s sub)
  exact Partial.values_heq (restricted_whole sub) (fun next _ _ => (S.compose s sub next).symm)

/-- A whole name enters the classifier on the actual top face. -/
def totalName : Map S (faceContext (visible original)) where
  apply value := ⟨totalAt original value, all_whole CubeSub.identity⟩
  natural value sub := Subtype.ext (totalAt_natural original value sub)

def name : Map S (problems original) :=
  (totalName original).thenMap (inclusion (visible original))

/-- Forgetting the partial name retains exactly the original map. -/
theorem name_over : (name original).thenMap (goals original) = original :=
  Map.equal_of_apply_eq (fun _ => rfl)

private theorem total_read {d : Nat} (value : S.At d) :
    (prescribed original).apply ((totalName original).apply value) = value :=
  S.identity value

private theorem read_total {d : Nat} (point : (faceContext (visible original)).At d) :
    (totalName original).apply ((prescribed original).apply point) = point := by
  let top : point.val.extent.holds CubeSub.identity := point.property
  have extent : whole = point.val.extent :=
    Extent.ext_holds fun sub => ⟨fun _ => cube_left_identity sub ▸ point.val.extent.stable top sub, fun _ => all_whole sub⟩
  apply Subtype.ext
  apply Problem.ext extent ((point.val.over CubeSub.identity top).trans (T.identity point.val.goal))
  apply Partial.values_heq extent
  intro e sub _ active
  exact (point.val.wall.natural CubeSub.identity sub top (point.val.extent.stable top sub)).trans
    (point.val.wall.congruent
      (fun name valuation => congrArg (fun (probe : CubeSub d e) => (probe name).erase.eval valuation) (cube_left_identity sub))
      (point.val.extent.stable top sub) active)

/-- The named top face is exactly the original name domain. -/
def topIso : Iso S (faceContext (visible original)) where
  forward := totalName original
  backward := prescribed original
  backward_forward := total_read original
  forward_backward := read_total original

/-- Naming the full partial element lifts against all uniform
    original-face fillers, for any original map. -/
theorem liftsUniform : LiftsUniform (name original) := by
  intro E B over uniform onName request holds
  let boundary := (prescribed original).thenMap onName
  have boundary_over : boundary.thenMap over = (inclusion (visible original)).thenMap request := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun m => m.apply ((prescribed original).apply point)) holds).trans
      (congrArg (fun p => request.apply ((inclusion (visible original)).apply p)) (read_total original point))
  let result := extend (visible original) uniform request boundary boundary_over
  refine ⟨result, ?_, extend_over (visible original) uniform request boundary boundary_over⟩
  exact (congrArg (totalName original).thenMap
    (extend_on_face (visible original) uniform request boundary boundary_over)).trans
    (Map.equal_of_apply_eq fun value => congrArg onName.apply (total_read original value))

end
end NatCubical.Glue.Sections.SignatureNativePartialNameClassifier
