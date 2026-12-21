import CubicalSignatureNativeUniformNameMotion

namespace NatCubical.Glue.Sections.SignatureNativeStationaryNamedComparison

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniformNameMotion (LiftsUniform trajectory endpointRequest change_restriction)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap)

universe u

noncomputable section

variable {N C B E Q : Context.{u}} {project : Map E Q} {parameter : Map C Q}
  (initial : RelativeMapHomotopy parameter project) (over : Map C B)
  (visible : Map B (relativeEnds project)) (reads : over.thenMap visible = endpointRequest initial)
  (new : Map N C) (motion : RelativeMapHomotopy (new.thenMap over) over)
  (start : (motion.atEnd false).value = new)

include reads in
private def tracks : RelativeMapHomotopy (new.thenMap (endpointRequest initial)) (relativeEndsMap project) where
  line p := (trajectory initial).apply (motion.line p)
  natural p sub := ((trajectory initial).natural (motion.line p) sub.lift).trans
    (congrArg (trajectory initial).apply (motion.natural p sub))
  lineAt p := by
    let point := motion.line p
    have classifies : (relativeEndsMap project).apply ((trajectory initial).apply point) =
        (endpointRequest initial).apply point := RelativeEnds.ext project (initial.lineAt point) rfl
    exact classifies.trans ((congrArg (fun map => map.apply point) reads).symm.trans
      ((congrArg visible.apply (motion.lineAt p)).trans
        (((visible.natural (over.apply (new.apply p)) CubeSub.weaken).symm).trans
          (congrArg (fun map => (relativeEnds project).restrict (map.apply (new.apply p)) CubeSub.weaken) reads))))

private theorem tracks_end (side : Bool) : ((tracks initial over visible reads new motion).atEnd side).value =
    (motion.atEnd side).value.thenMap (trajectory initial) :=
  Map.equal_of_apply_eq fun p => (trajectory initial).natural (motion.line p) (CubeSub.close side)

include start reads in
/-- Moving the selected name back to its stationary comparison over
    the fixed endpoints suffices to repair the whole comparison, if the
    selected name lifts against uniform original-face fillers. -/
theorem repair (lifting : LiftsUniform new) (kan : Kan Cofibrations.original project)
    (fixed : (motion.atEnd true).value.thenMap (trajectory initial) =
      (new.thenMap (initial.atEnd false).value).thenMap (BrownMappingPaths.constant E)) :
    ∃ repaired : RelativeMapHomotopy parameter project,
      (∀ side, (repaired.atEnd side).value = (initial.atEnd side).value) ∧
      new.thenMap (trajectory repaired) =
        (new.thenMap (initial.atEnd false).value).thenMap (BrownMappingPaths.constant E) := by
  have lower := (tracks_end initial over visible reads new motion false).trans
    (congrArg (fun map => map.thenMap (trajectory initial)) start)
  obtain ⟨repaired, endpoints, named⟩ := change_restriction new initial
    (tracks initial over visible reads new motion) lower lifting kan
  exact ⟨repaired, endpoints, named.trans ((tracks_end initial over visible reads new motion true).trans fixed)⟩

end
end NatCubical.Glue.Sections.SignatureNativeStationaryNamedComparison
