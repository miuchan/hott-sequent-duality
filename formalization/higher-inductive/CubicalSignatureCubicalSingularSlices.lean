import CubicalSignatureCubicalLeftMapsRealization
import CubicalSignatureNativeUniformFaceLifting
import CubicalSignatureSimplicialTrivialExtension

namespace NatCubical.Glue.Sections.SignatureCubicalSingularSlices

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureCubicalElementsAdjunction
  (elements elementMap singular singularMap transpose untranspose transpose_source transpose_target
    transpose_untranspose untranspose_transpose untranspose_source untranspose_target)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialTrivialExtension (Trivial)
open SignatureSimplicialFiltrationLifting (Filler Square)
open SignatureNativePrefixCoherentLoopLifting (FaceLifts)
open SignatureNativeGuardedCellFilling (inclusion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u
noncomputable section

section Slice

variable (B : Context.{u})

def unit : Map B (singular (elements B)) := transpose (Simplicial.Map.identity _)

theorem unit_natural {A : Context.{u}} (f : Map A B) :
    f.thenMap (unit B) = (unit A).thenMap (singularMap (elementMap f)) :=
  (transpose_source f (Simplicial.Map.identity _)).symm.trans (transpose_target (Simplicial.Map.identity _) (elementMap f))

variable {E : Simplicial.{u+1}} (q : Simplicial.Map E (elements B))

/-- The right adjoint in the slice uses the literal pullback along
    the unit at the original cubical base. -/
def right : Object B :=
  ⟨(singularMap q).pullback (unit B), (singularMap q).pullbackProjection (unit B)⟩

def rightKan (kan : SignatureSimplicialHorn.Kan q) :
    Kan Cofibrations.original (right B q).project :=
  BrownMappingPathFibration.pullbackKan (singularMap q) (unit B)
    (SignatureCubicalLeftMapsRealization.singularKan q kan)

variable {X : Object B}

abbrev SectionMap (X : Object B) :=
  { s : Simplicial.Map (elements X.total) E // s.thenMap q = elementMap X.project }

private theorem name_over (s : SectionMap B q X) :
    (transpose s.val).thenMap (singularMap q) = X.project.thenMap (unit B) :=
  (transpose_target s.val q).symm.trans
    ((congrArg transpose s.property).trans (transpose_source X.project (Simplicial.Map.identity _)))

def name (s : SectionMap B q X) : Move X (right B q) :=
  ⟨⟨fun x => ⟨(X.project.apply x, (transpose s.val).apply x),
    congrArg (fun m : Map X.total (singular (elements B)) => m.apply x) (name_over B q s)⟩,
      fun a sub => Subtype.ext (Prod.ext (X.project.natural a sub) ((transpose s.val).natural a sub))⟩, rfl⟩

private abbrev projection := (singularMap q).pullbackForget (unit B)

private theorem forget_over (move : Move X (right B q)) :
    (move.val.thenMap (projection B q)).thenMap (singularMap q) = X.project.thenMap (unit B) :=
  Map.equal_of_apply_eq fun x => (move.val.apply x).property.trans
    (congrArg (unit B).apply (congrArg (fun m => m.apply x) move.property))

def read (move : Move X (right B q)) : SectionMap B q X :=
  ⟨untranspose (move.val.thenMap (projection B q)),
    (untranspose_target (move.val.thenMap (projection B q)) q).symm.trans
      ((congrArg untranspose (forget_over B q move)).trans
        ((untranspose_source X.project (unit B)).trans
          (congrArg (elementMap X.project).thenMap (untranspose_transpose (Simplicial.Map.identity _)))))⟩

theorem read_name (s : SectionMap B q X) : read B q (name B q s) = s :=
  Subtype.ext (untranspose_transpose s.val)

theorem name_read (m : Move X (right B q)) : name B q (read B q m) = m := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d x
  exact Subtype.ext (Prod.ext (congrArg (fun v => v.apply x) m.property).symm
    (congrArg (fun v => v.apply x) (transpose_untranspose (m.val.thenMap (projection B q)))))

/-- The relative readback uses the actual base-fixed morphism at every
    probe, with no change of the simplicial domain. -/
theorem read_precompose {Y : Object B} (f : Move X Y) (s : Move Y (right B q)) :
    (read B q (f.thenDo s)).val = (elementMap f.val).thenMap (read B q s).val :=
  untranspose_source f.val (s.val.thenMap (projection B q))

end Slice

section Uniform

open BrownDenominators (UniformFillers)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeUniformFaceLifting (uniform)

variable {E B : Simplicial.{u+1}} (q : Simplicial.Map E B)

/-- The singular image of a simplicial trivial fibration supplies
    one full uniform cubical extension against all original faces. -/
def singularUniform (trivial : Trivial q) :
    UniformFillers (over := singularMap q) Cofibrations.original := by
  apply uniform
  intro K face side goal fits
  let inc := inclusion face
  have reads : (untranspose side).thenMap q = (elementMap inc).thenMap (untranspose goal) :=
    (untranspose_target side q).symm.trans ((congrArg untranspose fits).trans (untranspose_source inc goal))
  let fill := trivial (elementMap inc)
    (SignatureCubicalSimplexCoordinates.nerveMap_injective (fun _ _ _ same => Subtype.ext same))
    ⟨untranspose side, untranspose goal, reads⟩
  exact ⟨transpose fill.map,
    (transpose_source inc fill.map).symm.trans ((congrArg transpose fill.readsTop).trans (transpose_untranspose side)),
    (transpose_target fill.map q).symm.trans ((congrArg transpose fill.readsBottom).trans (transpose_untranspose goal))⟩

end Uniform
end
end NatCubical.Glue.Sections.SignatureCubicalSingularSlices
