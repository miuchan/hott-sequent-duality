import CubicalSignatureNativeRelativeKanBoxAlgebras
import CubicalSignatureNativeRelativeKanBoxContinuity
import CubicalSignatureNativePrefixOrdinalCellEvaluation

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanCompletion

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanBoxArity (boxes)
open SignatureNativePrefixRecursiveCellTower (Object Move Algebra Preserves)
open SignatureNativePrefixRecursiveCellTower.Ordinal (unit extend extend_preserves extend_seed extend_unique seedAt)
open SignatureNativeRelativeKanBoxSignature (signature firstStage)
open SignatureNativeRelativeKanBoxContinuity (BoxSupport history complete)
open SignatureNativeRelativeKanBoxAlgebras (Choices kan readChoices algebra fromKan preserved_fill)
open SignatureNativePrefixLoopPairLifting (Mono)
open PrincipalMatching

universe u

noncomputable section

variable {A : Context.{u}} (seed : Object A)

/-- All original relative Kan boxes are filled at the support ordinal.
    The process retains the original fixed result projection. -/
def completed : (history (firstStage seed)).Complete := complete (firstStage seed)

abbrev free : Algebra (signature A) := (completed seed).algebra

def chosen : Choices (free seed).carrier := readChoices (free seed)

def chosenKan : Kan Cofibrations.original (free seed).carrier.project := kan (chosen seed)

def seedUnit : Move seed (free seed).carrier := unit (SupportOrdinal.least (Support := BoxSupport.{u})) (completed seed)

private theorem transported_id_mono {prior next : Object A} (same : prior = next) :
    Mono ((same ▸ Move.id prior : Move prior next).val) := by
  cases same
  exact fun _ _ _ eq => eq

theorem seedUnit_mono : Mono (seedUnit seed).val := by
  intro d old new same
  have retained := (history (firstStage seed)).retained_mono (SupportOrdinal.start BoxSupport.{u}) d same
  unfold seedAt at retained
  exact transported_id_mono _ d
    (((history (firstStage seed)).advance (SupportOrdinal.least (Support := BoxSupport.{u})
      (SupportOrdinal.start BoxSupport.{u}))).monoBefore d retained)

variable {target : Algebra (signature A)} (incoming : Move seed target.carrier)

/-- Extend any old seed map into an algebra of chosen whole relative
    fillers. Every named filler is preserved by the resulting map. -/
def lift : Move (free seed).carrier target.carrier :=
  extend (SupportOrdinal.least (Support := BoxSupport.{u})) incoming (completed seed)

theorem lift_preserves : Preserves (signature A) (free seed) target (lift seed incoming) :=
  extend_preserves (SupportOrdinal.least (Support := BoxSupport.{u})) incoming (completed seed)

theorem lift_seed : (seedUnit seed).val.thenMap (lift seed incoming).val = incoming.val :=
  extend_seed (SupportOrdinal.least (Support := BoxSupport.{u})) incoming (completed seed)

theorem lift_filler {d : Nat} (box : (boxes (free seed).carrier).At d) :
    (lift seed incoming).val.apply ((chosen seed).fill.apply box) =
      (readChoices target).fill.apply ((SignatureNativeRelativeKanBoxArity.map (lift seed incoming)).apply box) :=
  preserved_fill (lift seed incoming) (lift_preserves seed incoming) box

theorem lift_unique (other : Move (free seed).carrier target.carrier)
    (preserves : Preserves (signature A) (free seed) target other)
    (onSeed : (seedUnit seed).val.thenMap other.val = incoming.val) : other = lift seed incoming :=
  extend_unique (SupportOrdinal.least (Support := BoxSupport.{u})) incoming (completed seed) other preserves onSeed

section Dependent

variable (projection : Move target.carrier (free seed).carrier)
  (projection_preserves : Preserves (signature A) target (free seed) projection)
  (overSeed : incoming.val.thenMap projection.val = (seedUnit seed).val)

include projection_preserves overSeed in
/-- A compatible seed lift gives a strict dependent section of the
    completed algebra. This section computes on every chosen whole box. -/
theorem lift_section : (lift seed incoming).thenDo projection = Move.id (free seed).carrier := by
  let chosen := lift seed incoming
  let S := signature A
  have composed : Preserves S (free seed) (free seed) (chosen.thenDo projection) := by
    change (free seed).operation.val.thenMap (chosen.val.thenMap projection.val) =
      (S.input.map (chosen.thenDo projection)).val.thenMap (free seed).operation.val
    exact (congrArg (fun (map : Map (S.input.obj (free seed).carrier).total target.carrier.total) =>
      map.thenMap projection.val) (lift_preserves seed incoming)).trans
      ((congrArg (S.input.map chosen).val.thenMap projection_preserves).trans
        (congrArg (fun (map : Move (S.input.obj (free seed).carrier) (S.input.obj (free seed).carrier)) =>
          map.val.thenMap (free seed).operation.val) (S.input.map_comp chosen projection)).symm)
  have onSeed : (seedUnit seed).val.thenMap (chosen.thenDo projection).val = (seedUnit seed).val :=
    (congrArg (fun map => map.thenMap projection.val) (lift_seed seed incoming)).trans overSeed
  have onIdentity : Preserves S (free seed) (free seed) (Move.id (free seed).carrier) := by
    change (free seed).operation.val = (S.input.map (Move.id (free seed).carrier)).val.thenMap (free seed).operation.val
    exact (congrArg (fun (map : Move (S.input.obj (free seed).carrier) (S.input.obj (free seed).carrier)) =>
      map.val.thenMap (free seed).operation.val) (S.input.map_id (free seed).carrier)).symm
  exact (lift_unique seed (seedUnit seed) (chosen.thenDo projection) composed onSeed).trans
    (lift_unique seed (seedUnit seed) (Move.id (free seed).carrier) onIdentity rfl).symm

end Dependent

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanCompletion
