import CubicalSignatureNativePrefixRecursiveCellTower
import CubicalSignatureNativePrefixSliceSequence

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixSliceSequence (Chain Over SliceCocone)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}}

namespace Endofunctor

theorem map_comp_val (F : Endofunctor A) {X Y Z : Object A} (f : Move X Y) (g : Move Y Z) :
    (F.map (f.thenDo g)).val = (F.map f).val.thenMap (F.map g).val :=
  congrArg Subtype.val (F.map_comp f g)

end Endofunctor

/-- A sequence of actual objects and arrows in the same raw slice. -/
structure Sequence (A : Context.{u}) where
  stage : Nat → Object A
  step : ∀ n, Move (stage n) (stage (n+1))

namespace Sequence

variable (original : Sequence A)

def chain : Chain := ⟨fun n => (original.stage n).total, fun n => (original.step n).val⟩

def over : Over original.chain A := ⟨fun n => (original.stage n).project, fun n => (original.step n).property⟩

def colimit : Object A := ⟨original.chain.colimit, original.over.projection⟩

def leg (n : Nat) : Move (original.stage n) original.colimit :=
  ⟨original.chain.inclusion n, original.over.inclusion_projection n⟩

theorem leg_step (n : Nat) : (original.step n).thenDo (original.leg (n+1)) = original.leg n :=
  Subtype.ext (original.chain.inclusion_next n)

def map (F : Endofunctor A) : Sequence A where
  stage n := F.obj (original.stage n)
  step n := F.map (original.step n)

variable {original} {target : Object A}

structure Cone where
  maps : ∀ n, Move (original.stage n) target
  successor : ∀ n, (original.step n).val.thenMap (maps (n+1)).val = (maps n).val

namespace Cone

variable (data : Cone (original := original) (target := target))

private def sliced : SliceCocone original.over target.project (Map.identityMap A) :=
  ⟨⟨fun n => (data.maps n).val, data.successor⟩, fun n => (data.maps n).property⟩

def factor : Move original.colimit target :=
  ⟨data.sliced.factor.value, Map.equal_of_apply_eq data.sliced.factor.over⟩

theorem reads (n : Nat) : (original.leg n).val.thenMap data.factor.val = (data.maps n).val :=
  data.sliced.factor_inclusion n

end Cone

variable (original) (F : Endofunctor A)

def comparisonCone : Cone (original := original.map F) (target := F.obj original.colimit) where
  maps n := F.map (original.leg n)
  successor n := (F.map_comp_val (original.step n) (original.leg (n+1))).symm.trans
    (congrArg (fun move => (F.map move).val) (original.leg_step n))

/-- This is the actual colimit-to-evaluated comparison. An inverse
    becomes a preservation witness only when it inverts this map. -/
abbrev comparison : Move (original.map F).colimit (F.obj original.colimit) :=
  (comparisonCone original F).factor

structure Continuous where
  iso : Iso (original.map F).colimit.total (F.obj original.colimit).total
  reads : iso.forward = (comparison original F).val

namespace Continuous

variable {original F} (known : Continuous original F)

theorem forward_stage (n : Nat) :
    ((original.map F).leg n).val.thenMap known.iso.forward = (F.map (original.leg n)).val :=
  (congrArg ((original.map F).leg n).val.thenMap known.reads).trans ((comparisonCone original F).reads n)

def inverse : Move (F.obj original.colimit) (original.map F).colimit :=
  ⟨known.iso.backward, Map.equal_of_apply_eq fun point =>
    (congrArg (fun name => name.apply (known.iso.backward.apply point))
      ((congrArg (fun map => map.thenMap (F.obj original.colimit).project) known.reads).trans
        (comparison original F).property)).symm.trans
      (congrArg (F.obj original.colimit).project.apply (known.iso.forward_backward point))⟩

theorem inverse_stage (n : Nat) :
    (F.map (original.leg n)).val.thenMap known.inverse.val = ((original.map F).leg n).val := by
  apply Map.equal_of_apply_eq
  intro d point
  let stage := ((original.map F).leg n).val.apply point
  let named := (F.map (original.leg n)).val.apply point
  have reads : known.iso.forward.apply stage = named :=
    congrArg (fun map => map.apply point) (forward_stage known n)
  change known.iso.backward.apply named = stage
  exact (congrArg known.iso.backward.apply reads).symm.trans (known.iso.backward_forward stage)

include known in
theorem ext {T : Context.{u}} {first next : Map (F.obj original.colimit).total T}
    (onStages : ∀ n, (F.map (original.leg n)).val.thenMap first = (F.map (original.leg n)).val.thenMap next) :
    first = next := by
  have overColimit : known.iso.forward.thenMap first = known.iso.forward.thenMap next := by
    apply (original.map F).chain.ext
    intro n
    exact (congrArg (fun move => move.thenMap first) (forward_stage known n)).trans
      ((onStages n).trans (congrArg (fun move => move.thenMap next) (forward_stage known n)).symm)
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg first.apply (known.iso.forward_backward point)).symm.trans
    ((congrArg (fun map => map.apply (known.iso.backward.apply point)) overColimit).trans
      (congrArg next.apply (known.iso.forward_backward point)))

end Continuous
end Sequence

variable (theory : Signature A) (start : Object A)

def series : Sequence A where
  stage := carrierAt theory start
  step := step theory start

abbrev final := (series theory start).colimit
abbrev includeStage := (series theory start).leg

/-- Only the evaluations on the actual generated chain are used by
    this strict free algebra theorem. -/
structure Continuity where
  inputs : (series theory start).Continuous theory.input
  guards : (series theory start).Continuous theory.guard

variable (law : Continuity theory start)

/-- The operations installed at finite stages are compatible when read
    into the carrier colimit, even before continuity of arities is proved. -/
def operationCone : Sequence.Cone (original := (series theory start).map theory.input) (target := final theory start) where
  maps n := (installed theory start n).thenDo (includeStage theory start (n+1))
  successor n :=
    (congrArg (fun map => map.thenMap (includeStage theory start (n+2)).val) (installed_step theory start n)).trans
      (congrArg (installed theory start n).val.thenMap ((series theory start).chain.inclusion_next (n+1)))

def finalOperation : Move (theory.input.obj (final theory start)) (final theory start) :=
  law.inputs.inverse.thenDo (operationCone theory start).factor

theorem operation_reads (n : Nat) :
    (theory.input.map (includeStage theory start n)).val.thenMap (finalOperation theory start law).val =
      (installed theory start n).val.thenMap (includeStage theory start (n+1)).val :=
  (congrArg (fun map => map.thenMap (operationCone theory start).factor.val) (law.inputs.inverse_stage n)).trans
    ((operationCone theory start).reads n)

private theorem final_agrees :
    (theory.includeGuard (final theory start)).val.thenMap (finalOperation theory start law).val =
      (theory.boundary (final theory start)).val := by
  apply law.guards.ext
  intro n
  exact (congrArg (fun map => map.thenMap (finalOperation theory start law).val)
    (theory.guard_natural (includeStage theory start n))).trans
      ((congrArg (theory.includeGuard (carrierAt theory start n)).val.thenMap (operation_reads theory start law n)).trans
        ((congrArg (fun map => map.thenMap (includeStage theory start (n+1)).val) (installed_guard theory start n)).trans
          ((congrArg (theory.boundary (carrierAt theory start n)).val.thenMap ((series theory start).chain.inclusion_next n)).trans
            (theory.boundary_natural (includeStage theory start n)).symm)))

/-- The colimit bears the original recursively defined guarded
    operation, with its exact restriction on the guard. -/
def freeAlgebra : Algebra theory := ⟨final theory start, finalOperation theory start law, final_agrees theory start law⟩

def Preserves (first next : Algebra theory) (map : Move first.carrier next.carrier) : Prop :=
  first.operation.val.thenMap map.val = (next.evaluate map).val

variable {target : Algebra theory} (incoming : Move start target.carrier)

private def evaluationCone : Sequence.Cone (original := series theory start) (target := target.carrier) where
  maps n := evaluateAt incoming n
  successor := evaluate_step incoming

def extend : Move (final theory start) target.carrier := (evaluationCone theory start incoming).factor

theorem extend_reads (n : Nat) : (includeStage theory start n).val.thenMap (extend theory start incoming).val =
    (evaluateAt incoming n).val :=
  (evaluationCone theory start incoming).reads n

theorem extend_seed : (includeStage theory start 0).val.thenMap (extend theory start incoming).val = incoming.val :=
  extend_reads theory start incoming 0

theorem extend_preserves : Preserves theory (freeAlgebra theory start law) target (extend theory start incoming) := by
  apply law.inputs.ext
  intro n
  have composed : (includeStage theory start n).thenDo (extend theory start incoming) = evaluateAt incoming n :=
    Subtype.ext (extend_reads theory start incoming n)
  have comparison := (theory.input.map_comp_val (includeStage theory start n) (extend theory start incoming)).symm.trans
    (congrArg (fun move => (theory.input.map move).val) composed)
  exact (congrArg (fun map => map.thenMap (extend theory start incoming).val) (operation_reads theory start law n)).trans
    ((congrArg (installed theory start n).val.thenMap (extend_reads theory start incoming (n+1))).trans
      ((evaluate_operation incoming n).trans (congrArg (fun move => move.thenMap target.operation.val) comparison).symm))

variable (candidate : Move (final theory start) target.carrier)
  (preserved : Preserves theory (freeAlgebra theory start law) target candidate)
  (agrees : (includeStage theory start 0).val.thenMap candidate.val = incoming.val)

include preserved agrees in
private theorem every_stage (n : Nat) :
    (includeStage theory start n).val.thenMap candidate.val = (evaluateAt incoming n).val := by
  induction n with
  | zero => exact agrees
  | succ n ih =>
    apply stage_ext (theory := theory) (start := start) n
    · exact (congrArg (fun move => move.thenMap candidate.val) ((series theory start).chain.inclusion_next n)).trans
        (ih.trans (evaluate_step incoming n).symm)
    · have old : (includeStage theory start n).thenDo candidate = evaluateAt incoming n := Subtype.ext ih
      exact (congrArg (fun move => move.thenMap candidate.val) (operation_reads theory start law n)).symm.trans
        ((congrArg (theory.input.map (includeStage theory start n)).val.thenMap preserved).trans
          ((congrArg (fun move => move.thenMap target.operation.val)
            ((theory.input.map_comp_val (includeStage theory start n) candidate).symm.trans
              (congrArg (fun move => (theory.input.map move).val) old))).trans (evaluate_operation incoming n).symm))

include preserved agrees in
/-- The actual colimit algebra is strictly free under the original seed,
    once input and guard evaluation preserve its generated chain. -/
theorem extend_unique : candidate = extend theory start incoming :=
  Subtype.ext ((series theory start).chain.ext fun n =>
    (every_stage theory start law incoming candidate preserved agrees n).trans (extend_reads theory start incoming n).symm)

section Naturality

namespace Preserves

variable {theory}

theorem identity (algebra : Algebra theory) : Preserves theory algebra algebra (Move.id algebra.carrier) := by
  change algebra.operation.val = (theory.input.map (Move.id algebra.carrier)).val.thenMap algebra.operation.val
  exact congrArg (fun move : Move (theory.input.obj algebra.carrier) (theory.input.obj algebra.carrier) =>
    move.val.thenMap algebra.operation.val) (theory.input.map_id algebra.carrier).symm

theorem thenDo {first middle last : Algebra theory} {f : Move first.carrier middle.carrier}
    {g : Move middle.carrier last.carrier}
    (left : Preserves theory first middle f) (right : Preserves theory middle last g) :
    Preserves theory first last (f.thenDo g) := by
  change first.operation.val.thenMap f.val = (theory.input.map f).val.thenMap middle.operation.val at left
  change middle.operation.val.thenMap g.val = (theory.input.map g).val.thenMap last.operation.val at right
  change ((first.operation.val.thenMap f.val).thenMap g.val) =
    (theory.input.map (f.thenDo g)).val.thenMap last.operation.val
  exact (congrArg (fun map => map.thenMap g.val) left).trans
    ((congrArg (theory.input.map f).val.thenMap right).trans
      (congrArg (fun map => map.thenMap last.operation.val) (theory.input.map_comp_val f g)).symm)

end Preserves

variable {next : Algebra theory} (after : Move target.carrier next.carrier)

include law in
/-- Postcomposition by an algebra map commutes with the actual
    universal extension. -/
theorem extend_post (keeps : Preserves theory target next after) :
    (extend theory start incoming).thenDo after = extend theory start (incoming.thenDo after) :=
  extend_unique theory start law (incoming.thenDo after) ((extend theory start incoming).thenDo after)
    (Preserves.thenDo (extend_preserves theory start law incoming) keeps)
    (congrArg (fun map => map.thenMap after.val) (extend_seed theory start incoming))

variable {otherSeed : Object A} (otherLaw : Continuity theory otherSeed) (seedMap : Move start otherSeed)

/-- Transport the free carrier by the specified change of seed. -/
def mapSeed (witness : Continuity theory start) (nextWitness : Continuity theory otherSeed) :
    Move (freeAlgebra theory start witness).carrier (freeAlgebra theory otherSeed nextWitness).carrier :=
  extend theory start (target := freeAlgebra theory otherSeed nextWitness)
    (seedMap.thenDo (includeStage theory otherSeed 0))

theorem mapSeed_preserves :
    Preserves theory (freeAlgebra theory start law) (freeAlgebra theory otherSeed otherLaw)
      (mapSeed theory start seedMap law otherLaw) :=
  extend_preserves theory start law (target := freeAlgebra theory otherSeed otherLaw)
    (seedMap.thenDo (includeStage theory otherSeed 0))

/-- Precomposition by a seed map agrees with extension along the
    induced ordinary map of free algebras. -/
theorem extend_pre (body : Move otherSeed target.carrier) :
    (mapSeed theory start seedMap law otherLaw).thenDo (extend theory otherSeed body) =
      extend theory start (seedMap.thenDo body) := by
  apply extend_unique theory start law
  · exact Preserves.thenDo (mapSeed_preserves theory start law otherLaw seedMap)
      (extend_preserves theory otherSeed otherLaw body)
  · exact (congrArg (fun map => map.thenMap (extend theory otherSeed body).val)
      (extend_seed theory start (target := freeAlgebra theory otherSeed otherLaw)
        (seedMap.thenDo (includeStage theory otherSeed 0)))).trans
        (congrArg seedMap.val.thenMap (extend_seed theory otherSeed body))

end Naturality

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower
