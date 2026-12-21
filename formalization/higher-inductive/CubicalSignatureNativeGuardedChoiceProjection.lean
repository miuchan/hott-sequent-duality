import CubicalSignatureNativeGuardedChoiceSimplexFibres
import CubicalSignatureRankedRoofDiagram

namespace NatCubical.Glue.Sections.SignatureNativeGuardedChoiceProjection

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model Choices legMap choicesUniform)
open SignatureNativeGuardedFixedTargetCompletion (stationary)
open SignatureNativeGuardedChoiceNerve (category forget nerve nerve_ordinal restrict restrict_id restrict_comp restrict_congruent name read name_read read_name)
open SignatureNativeGuardedChoiceSimplexFibres (Assignment chain fibreContracted)
open SignatureNativeGuardedRoofChoiceChains (final)
open SignatureNativeGuardedCellCorners (onePoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open BrownDenominators (ContractedFibres UniformFillers)
open RoofLocalization (Functor Transformation)
open RoofNerves
open SignatureRankedRoofDiagram (CubicalDiagram DiagramMap)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source target : Model rule)

abbrev Earlier := Cocycle.category (D := old.models) old.Marked source.old target.old

abbrev Strict := Cocycle.category (D := SignatureNativePrefixGuardedEndpoints.category rule)
  (fun {_ _} move => old.Marked move.old) source target

/-- The cubical diagram of the actual choice categories, with the
    original whole-cube restrictions on all strict refinements. -/
def choices : CubicalDiagram where
  level := category source target
  restrict := restrict
  identity _ := restrict_id
  compose _ _ := restrict_comp _ _
  congruent := restrict_congruent _

/-- The canonical map of the original strict roof nerve into the
    ranked choice nerve. It is strictly natural in both coordinates. -/
def includeStrict : DiagramMap (CubicalDiagram.constant (Strict source target)) (choices source target) where
  atRank _ := name.comp (restrict (Fin.elim0 : CubeSub 0 _))
  natural sub := by
    change name.comp ((restrict (Fin.elim0 : CubeSub 0 _)).comp (restrict sub)) =
      name.comp (restrict Fin.elim0)
    rw [restrict_comp]
    exact congrArg name.comp (restrict_congruent _ (fun axis => axis.elim0))

/-- At a chosen cubical vertex the inclusion splits through the
    exact strict read-back of the whole field at that vertex. -/
def evaluate {rank : Nat} (vertex : CubeSub rank 0) : Functor ((choices source target).level rank) (Strict source target) :=
  (restrict vertex).comp read

theorem includeStrict_evaluate {rank : Nat} (vertex : CubeSub rank 0) :
    ((includeStrict source target).atRank rank).comp (evaluate source target vertex) =
      Nerve.identity (Strict source target) := by
  change name.comp (((restrict (Fin.elim0 : CubeSub 0 rank)).comp (restrict vertex)).comp read) = _
  rw [restrict_comp, restrict_congruent _ (next := CubeSub.identity) (fun axis => axis.elim0), restrict_id]
  exact read_name

theorem evaluate_includeStrict_zero :
    (evaluate source target (CubeSub.identity : CubeSub 0 0)).comp ((includeStrict source target).atRank 0) =
      Nerve.identity ((choices source target).level 0) := by
  change (restrict (CubeSub.identity : CubeSub 0 0)).comp ((read.comp name).comp (restrict Fin.elim0)) = _
  have empty : (restrict (source := source) (target := target) (Fin.elim0 : CubeSub 0 0)) =
      restrict CubeSub.identity := restrict_congruent _ (fun axis => axis.elim0)
  rw [name_read, empty, restrict_id]
  rfl

private def constant (T : Type (u+1)) : Context.{u} where
  At _ := T
  restrict x _ := x
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

/-- The earlier ordinal nerve is constant in the independent exterior rank. -/
abbrev Base (length : Nat) := constant (Nerve.Simplex (Earlier source target) length)

variable {source target}

/-- The actual pullback of the ranked choice projection along an earlier
    completion. Its objects remember both the original ordinal simplex and
    its concrete lifted simplex, related by the literal projection. -/
def total (completion : Functor (Earlier source target) (Earlier source target)) (length : Nat) : Context.{u} where
  At rank := Σ base : Nerve.Simplex (Earlier source target) length,
    Assignment.Fibre (Nerve.map completion base) rank
  restrict point sub := ⟨point.1, Assignment.restrictLift point.2 sub⟩
  identity point := Sigma.ext rfl (heq_of_eq ((Assignment.fibreSpace (Nerve.map completion point.1)).identity point.2))
  compose point first next := Sigma.ext rfl
    (heq_of_eq ((Assignment.fibreSpace (Nerve.map completion point.1)).compose point.2 first next))
  congruent := by
    intro _ _ point _ _ same
    exact Sigma.ext rfl (heq_of_eq ((Assignment.fibreSpace (Nerve.map completion point.1)).congruent point.2 same))

variable (completion : Functor (Earlier source target) (Earlier source target))

def projection (length : Nat) : Map (total completion length) (Base source target length) :=
  ⟨Sigma.fst, fun _ _ => rfl⟩

def earlierOrdinal {m n : Nat} (ordinal : Nerve.OrdinalMap n m) :
    Map (Base source target m) (Base source target n) :=
  ⟨fun base => Nerve.restrict base ordinal, fun _ _ => rfl⟩

/-- Ordinal restriction keeps the earlier simplex and its lifted simplex
    synchronized. Naturalness in the exterior coordinates uses their
    previously checked commutation with ordinal restriction. -/
def ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m) : Map (total completion m) (total completion n) where
  apply point := ⟨Nerve.restrict point.1 shape,
    ⟨Nerve.restrict point.2.val shape, congrArg (fun simplex => Nerve.restrict simplex shape) point.2.property⟩⟩
  natural point sub := Sigma.ext rfl (heq_of_eq (Subtype.ext (nerve_ordinal sub shape point.2.val)))

theorem projection_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m) :
    (ordinal completion shape).thenMap (projection completion n) =
      (projection completion m).thenMap (earlierOrdinal shape) := rfl

theorem ordinal_identity (length : Nat) : ordinal completion (Nerve.OrdinalMap.identity length) =
    Map.identityMap (total completion length) := rfl

theorem ordinal_comp {a b c : Nat} (first : Nerve.OrdinalMap b c) (next : Nerve.OrdinalMap a b) :
    (ordinal completion first).thenMap (ordinal completion next) = ordinal completion (next.comp first) := rfl

/-- Forget the copy of the earlier simplex while retaining its actual
    compatible chosen fields on the completed earlier simplex. -/
def lifted (length : Nat) : Map (total completion length) (nerve source target length) :=
  ⟨fun point => point.2.val, fun _ _ => rfl⟩

def rankedProjection (length : Nat) : Map (nerve source target length) (Base source target length) :=
  ⟨fun value => Nerve.map (forget _) value, fun _ _ => rfl⟩

def completed (length : Nat) : Map (Base source target length) (Base source target length) :=
  ⟨Nerve.map completion, fun _ _ => rfl⟩

theorem lifted_reads (length : Nat) : (lifted completion length).thenMap (rankedProjection length) =
    (projection completion length).thenMap (completed completion length) :=
  Map.equal_of_apply_eq fun point => point.2.property

private abbrev terminal (A : Context.{u}) : Map A onePoint.{u+1} := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

variable {length : Nat}

/-- The previous fibrewise contractions assemble into one relative
    cubical contraction of the whole projection at each ordinal length.
    Each line stays over the entire original simplex. -/
def contracted
    (each : ∀ base : Nerve.Simplex (Earlier source target) length,
      ContractedFibres (terminal (Assignment.fibreSpace (Nerve.map completion base)))) :
    ContractedFibres (projection completion length) where
  centre := ⟨fun base => ⟨base, (each base).centre.apply PUnit.unit⟩, fun base sub =>
    Sigma.ext rfl (heq_of_eq ((each base).centre.natural PUnit.unit sub))⟩
  sectionAt _ := rfl
  line point := ⟨point.1, (each point.1).line point.2⟩
  overLine _ := rfl
  lower point := Sigma.ext rfl (heq_of_eq ((each point.1).lower point.2))
  upper point := Sigma.ext rfl (heq_of_eq ((each point.1).upper point.2))
  natural point sub := Sigma.ext rfl (heq_of_eq ((each point.1).natural point.2 sub))

section Stationary

variable (source target : Model rule)

def stationaryFunctor : Functor (Earlier source target) (Earlier source target) :=
  let complete := stationary source target
  ⟨complete.obj, complete.map, complete.id, complete.comp⟩

/-- The actual old stationary graph gives an all-degree simplicial
    comparison of the completion with the original earlier simplex. -/
def compareStationary : Transformation (Nerve.identity (Earlier source target)) (stationaryFunctor source target) :=
  let complete := stationary source target
  ⟨complete.graph, complete.natural⟩

private theorem final_map (complete : Functor (Earlier source target) (Earlier source target))
    {length : Nat} (base : Nerve.Simplex (Earlier source target) length) :
    final (chain (Nerve.map complete base)) = complete.obj (final (chain base)) := by
  induction length with
  | zero => rfl
  | succ _ ih => exact ih (Nerve.restrict base ⟨Fin.succ, fun h => Nat.succ_le_succ h⟩)

variable (base : old.Supported D) (support : EndpointSupport old entry) (names : Naming entry motion)
  (markedOutput : ∀ {X : old.models.Obj} (left : old.models.Hom X source.old),
    old.Marked left → UniformFillers (over := legMap source left) Cofibrations.original)
  (result : ContractedFibres (entry.family target.old).family.projection)

/-- Stationary completion supplies the final contraction for every
    original simplex. With the actual relative comparison fillers on
    the completed chain, the synchronized projection has a cubical
    homotopy inverse at each ordinal length. -/
def stationaryContracted
    (adjacent : ∀ simplex : Nerve.Simplex (Earlier source target) length,
      SignatureNativeGuardedRoofChoiceChains.RelativeFills (chain (Nerve.map (stationaryFunctor source target) simplex))) :
    ContractedFibres (projection (stationaryFunctor source target) length) :=
  contracted (stationaryFunctor source target) fun simplex =>
    let roof := final (chain simplex)
    let completed := (stationary source target).obj roof
    let joint := SignatureNativeGuardedStationaryChoices.jointUniform base support source target names markedOutput result roof
    let terminal := choicesUniform source target completed joint
    fibreContracted (Nerve.map (stationaryFunctor source target) simplex) (adjacent simplex)
      ((final_map source target (stationaryFunctor source target) simplex).symm ▸ terminal)

end Stationary

end
end NatCubical.Glue.Sections.SignatureNativeGuardedChoiceProjection
