import CubicalNativeCutJudgements

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open FormationCompiler (Comparison Derivation)
open DependentPaths (Ambient endpointSite)
open DependentKan (Exterior)
open MixedSubstitution (liftDimension)

section Kan

variable {old new : Presheaf.{0}} {arity : Nat} {ambient : Ambient old}
variable (faces : Fin arity → Exterior old) (ambientForm : Derivation _ ambient)
variable {cap : Section (ambient.reindex (endpointSite old false))} {sides : DependentKan.Sides faces ambient}
variable (valid : DependentKan.Valid faces cap sides)
variable (nextScope : Telescope new nextCount) (change : Map new old)

abbrev pulledKanWallScope (index : Fin arity) :=
  Telescope.dimension (Telescope.face nextScope ((faces index).pull change).face)

abbrev kanWallChange (index : Fin arity) :=
  liftDimension ((faces index).face.contextMap change)

private abbrev kanComparison := Comparison.canonical ambient (liftDimension change)

private abbrev kanCapComparison := DependentKan.endpointComparison (kanComparison (ambient := ambient) change) false

private abbrev kanSideComparison (index : Fin arity) :=
  DependentKan.sideComparison (kanComparison (ambient := ambient) change) (faces index)

private abbrev kanResultComparison :=
  DependentKan.endpointComparison (kanComparison (ambient := ambient) change) true

private abbrev localCap (cap : Section (ambient.reindex (endpointSite old false))) :=
  CutFreeJudgement.localize (kanCapComparison change) cap

private abbrev localWalls (sides : DependentKan.Sides faces ambient) :=
  fun index => CutFreeJudgement.localize (kanSideComparison faces change index) (sides index)

include valid in
theorem pulledKanBoundary :
    DependentKan.Valid (fun index => (faces index).pull change) (localCap change cap) (localWalls faces change sides) :=
  DependentKan.valid_substitute (kanComparison change) valid (CutFreeJudgement.localize_compares _ _)
    (fun _ => CutFreeJudgement.localize_compares _ _)

variable (capProof : NativeJudgement false nextScope (cap.pull change))
variable (wallProofs : ∀ index, NativeJudgement false (pulledKanWallScope faces nextScope change index)
  ((sides index).pull (kanWallChange faces change index)))

/-- Reassemble the actual native Kan rule after the recursive
cut eliminator has processed its cap and every whole wall. -/
def reassembleKan :
    NativeJudgement false nextScope (DependentKan.compose (pulledKanBoundary faces valid change)) :=
  .kan (fun i => (faces i).pull change) (.pull ambientForm (liftDimension change))
    (localizeProof (kanCapComparison change) cap
      (.pull (.pull ambientForm (liftDimension change)) (endpointSite new false)) capProof)
    (fun i => localizeProof (kanSideComparison faces change i) (sides i)
      (.pull (.pull ambientForm (liftDimension change)) ((faces i).pull change).includeInterval) (wallProofs i))
    (pulledKanBoundary faces valid change)

private theorem kanResult_compares :
    Section.Compares (kanResultComparison change) (DependentKan.compose valid)
      (DependentKan.compose (pulledKanBoundary faces valid change)) :=
  DependentKan.compose_substitute (kanComparison change) valid (CutFreeJudgement.localize_compares _ _)
    (fun _ => CutFreeJudgement.localize_compares _ _)

/-- Push an arbitrary mixed cut through native Kan. The final
conversion preserves the original cut's exact upper type and section. -/
def pullKan : NativeJudgement false nextScope ((DependentKan.compose valid).pull change) :=
  finish (kanResultComparison change) (.pull ambientForm (endpointSite old true))
    (reassembleKan faces ambientForm valid nextScope change capProof wallProofs) (kanResult_compares faces valid change)

theorem pullKan_formation :
    (pullKan faces ambientForm valid nextScope change capProof wallProofs).formation =
      .pull (.pull ambientForm (endpointSite old true)) change :=
  finish_formation _ _ _ _

theorem pullKan_tree :
    (pullKan faces ambientForm valid nextScope change capProof wallProofs).tree =
      .node .kan (capProof.tree :: List.ofFn (fun i => (wallProofs i).tree)) :=
  finish_tree _ _ _ _

/-- The computed whole filler has the same projected value after
pullback. This keeps the overlap comparison on the entire wall table. -/
theorem pullKan_filling (site : new.At d) :
    (kanComparison (ambient := ambient) change).map.value.apply
      (((DependentKan.fill (pulledKanBoundary faces valid change)).member.apply site).2.value) =
      ((DependentKan.fill valid).member.apply (change.apply site)).2.value :=
  DependentKan.fill_substitute_value (kanComparison change) valid (CutFreeJudgement.localize_compares _ _)
    (fun _ => CutFreeJudgement.localize_compares _ _) site

end Kan

/-- A derivation has a native Kan head when a Kan rule remains after
peeling off the type conversions at its head. -/
def HasKanHead {context : Presheaf.{0}} {scope : Telescope context count}
    {type : ScheduledRussellProducts.Small context} {member : Section type}
    (proof : NativeJudgement cuts scope member) : Prop :=
  ∃ premises, proof.tree = .node .kan premises

theorem pullKan_keeps_head {old new : Presheaf.{0}} {arity : Nat} {ambient : Ambient old}
    (faces : Fin arity → Exterior old) (form : Derivation _ ambient)
    {cap : Section (ambient.reindex (endpointSite old false))} {sides : DependentKan.Sides faces ambient}
    (valid : DependentKan.Valid faces cap sides) (nextScope : Telescope new count) (change : Map new old)
    (capProof : NativeJudgement false nextScope (cap.pull change))
    (wallProofs : ∀ index, NativeJudgement false (pulledKanWallScope faces nextScope change index)
      ((sides index).pull (kanWallChange faces change index))) :
    (pullKan faces form valid nextScope change capProof wallProofs).HasKanHead :=
  ⟨_, pullKan_tree faces form valid nextScope change capProof wallProofs⟩

namespace KanCutExample

open BoundSides (CubeSub Dimension)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct intervalEndpoint)
open MixedSubstitution (Code)

private abbrev parameterContext := intervalProduct terminal
private abbrev oldScope := Telescope.dimension (Telescope.empty terminal)
private abbrev newScope := Telescope.empty parameterContext
private abbrev change := Map.identityMap parameterContext
private def faces (_ : Fin 1) : Exterior parameterContext := Exterior.scoped oldScope (.literal (0 : Fin 1) true)

private def low : parameterContext.At 0 := ((), intervalEndpoint false)
private def high : parameterContext.At 0 := ((), intervalEndpoint true)

private theorem high_active : ((faces 0).pull change).face.holds high := by
  change (oldScope.quoteExpression high (.literal (0 : Fin 1) true)).val.erase.holds [] = true
  decide +kernel

private theorem low_inactive : ¬ ((faces 0).pull change).face.holds low := by
  change ¬ (oldScope.quoteExpression low (.literal (0 : Fin 1) true)).val.erase.holds [] = true
  decide +kernel

/-- The old interval is still present as a parameter of the new
context. With no named dimension in the new telescope, no scoped
dimension expression presents the pulled exterior face. -/
theorem pulled_face_needs_parameter (guard : Dimension newScope.dimensionCount) :
    newScope.faceOfExpression guard ≠ ((faces 0).pull change).face := by
  intro same
  have namedHigh : (newScope.faceOfExpression guard).holds high := same.symm ▸ high_active
  have noNames : newScope.dimensionSub high = newScope.dimensionSub low :=
    funext fun index => index.elim0
  change (NeutralSpines.DimensionCode.ofExpression (guard.subst (newScope.dimensionSub high))).val.erase.holds [] =
    true at namedHigh
  rw [noNames] at namedHigh
  have namedLow : (newScope.faceOfExpression guard).holds low := namedHigh
  exact low_inactive (same ▸ namedLow)

private abbrev family : Ambient parameterContext :=
  fibrantNat.reindex ((forgetDimension parameterContext).thenMap (forgetDimension terminal))

private def cap : Section (family.reindex (endpointSite parameterContext false)) :=
  ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def walls : DependentKan.Sides faces family :=
  fun _ => ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private theorem valid : DependentKan.Valid faces cap walls where
  lower index site := by
    have place : family.family.projection.apply
        (family.family.total.restrict (DependentKan.sideLine (faces index) (walls index) site) (CubeSub.close false)) =
        family.family.projection.apply ((DependentKan.capMember false cap).apply site.val) :=
      (family.family.projection.natural _ _).symm.trans
        ((congrArg (fun point => (intervalProduct parameterContext).restrict point (CubeSub.close false))
          (DependentKan.sideLine_parameter (faces index) (walls index) site)).trans
          (DependentKan.capMember_parameter false cap site.val).symm)
    exact Sigma.ext place (heq_of_eq rfl)
  agrees first next site onFirst onNext := by
    have same : first = next := Subsingleton.elim _ _
    subst next
    rfl

private def formation : Derivation (intervalProduct parameterContext) family := .given family

private def source : NativeJudgement true oldScope (DependentKan.compose valid) :=
  .kan faces formation (.supplied (.pull formation (endpointSite parameterContext false)) cap)
    (fun i => .supplied (.pull formation (faces i).includeInterval) (walls i)) valid

private def checkedCut : NativeJudgement true newScope ((DependentKan.compose valid).pull change) :=
  .substitute rfl (Code.factor oldScope change) source

private def pushed : NativeJudgement false newScope ((DependentKan.compose valid).pull change) :=
  pullKan faces formation valid newScope change
    (.supplied (.pull (.pull formation (endpointSite parameterContext false)) change) (cap.pull change))
    (fun i => .supplied (.pull (.pull formation (faces i).includeInterval) (kanWallChange faces change i))
      ((walls i).pull (kanWallChange faces change i)))

theorem parameter_cut_keeps_kan : pushed.HasKanHead ∧ pushed.formation = checkedCut.formation :=
  ⟨pullKan_keeps_head faces formation valid newScope change _ _, pullKan_formation faces formation valid newScope change _ _⟩

theorem parameter_cut_retains_tree : pushed.tree = checkedCut.tree :=
  pullKan_tree faces formation valid newScope change _ _

end KanCutExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement
