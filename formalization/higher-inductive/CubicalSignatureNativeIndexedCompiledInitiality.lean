import CubicalSignatureNativeIndexedGeneratedTower
import CubicalSignatureNativeOrdinalStageInitiality
import CubicalSignatureNativePrefixTestArities

namespace NatCubical.Glue.Sections.SignatureNativeIndexedCompiledInitiality

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixRecursiveCellTower (Algebra Move Preserves Signature StageMap)
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawSeed rawAttached seedLeg cellLeg)
open SignatureNativeIndexedCompiledRules (joined firstChart_cell)
open SignatureNativeIndexedCompiledTower (chart originalCell)
open SignatureNativeIndexedAlgebraMapSpaces (component)
open SignatureNativeIndexedGuardedOperations (signature)
open SignatureNativeOrdinalCompletionComparison (Completion)
open SignatureNativeOrdinalStageInitiality (Under)
open SignatureNativePrefixTestArities (Tests)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)
open RoofLocalization (Functor)

universe u x y

noncomputable section

variable {I : Type (u+1)} {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (rules : I → Rule entry motion) (X : C.Obj) (theories : I → Signature (D.space X))
  (charts : ∀ i, FirstStageChart (rules i) X (theories i))

private abbrev actualChart := chart rules X theories charts
private abbrev stage := (actualChart rules X theories charts).stage

/-- A target carries the original compiled seed and joint attachment.
    Its operation equations are stated at the original named cells. -/
structure Model where
  algebra : Algebra (signature theories)
  seed : Move (rawSeed (entry := entry) X) algebra.carrier
  attachment : Move (rawAttached (joined rules) X) algebra.carrier
  readsSeed : (seedLeg (joined rules) X).thenDo attachment = seed
  readsCells : ∀ i, (originalCell rules X i).thenDo attachment =
    (charts i).cellMove.thenDo ((component theories algebra i).evaluate seed)

namespace Model

variable {rules X theories charts}

private theorem whole_cell (model : Model rules X theories charts) :
    (cellLeg (joined rules) X).thenDo model.attachment =
      (actualChart rules X theories charts).cellMove.thenDo (model.algebra.evaluate model.seed) := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  rintro d ⟨i, point⟩
  exact congrArg (fun move => move.val.apply point) (model.readsCells i)

private theorem labelled_cell {target : Algebra (signature theories)}
    (seed : Move (rawSeed (entry := entry) X) target.carrier)
    (attachment : Move (rawAttached (joined rules) X) target.carrier)
    (whole : (cellLeg (joined rules) X).thenDo attachment =
      (actualChart rules X theories charts).cellMove.thenDo (target.evaluate seed)) (i : I) :
    (originalCell rules X i).thenDo attachment = (charts i).cellMove.thenDo ((component theories target i).evaluate seed) := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun move => move.val.apply ((SignatureNativeIndexedCompiledTower.originalInput rules X i).val.apply point)) whole

/-- Read the prescribed stage map at the original compiled seed and all
    its original labelled constructors. -/
def read (model : Under (stage rules X theories charts)) : Model rules X theories charts where
  algebra := model.algebra
  seed := model.stage.before
  attachment := (actualChart rules X theories charts).enter.thenDo model.stage.after
  readsSeed := Subtype.ext model.stage.onSeed
  readsCells := labelled_cell model.stage.before _ (Subtype.ext
    (congrArg (actualChart rules X theories charts).cellMove.val.thenMap model.stage.onOperations))

/-- The same original equations determine a strict map of the carried
    stage; no additional guarded equations are required. -/
def name (model : Model rules X theories charts) : Under (stage rules X theories charts) where
  algebra := model.algebra
  stage := {
    before := model.seed
    after := (actualChart rules X theories charts).leave.thenDo model.attachment
    onSeed := congrArg Subtype.val model.readsSeed
    onOperations := (congrArg (actualChart rules X theories charts).cellBack.val.thenMap
      (congrArg Subtype.val model.whole_cell)).trans
      (congrArg (fun move => move.val.thenMap (model.algebra.evaluate model.seed).val)
        (actualChart rules X theories charts).cellBack_cellMove) }

private theorem sameAttachment {target : Algebra (signature theories)}
    {seed : Move (rawSeed (entry := entry) X) target.carrier}
    {first next : Move (rawAttached (joined rules) X) target.carrier}
    {firstSeed firstCells nextSeed nextCells} (h : first = next) :
    (⟨target, seed, first, firstSeed, firstCells⟩ : Model rules X theories charts) =
      ⟨target, seed, next, nextSeed, nextCells⟩ := by
  cases h
  rfl

theorem read_name (model : Model rules X theories charts) : read model.name = model :=
  sameAttachment (congrArg (fun move => move.thenDo model.attachment) (actualChart rules X theories charts).enter_leave)

private theorem sameAfter {target : Algebra (signature theories)}
    {before : Move (stage rules X theories charts).before target.carrier}
    {first next : Move (stage rules X theories charts).after target.carrier}
    {firstSeed firstCells nextSeed nextCells} (h : first = next) :
    (⟨before, first, firstSeed, firstCells⟩ : StageMap (signature theories) (stage rules X theories charts) target) =
      ⟨before, next, nextSeed, nextCells⟩ := by
  cases h
  rfl

theorem name_read (model : Under (stage rules X theories charts)) : name (read model) = model :=
  congrArg (Under.mk model.algebra) (sameAfter
    (congrArg (fun move => move.thenDo model.stage.after) (actualChart rules X theories charts).leave_enter))

abbrev Hom (source target : Model rules X theories charts) :=
  {f : Move source.algebra.carrier target.algebra.carrier // Preserves (signature theories) source.algebra target.algebra f ∧
    source.attachment.val.thenMap f.val = target.attachment.val}

theorem reads_seed {source target : Model rules X theories charts} (f : Hom source target) :
    source.seed.val.thenMap f.val.val = target.seed.val :=
  (congrArg (fun move => (move.thenDo f.val).val) source.readsSeed).symm.trans
    ((congrArg (seedLeg (joined rules) X).val.thenMap f.property.2).trans (congrArg Subtype.val target.readsSeed))

theorem reads_cell {source target : Model rules X theories charts} (f : Hom source target) (i : I) :
    ((originalCell rules X i).thenDo source.attachment).val.thenMap f.val.val =
      ((originalCell rules X i).thenDo target.attachment).val :=
  congrArg (originalCell rules X i).val.thenMap f.property.2

end Model

/-- Strict maps preserve the actual compiled attachment, including all
    labelled cells and the original seed. -/
def category : SortCategory where
  Obj := Model rules X theories charts
  Hom := Model.Hom
  id model := ⟨Move.id model.algebra.carrier, Preserves.identity model.algebra, rfl⟩
  thenDo f g := ⟨f.val.thenDo g.val, Preserves.thenDo f.property.1 g.property.1,
    (congrArg (fun map => map.thenMap g.val.val) f.property.2).trans g.property.2⟩
  id_then _ := Subtype.ext rfl
  then_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

def readFunctor : Functor (SignatureNativeOrdinalStageInitiality.category (stage rules X theories charts))
    (category rules X theories charts) where
  obj := Model.read
  map f := ⟨f.val, f.property.1, congrArg (actualChart rules X theories charts).enter.val.thenMap f.property.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def nameFunctor : Functor (category rules X theories charts)
    (SignatureNativeOrdinalStageInitiality.category (stage rules X theories charts)) where
  obj := Model.name
  map f := ⟨f.val, f.property.1, congrArg (actualChart rules X theories charts).leave.val.thenMap f.property.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (complete : Completion (stage rules X theories charts))

abbrev free : Model rules X theories charts := Model.read (SignatureNativeOrdinalStageInitiality.free complete)

/-- The completed algebra is initial under the actual named compiled
    attachment, whose target conditions are the original cell equations. -/
def initial : Initial (D := category rules X theories charts) (free rules X theories charts complete) where
  arrow target :=
    let induced := (SignatureNativeOrdinalStageInitiality.initial complete).arrow target.name
    ⟨induced.val, induced.property.1,
      (congrArg (actualChart rules X theories charts).enter.val.thenMap induced.property.2).trans
        (congrArg (fun move => (move.thenDo target.attachment).val) (actualChart rules X theories charts).enter_leave)⟩
  unique target other := by
    let point := SignatureNativeOrdinalStageInitiality.initial complete
    have preserved : (SignatureNativeOrdinalStageInitiality.free complete).stage.after.val.thenMap other.val.val =
        target.name.stage.after.val :=
      (congrArg (fun move => (move.thenDo ((SignatureNativeOrdinalStageInitiality.free complete).stage.after.thenDo other.val)).val)
        (actualChart rules X theories charts).leave_enter).symm.trans
        (congrArg (actualChart rules X theories charts).leave.val.thenMap other.property.2)
    let shown : Under.Hom (SignatureNativeOrdinalStageInitiality.free complete) target.name :=
      ⟨other.val, other.property.1, preserved⟩
    exact Subtype.ext (congrArg (fun f : Under.Hom _ _ => f.val) (point.unique target.name shown))

open GuardedCarrierReflection.Localization in
/-- The cone from the actual compiled attachment descends to ordinary
    localization at the chosen weak maps of recursive models. -/
def localizedInitial (marks : ∀ {Y Z : Model rules X theories charts}, Model.Hom Y Z → Prop) :
    Initial (D := GuardedCarrierReflection.Localization.category (D := category rules X theories charts) marks)
      (free rules X theories charts complete) := by
  let C := category rules X theories charts
  let Q := includeMaps (D := C) marks
  let point := initial rules X theories charts complete
  refine initialOfCone (D := C) marks (fun target => Q.map (point.arrow target)) (fun f => ?_) ?_
  · exact (Q.map_comp _ _).symm.trans (congrArg Q.map (point.unique _ _))
  · exact (congrArg Q.map (point.unique _ (C.id _)).symm).trans (Q.map_id _)

section Supported

open SignatureNativeIndexedGeneratedTower (GeneratedRule completedStage)
open SignatureNativeRawAritySmallSupport (Supported)
open GuardedCarrierReflection.Localization in
/-- Original compiled recursive rules with supported generated arities
    have a free model for ordinary localization at the carrier test
    maps. The model retains the prescribed original labelled attachment. -/
def testInitial {Support : Type u} (specs : ∀ i, GeneratedRule (rules i) X)
    (supported : ∀ i, Supported Support (specs i).arity) (test : Tests.{u}) :
    Initial (D := GuardedCarrierReflection.Localization.category
      (D := category rules X (SignatureNativeIndexedGeneratedTower.theories rules specs)
        (SignatureNativeIndexedGeneratedTower.charts rules specs)) (fun {_ _} f => test.weak f.val.val))
      (free rules X (SignatureNativeIndexedGeneratedTower.theories rules specs)
        (SignatureNativeIndexedGeneratedTower.charts rules specs) (completedStage rules specs supported)) :=
  localizedInitial rules X (SignatureNativeIndexedGeneratedTower.theories rules specs)
    (SignatureNativeIndexedGeneratedTower.charts rules specs) (completedStage rules specs supported)
    (fun {_ _} f => test.weak f.val.val)

end Supported

end
end NatCubical.Glue.Sections.SignatureNativeIndexedCompiledInitiality
