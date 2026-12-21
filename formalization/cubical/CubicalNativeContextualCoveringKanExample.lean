import CubicalNativeContextualCoveringKanSpines

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualCoveringKan.Example

open BoundSides (CubeSub Dimension)
open DependentPaths (Ambient endpointSite)
open ExtendedHeadDecision (KanHead)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open NativeCutProof.NatNormalization
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct intervalEndpoint)
open ScheduledRussellProducts (Small)
open WrittenNat (Recognizer)

set_option maxHeartbeats 700000

private def empty : Telescope terminal 0 := .empty terminal
private def cylinder := empty.dimension

private def ends : Face (intervalProduct terminal) where
  holds point := ∃ side : Bool, point.2 = intervalEndpoint side
  stable := by
    intro d e point shown sub
    obtain ⟨side, equal⟩ := shown
    refine ⟨side, (congrArg ((representable 1).restrict · sub) equal).trans ?_⟩
    cases side <;> rfl

private def atSide (side : Bool) : ends.context.At d :=
  ⟨((), intervalEndpoint side), ⟨side, rfl⟩⟩

private def endsBasis : FiniteGenerators ends.context where
  sites := [⟨0, atSide false⟩, ⟨0, atSide true⟩]
  covers point := by
    obtain ⟨side, reads⟩ := point.property
    have visible : (⟨0, atSide side⟩ : Sigma ends.context.At) ∈ [⟨0, atSide false⟩, ⟨0, atSide true⟩] := by
      cases side <;> simp
    refine ⟨⟨0, atSide side⟩, visible, Fin.elim0, ?_⟩
    apply Subtype.ext
    refine Prod.ext (Unit.ext _ _) ?_
    exact (show (representable 1).restrict (intervalEndpoint side (e := 0)) (Fin.elim0 : CubeSub 0 _) = intervalEndpoint side from by
      cases side <;> rfl).trans reads.symm

private def root : SubstitutionContext :=
  ⟨cylinder, cylinder, LexicalSubstitution.identity, LexicalSubstitution.Geometry.identity cylinder,
    VariableDeclarations.default cylinder, VariableDeclarations.default cylinder⟩

private def target := SystemCutRows.regionContext root ends

private def guards (row : Fin 2) : Dimension target.source.dimensionCount :=
  .literal ⟨0, by decide⟩ (row.val == 1)

/-- The two endpoint rows cover the restricted dimension and each row is proper. -/
theorem properCover : CoveringKan.JointCover target guards :=
  (CoveringKan.testJoint_exact target guards endsBasis).mp rfl

private def terminalMap (ctx : Presheaf.{0}) : Map ctx terminal := ⟨fun _ => (), fun _ _ => rfl⟩
private def natAt (ctx : Presheaf.{0}) : Small ctx := fibrantNat.reindex (terminalMap ctx)
private def bodyFamily (ctx : Presheaf.{0}) : Ambient ctx := natAt (intervalProduct ctx)
private def bodyForm (ctx : Presheaf.{0}) : Derivation _ (bodyFamily ctx) := .given _
private def lowerForm (ctx : Presheaf.{0}) : Derivation ctx ((bodyFamily ctx).reindex (endpointSite ctx false)) :=
  .pull (bodyForm ctx) (endpointSite ctx false)
private def lowerValue (ctx : Presheaf.{0}) : Section ((bodyFamily ctx).reindex (endpointSite ctx false)) :=
  ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private def wholeLineMap {ctx : Presheaf.{0}} (face : Face ctx) := MixedSubstitution.liftDimension (forgetFace face)
private def wallForm {ctx : Presheaf.{0}} (face : Face ctx) : Derivation _ ((bodyFamily ctx).reindex (wholeLineMap face)) :=
  .pull (bodyForm ctx) (wholeLineMap face)
private def wallValue {ctx : Presheaf.{0}} (face : Face ctx) : Section ((bodyFamily ctx).reindex (wholeLineMap face)) :=
  ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def readLower (scope : Telescope ctx count) : SurfaceReading scope := .ofDecorated (.given (lowerForm ctx) (lowerValue ctx))
private def readWall (scope : Telescope ctx count) (face : Face ctx) : SurfaceReading (scope.face face).dimension :=
  .ofDecorated (.given (wallForm face) (wallValue face))
private def termNamed (scope : Telescope ctx count) (name : Nat) : SurfaceReading scope :=
  if name = 0 then readLower scope
  else match scope with
    | .dimension (.face earlier face) => readWall earlier face
    | other => readLower other

private noncomputable def equalConversions : Conversions where
  query {_} {first next} _ _ := by
    classical
    exact if same : first = next then some (same ▸ FibrantIso.identity first) else none

private theorem offers {ctx : Presheaf.{0}} {type : Small ctx} (form : Derivation ctx type) :
    equalConversions.query form form = some (FibrantIso.identity type) := by
  classical
  simp [equalConversions]

private noncomputable def boundaryTest {ctx : Presheaf.{0}} {arity : Nat} (faces : Fin arity → DependentKan.Exterior ctx)
    (line : Ambient ctx) : DependentKan.BoundaryCheck faces line := by
  classical
  exact ⟨fun lower walls => decide (DependentKan.Valid faces lower walls), fun _ _ => decide_eq_true_iff⟩

private noncomputable def host : Host where
  lexical := {
    conversions := equalConversions
    typeName {ctx} {_} _ _ := some ⟨natAt ctx, .given (natAt ctx)⟩
    termName scope name := some (termNamed scope name)
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary faces line := some (boundaryTest faces line)
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private def recog : Recognizer := ⟨fun _ _ => none⟩
private def familySource : Source (.russell .formation) root.n (root.source.dimensionCount + 1) := .oldFormation (.name 0)
private def capSource : Source .synth root.n root.source.dimensionCount := .oldSynth (.name 0)
private def wallSource (_ : Fin 2) : Source .synth root.n (root.source.dimensionCount + 1) := .oldSynth (.name 1)

private def ambientRead : Lexical.TypeReading (intervalProduct root.old) := ⟨⟨_, bodyForm root.old⟩, none⟩
private abbrev originalGuard (i : Fin 2) := WrittenFace.ofScoped root.source (guards i)
private def box : CutBoundary.KanOperands root.source := ⟨2, originalGuard, fun i => readWall root.source (originalGuard i).interpret.face⟩

private def lowerChecked : SurfaceAt root.source (lowerForm root.old) :=
  ⟨_, .convert (lowerForm _) (FibrantIso.identity _) (readLower root.source).term, rfl⟩
private def upperChecked (i : Fin 2) : box.Checked ambientRead.expected.form i :=
  ⟨_, .convert (wallForm (originalGuard i).interpret.face) (FibrantIso.identity _) (box.terms i).term, rfl⟩

private theorem validNat {ctx : Presheaf.{0}} {width : Nat} (faces : Fin width → DependentKan.Exterior ctx) :
    DependentKan.Valid (ambient := bodyFamily ctx) faces (lowerValue ctx) (fun i => wallValue (faces i).face) := by
  constructor
  · intro d i localPoint
    change (⟨(intervalProduct ctx).restrict (DependentPaths.genericSite ctx localPoint.val) (CubeSub.close false), (7 : Nat)⟩ :
      (bodyFamily ctx).family.total.At d) = ⟨(endpointSite ctx false).apply localPoint.val, (7 : Nat)⟩
    exact Sigma.ext (DependentPaths.generic_endpoint ctx localPoint.val false) HEq.rfl
  · intro d i j point pi pj
    change (⟨DependentPaths.genericSite ctx point, (7 : Nat)⟩ : (bodyFamily ctx).family.total.At (d+1)) =
      ⟨DependentPaths.genericSite ctx point, (7 : Nat)⟩
    rfl

private noncomputable def checkedBox : CutBoundary.KanPremises host.lexical ambientRead (readLower root.source) box where
  lower := lowerChecked
  walls := upperChecked
  capChecked := ((readLower root.source).coerce_exact equalConversions (lowerForm _) lowerChecked).mpr ⟨_, offers _, rfl⟩
  wallsChecked i := ((box.terms i).coerce_exact equalConversions _ (upperChecked i)).mpr ⟨_, offers _, rfl⟩
  boundary := boundaryTest box.faces ambientRead.expected.type
  offered := rfl
  fits := validNat box.faces

private noncomputable def sourceHead : KanHead host recog root.sourceDecls familySource capSource guards wallSource where
  ambient := ambientRead
  lower := readLower root.source
  sides := box.terms
  familyAt := .oldFormation (.typeName rfl)
  capAt := .oldSynth (.name rfl)
  wallsAt _ := .oldSynth (.name rfl)
  boundary := checkedBox

private def requested : Lexical.TypeReading root.old := ⟨⟨natAt root.old, .given (natAt root.old)⟩, none⟩
private def requestedSource : Source (.russell .formation) root.n root.source.dimensionCount := .oldFormation (.name 2)

private theorem requestedAt :
    Derives host recog (_decls := root.sourceDecls) requestedSource (.russell .formation) requested :=
  .oldFormation (.typeName rfl)

private theorem sameFamily : sourceHead.reading.type = requested.expected.type := by
  change ((fibrantNat.reindex (terminalMap (intervalProduct root.old))).reindex (endpointSite root.old true)) =
    fibrantNat.reindex (terminalMap root.old)
  rw [fibrantNat.reindex_compose]
  exact congrArg fibrantNat.reindex (Map.equal_of_apply_eq (fun _ => rfl))

private noncomputable def conversion : FibrantIso sourceHead.reading.type requested.expected.type :=
  sameFamily ▸ FibrantIso.identity sourceHead.reading.type

private theorem conversionOffered :
    host.lexical.conversions.query sourceHead.reading.formation requested.expected.form = some conversion := by
  classical
  change (if same : sourceHead.reading.type = requested.expected.type then
    some (same ▸ FibrantIso.identity sourceHead.reading.type) else none) = some conversion
  rw [dite_eq_left sameFamily]
  rfl

private def fixtureSource : Written target.target target.targetDecls .synth :=
  .cut (goal := .synth) target (.raw (.ascribe requestedSource (.convert (.compose familySource capSource guards wallSource))))

private noncomputable def converted : ContextualCoveringKan.SourceStep host recog fixtureSource :=
  ContextualCoveringKan.underAscription (ctx := target) sourceHead properCover
    conversion requestedAt conversionOffered

/-- The checker accepts the whole ascribed term under the literal cut,
and the covering step preserves its inferred member and lowers its proof-tree size. -/
theorem checkedContext :
    NativeTerms.compile host recog fixtureSource = some converted.initial ∧
      converted.initial.inferredMember = converted.target.inferredMember ∧
      sizeOf converted.target.proof.tree < sizeOf converted.initial.proof.tree :=
  ⟨converted.compiles, converted.reads, converted.decreases⟩

theorem checkedContextLegacy :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization converted.initial converted.target :=
  converted.originalConversion

private noncomputable def completed :=
  ContextualCoveringKanCompletion.normalize (fun _ => none) (fun _ => none) converted

/-- Continuing from the contextual covering step reaches an integrated terminal
with the original inferred member and original conversion. -/
theorem contextualTerminal :
    (∀ next, ¬ Integrated.Full completed.tail.last next) ∧
      NativeTerms.compile host recog fixtureSource = some converted.initial ∧
      completed.tail.last.inferredMember = converted.initial.inferredMember ∧
      NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization converted.initial completed.tail.last :=
  ⟨completed.terminal, completed.compiles, completed.reads, completed.originalConversion⟩

section Nested

open Spines

private noncomputable def checkedKan := atCompose (ctx := target) sourceHead properCover

private noncomputable def firstAscription := checkedKan.ascribe requestedAt conversion conversionOffered

private noncomputable def secondAscription :=
  firstAscription.ascribe requestedAt (FibrantIso.identity requested.expected.type) (offers requested.expected.form)

private def nestedSource : Written target.target target.targetDecls .synth :=
  .cut (goal := .synth) target (.raw (.ascribe requestedSource (.convert
    (.ascribe requestedSource (.convert (.compose familySource capSource guards wallSource))))))

private noncomputable def normalizedNested := secondAscription.complete (fun _ => none) (fun _ => none)

/-- Two actual written ascriptions preserve the proper-cover step and its
continuation under the original literal cut. -/
theorem runsFromNestedAscribedSource :
    NativeTerms.compile host recog nestedSource = some secondAscription.sourceStep.initial ∧
    sizeOf secondAscription.sourceStep.target.proof.tree < sizeOf secondAscription.sourceStep.initial.proof.tree ∧
    (∀ next, ¬ Integrated.Full normalizedNested.tail.last next) ∧
    normalizedNested.tail.last.inferredMember = secondAscription.sourceStep.initial.inferredMember ∧
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      secondAscription.sourceStep.initial normalizedNested.tail.last :=
  ⟨secondAscription.sourceStep.compiles, secondAscription.sourceStep.decreases,
    normalizedNested.terminal, normalizedNested.reads, normalizedNested.originalConversion⟩

theorem sameCoveringOccurrence : secondAscription.location.premise = checkedKan.location.premise ∧
    secondAscription.location.receipt.val = checkedKan.location.receipt.val := ⟨rfl, rfl⟩

private noncomputable def bases : CoveringKan.Bases := fun {ctx} {_} _ => by
  classical
  exact if same : target.new = ctx then some (same ▸ endsBasis) else none

private theorem basisOffered : bases target.target = some endsBasis := by
  classical
  simp [bases]
  rfl

private abbrev route :=
  Trail.ascribe requestedSource (.ascribe requestedSource (.compose familySource capSource guards wallSource))

/-- The source parser and checker select the same step in both nested
written ascriptions. -/
theorem readSelectsExactOuterSource :
    readSource host recog bases target
      (.ascribe requestedSource (.convert
        (.ascribe requestedSource (.convert (.compose familySource capSource guards wallSource))))) =
      some secondAscription.sourceStep := by
  have atKan := readTrail_compose host recog bases (ctx := target) sourceHead properCover endsBasis basisOffered
  have once := readTrail_ascribe host recog bases atKan requestedAt conversion conversionOffered
  have twice := readTrail_ascribe host recog bases once requestedAt (FibrantIso.identity requested.expected.type)
    (offers requested.expected.form)
  exact readSource_of_trail host recog bases (ctx := target) (trail := route) twice

end Nested

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ContextualCoveringKan.Example
