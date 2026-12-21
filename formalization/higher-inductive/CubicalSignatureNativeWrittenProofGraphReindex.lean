import CubicalSignatureNativeWrittenMatchingGraphMarks
import CubicalSignatureNativeUniverseArityReindex
import CubicalSignatureNativeRegularRestriction

namespace NatCubical.Glue.Sections.SignatureNativeWrittenProofGraphReindex

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature RawType)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixUniverseModels (category)
open SignatureNativePrefixUniverseTerminal (terminalAt arrow arrow_unique)
open SignatureNativePointedRoofs (unitFamily unit)
open SignatureNativeAnchoredJCheckedRequests (Written Checked)
open SignatureNativeAnchoredJRequestReplay (Replayed pointed proof_replays requestMap argument_replays)
open SignatureNativeRawTapeCompiler (Head Tape)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativeMixedRecipeCompiler (Leaf)
open SignatureNativeMixedHeadInstallation (ancestor)
open SignatureNativeCheckedTapeBoundaryReplay (Replay)
open SignatureNativeWrittenMatchingProofGraph (reader reader_whole)
open SignatureNativeComposedMatchingProofMotion (binderWhole checkedWhole_replays)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

section Graph

variable {A D : Context.{u}} (base : Map A D)

/-- A change of arguments acts on the actual selected-proof graphs by
    retaining the unique point at the changed argument. -/
def graphMap : FamilyMap (unitFamily A).family.projection (unitFamily D).family.projection base :=
  ⟨((unitFamily A).family.projection.thenMap base).thenMap (unit D).point, fun _ => rfl⟩

/-- This graph square is literally Cartesian on every generalized cube. -/
def graphLift : (graphMap base).Lift where
  lift point _ _ := (unit A).point.apply point
  lift_parameter _ _ _ := rfl
  lift_value _ _ fits := Sigma.ext fits.symm (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))
  ext same _ := Sigma.ext same (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))

/-- The native unit projection has the original uniform lift
    operations by its strict inverse to the original parameter. -/
def graphUniform (A : Context.{u}) :
    UniformFillers (over := (unitFamily A).family.projection) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap A)
    { intoDomain := (unitFamily A).family.projection
      backDomain := (unit A).point
      intoBase := Map.identityMap A
      backBase := Map.identityMap A
      intoSquare _ := rfl
      backSquare _ := rfl
      domainCancel _ := Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))
      baseCancel _ := rfl }
    (UniformFillers.identity A Cofibrations.original)

/-- Reindexing the unit graph preserves its actual chosen family. -/
theorem graph_reindex : (unitFamily D).reindex base = unitFamily A := rfl

end Graph

section Model

variable {B : Context.{u}} {P : Prefix B} (S : Shape P.paths)

/-- Selected-proof graphs form a strict section over the earlier model
    category. Every change has the corresponding Cartesian graph map. -/
def graphs : Functor P.models (category S) where
  obj X := terminalAt S X
  map f := arrow S (terminalAt S _) f
  map_id X := (arrow_unique S (terminalAt S X) (P.models.id X) _ rfl).symm
  map_comp f g := (arrow_unique S (terminalAt S _) (P.models.thenDo f g) _ rfl).symm

def graphsLift {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    ((graphs S).map f).value.Lift :=
  graphLift (S.change f)

theorem graphs_marked {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (P.adjoinUniverse S).Marked ((graphs S).map f) ↔ P.Marked f :=
  (SignatureNativeWrittenMatchingGraphMarks.marked_iff (terminalAt S X) f).trans
    ⟨fun h => h.1, fun h => ⟨h, ⟨graphUniform (S.space X)⟩⟩⟩

end Model

section RestrictionMarks

variable {B : Context.{u}} {P Q R : Prefix B}

/-- Earlier restrictions preserve the original marking of their model
    arrows. This does not require regular cone support. -/
def PreservesMarked (restriction : Restriction P Q) : Prop :=
  ∀ {X Y : Q.models.Obj} {f : Q.models.Hom X Y}, Q.Marked f → P.Marked (restriction.functor.map f)

private theorem comp_marked {first : Restriction P Q} {next : Restriction Q R}
    (old : PreservesMarked first) (later : PreservesMarked next) :
    PreservesMarked (first.thenDo next) :=
  fun marked => old (later marked)

private theorem leaf_marked {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
    {written : RawType} {formed : SignatureLexicalTypeClosure.TypeForm scope.total}
    {recipe : SignatureKaposiKovacsDisplayedProductRecursion.Recipe host scope written formed}
    (installed : Leaf host P recipe site) : PreservesMarked (ancestor installed) := by
  cases installed with
  | «universe» site => exact fun h => h.1
  | decoded read values => exact fun h => h
  | identity header data => exact fun h => h.1
  | namedIdentity header data => exact fun h => h.1

/-- Every actual checked source head forgets only its own relative test. -/
theorem head_marked {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawType}
    (installed : Head host site written) : PreservesMarked installed.installation.restriction := by
  cases installed with
  | «universe» => exact fun h => h.1
  | lowered checked => exact leaf_marked checked.result.leaf
  | represented available => exact fun h => h
  | resolvedEndpoint available => exact fun h => h
  | codeLine available => exact fun h => h.1
  | namedCodeLine available => exact fun h => h.1
  | resolvedCodeLine lower upper => exact fun h => h.1

variable {host : Host.{u}} {first current later : Scope.{u}}
  {start : Site P.paths first} {site : Site Q.paths current} {finish : Site R.paths later}
  {written : RawSignature} (tape : Tape host site written finish)

private theorem replayFrom_marked (prior : Replay start site) (known : PreservesMarked prior.restriction) :
    PreservesMarked (tape.replayFrom prior).restriction := by
  induction tape with
  | nil _ => exact known
  | cons installed _ tail =>
    exact tail (prior.extend installed.installation) (comp_marked known (head_marked installed))

/-- The actual checked suffix preserves the original marks of its
    selected earlier models, for every declaration form in the tape. -/
theorem tape_marked : PreservesMarked tape.replay.restriction :=
  replayFrom_marked tape (Replay.identity site) (fun marked => marked)

end RestrictionMarks

section ReplayGraph

variable {B : Context.{u}} {P Q : Prefix B} {first later : Scope.{u}}
  {site : Site P.paths first} {finish : Site Q.paths later} (replay : Replay site finish)

private abbrev ancestor (X : Q.models.Obj) := replay.restriction.functor.obj X

/-- Actual suffix replay induces a Cartesian map from its selected
    argument graph to the retained's graph. -/
def compare (X : Q.models.Obj) :
    FamilyMap (terminalAt finish.input X).projection
      (terminalAt site.input (ancestor replay X)).projection (replay.comparison.arity.map X) :=
  graphMap (replay.comparison.arity.map X)

def compareLift (X : Q.models.Obj) : (compare replay X).Lift :=
  graphLift (replay.comparison.arity.map X)

/-- The literal Cartesian read of the reindexed retained graph has
    exactly the same model and map as the checked graph comparison. -/
theorem compare_reindex (X : Q.models.Obj) :
    SignatureNativeUniverseArityReindex.model replay.comparison.arity
      (terminalAt (replay.restriction.shape site.input) X) = terminalAt finish.input X :=
  rfl

theorem compare_read (X : Q.models.Obj) :
    (SignatureNativeUniverseArityReindex.displayRead replay.comparison.arity
      (terminalAt (replay.restriction.shape site.input) X)).value = (compare replay X).value :=
  Map.equal_of_apply_eq fun _ => Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))

/-- In particular, the transported original graph leg is strictly the
    actual leg between the final proof graphs. -/
theorem compare_graph_leg {X Y : Q.models.Obj} (f : Q.models.Hom X Y) :
    SignatureNativeUniverseArityReindex.map replay.comparison.arity
      ((graphs (replay.restriction.shape site.input)).map f) = (graphs finish.input).map f :=
  arrow_unique finish.input (terminalAt finish.input X) f _ rfl

/-- The comparison is natural on strict models, with the exact old
    arrow selected by the compiler's restriction functor. -/
theorem compare_natural {X Y : Q.models.Obj} (f : Q.models.Hom X Y) :
    ((graphs finish.input).map f).value.value.thenMap (compare replay Y).value =
      (compare replay X).value.thenMap ((graphs site.input).map (replay.restriction.functor.map f)).value.value :=
  Map.equal_of_apply_eq fun point =>
    Sigma.ext (congrArg (fun map => map.apply point.1) (replay.comparison.arity.natural f).symm) HEq.rfl

variable {source target : Host.{u}} {written : Written} (before : Checked source first written)
  (rechecked : Replayed (target := target) replay.move before)

/-- Reading the bound proof and then applying the actual pointed lexical
    chart agrees strictly with first changing native graph arguments. -/
theorem reader_square (X : Q.models.Obj) :
    (reader rechecked.checked.call (finish.chart X)).value.thenMap (pointed replay.move before rechecked).basedMap =
      (compare replay X).value.thenMap (reader before.call (site.chart (ancestor replay X))).value :=
  (congrArg (fun map => ((terminalAt finish.input X).projection.thenMap (finish.chart X)).thenMap map)
    (proof_replays replay.move before rechecked)).trans
      (congrArg (fun map => ((terminalAt finish.input X).projection.thenMap map).thenMap
        before.call.selected.arguments.identity) (replay.comparison.lexical X))

/-- Both routes retain the entire original proof line, with the proof
    clock unchanged. -/
theorem reader_whole_square (X : Q.models.Obj) :
    (reader rechecked.checked.call (finish.chart X)).value.thenMap (binderWhole rechecked.checked.call.first.name) =
      ((compare replay X).value.thenMap (reader before.call (site.chart (ancestor replay X))).value).thenMap
        (binderWhole before.call.first.name) :=
  (reader_whole rechecked.checked.call (finish.chart X)).trans
    ((congrArg (fun map => ((terminalAt finish.input X).projection.thenMap (finish.chart X)).thenMap map)
      (checkedWhole_replays replay.move before rechecked)).trans
    ((congrArg (fun map => ((terminalAt finish.input X).projection.thenMap map).thenMap
      (SignatureNativeComposedMatchingProofMotion.checkedWhole before.call)) (replay.comparison.lexical X)).trans
      (congrArg (compare replay X).value.thenMap (reader_whole before.call (site.chart (ancestor replay X))).symm)))

/-- The strict graph square for an arbitrary actually checked raw suffix. -/
theorem tape_reader {suffix : RawSignature} (tape : Tape source site suffix finish)
    (checked : Replayed (target := target) tape.replay.move before) (X : Q.models.Obj) :
    (reader checked.checked.call (finish.chart X)).value.thenMap (pointed tape.replay.move before checked).basedMap =
      (compare tape.replay X).value.thenMap (reader before.call (site.chart (tape.replay.restriction.functor.obj X))).value :=
  reader_square tape.replay before checked X

/-- An actual marked later arrow gives both the original retained graph
    mark and its exact transported mark after the checked suffix. -/
theorem tape_graph_marks {suffix : RawSignature} (tape : Tape source site suffix finish)
    {X Y : Q.models.Obj} (f : Q.models.Hom X Y) (marked : Q.Marked f) :
    (P.adjoinUniverse site.input).Marked ((graphs site.input).map (tape.replay.restriction.functor.map f)) ∧
    (Q.adjoinUniverse finish.input).Marked
      (SignatureNativeUniverseArityReindex.map tape.replay.comparison.arity
        ((graphs (tape.replay.restriction.shape site.input)).map f)) :=
  ⟨(graphs_marked site.input _).mpr (tape_marked tape marked),
    SignatureNativeUniverseArityReindex.marked tape.replay.comparison.arity _
      ((graphs_marked (tape.replay.restriction.shape site.input) f).mpr marked)⟩

end ReplayGraph

end
end NatCubical.Glue.Sections.SignatureNativeWrittenProofGraphReindex
