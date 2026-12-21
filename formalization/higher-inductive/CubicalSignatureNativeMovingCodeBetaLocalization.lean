import CubicalSignatureNativePrefixMovingCodeBeta
import CubicalSignatureNativeMovingLowerPaths
import CubicalSignatureNativeUniverseCotensorLocalization

namespace NatCubical.Glue.Sections.SignatureNativeMovingCodeBetaLocalization

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center arity opened refl)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureNativePrefixRawCodeElimination (Computation)
open SignatureNativePrefixMovingCodeBeta (input forget whole atModel atModel_over readMotive chosen_lexical_whole)
open SignatureNativeMovingLowerPaths (trajectory lower_reads trajectory_name)
open SignatureNativePointedRoofs (unit unitFamily)
open SignatureNativeUniverseRoofs (Model Arrow Marked Roof includeGraphs hypercovers)
open SignatureHypercoverSpanComposition (graph)
open SignatureHypercoverLocalization (ofRoof refine_eq inverts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open OperationalHypercovers (Cocycle)
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths endpoint)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {U : Universe P} {start motive method : RawTerm}
  (source : Computation host scope start motive method)
  (center : Center host site U start source.point)
  (meaning : Meaning host (opened center) motive) (motion : Motions meaning.endpoint)
  (methodRead : ValueRead motion host site method) (atRefl : methodRead.index = refl center)
  (X : P.models.Obj)

private abbrev S := site.input.space X
private abbrev Q := (arity center).space X
private abbrev motiveFamily := meaning.endpoint.family X
private abbrev E := (motiveFamily source center meaning X).family.total
private abbrev lexicalIndex := (refl center).map X
private abbrev originalMethod := methodRead.native.map X

/-- The whole beta trace is over the actual constant reflexivity name,
    in the original evaluated motive. -/
def line : NaturalTypeLine (S (site := site) X) (Q source center X) where
  line point := (Q source center X).restrict ((lexicalIndex source center X).apply point) CubeSub.weaken
  natural point sub :=
    (restrict_weaken_lift (Q source center X) ((lexicalIndex source center X).apply point) sub).trans
      (congrArg (fun value => (Q source center X).restrict value CubeSub.weaken)
        ((lexicalIndex source center X).natural point sub))

private theorem end_index (side : Bool) {d : Nat} (point : (S (site := site) X).At d) :
    ((line source center X).endMap side).apply point = (lexicalIndex source center X).apply point :=
  restrict_weaken_close (Q source center X) ((lexicalIndex source center X).apply point) side

include atRefl in
private theorem method_over {d : Nat} (point : (S (site := site) X).At d) :
    (motiveFamily source center meaning X).family.projection.apply ((originalMethod source center meaning motion methodRead X).apply point) =
      ((line source center X).endMap false).apply point :=
  (congrArg (fun map => (map.map X).apply point) atRefl).trans (end_index source center X false point).symm

private def cap : Map (S (site := site) X) ((line source center X).endType (motiveFamily source center meaning X) false).family.total :=
  SignatureKaposiKovacsDisplayedUniverse.liftMap ((line source center X).endLift (motiveFamily source center meaning X) false)
    (Map.identityMap _) (originalMethod source center meaning motion methodRead X)
    (method_over source center meaning motion methodRead atRefl X)

include atRefl in
private theorem cap_section :
    (cap source center meaning motion methodRead atRefl X).thenMap
      ((line source center X).endType (motiveFamily source center meaning X) false).family.projection =
        Map.identityMap _ :=
  Map.equal_of_apply_eq fun point => ((line source center X).endLift (motiveFamily source center meaning X) false).lift_parameter
    point ((originalMethod source center meaning motion methodRead X).apply point)
    (method_over source center meaning motion methodRead atRefl X point)

include atRefl in
private theorem cap_reads {d : Nat} (point : (S (site := site) X).At d) :
    ((line source center X).endInclude (motiveFamily source center meaning X) false).value.apply
      ((cap source center meaning motion methodRead atRefl X).apply point) =
        (originalMethod source center meaning motion methodRead X).apply point :=
  ((line source center X).endLift (motiveFamily source center meaning X) false).lift_value
    point ((originalMethod source center meaning motion methodRead X).apply point)
    (method_over source center meaning motion methodRead atRefl X point)

/-- A small fibrant model of all actual beta fillers at this fixed model.
    The fibre stores a full cube and its original lower cap equation. -/
def fillingModel : Model (S (site := site) X) :=
  SignatureNativeMovingLowerPaths.model (line source center X) (motiveFamily source center meaning X)
    (cap source center meaning motion methodRead atRefl X) (cap_section source center meaning motion methodRead atRefl X)

private abbrev raw := (input source center meaning motion methodRead atRefl).space X
private abbrev rawBase := (forget source center meaning motion methodRead atRefl).map X

private def originalWhole : Map (raw source center meaning motion methodRead atRefl X) (paths (E source center meaning X)) :=
  ⟨fun point => point.val.2, fun _ _ => rfl⟩

private theorem raw_whole_at {d : Nat} (point : (raw source center meaning motion methodRead atRefl X).At d) :
    ((originalWhole source center meaning motion methodRead atRefl X).apply point).1 =
      (line source center X).line point.val.1 :=
  congrArg (fun request => request.val.2) point.property

private theorem raw_whole_cap {d : Nat} (point : (raw source center meaning motion methodRead atRefl X).At d) :
    (endpoint (E source center meaning X) false).apply
      ((originalWhole source center meaning motion methodRead atRefl X).apply point) =
        ((line source center X).endInclude (motiveFamily source center meaning X) false).value.apply
          ((cap source center meaning motion methodRead atRefl X).apply point.val.1) :=
  (congrArg (fun request => request.val.1) point.property).trans
    (cap_reads source center meaning motion methodRead atRefl X point.val.1).symm

/-- Name the literal all-filler input as a small displayed member. -/
def smallName : Map (raw source center meaning motion methodRead atRefl X)
    (fillingModel source center meaning motion methodRead atRefl X).family.total :=
  (SignatureNativeMovingLowerPaths.nameMap (line source center X) (motiveFamily source center meaning X)
    (cap source center meaning motion methodRead atRefl X) (cap_section source center meaning motion methodRead atRefl X)
    (rawBase source center meaning motion methodRead atRefl X) (originalWhole source center meaning motion methodRead atRefl X)
    (raw_whole_at source center meaning motion methodRead atRefl X)
    (raw_whole_cap source center meaning motion methodRead atRefl X)).value

private abbrev filler := fillingModel source center meaning motion methodRead atRefl X
private abbrev forwardLine := trajectory (line source center X) (motiveFamily source center meaning X)
  (cap source center meaning motion methodRead atRefl X)

theorem smallName_whole {d : Nat} (point : (raw source center meaning motion methodRead atRefl X).At d) :
    (forwardLine source center meaning motion methodRead atRefl X).apply
      ((smallName source center meaning motion methodRead atRefl X).apply point) = point.val.2 :=
  trajectory_name (line source center X) (motiveFamily source center meaning X)
    (cap source center meaning motion methodRead atRefl X) (cap_section source center meaning motion methodRead atRefl X)
    point.val.1 point.val.2 (raw_whole_at source center meaning motion methodRead atRefl X point)
    (raw_whole_cap source center meaning motion methodRead atRefl X point)

def rawName : Map (filler source center meaning motion methodRead atRefl X).family.total
    (raw source center meaning motion methodRead atRefl X) where
  apply point := ⟨(point.1, (forwardLine source center meaning motion methodRead atRefl X).apply point),
    Subtype.ext (Prod.ext
      ((lower_reads (line source center X) (motiveFamily source center meaning X)
        (cap source center meaning motion methodRead atRefl X) point).trans
        (cap_reads source center meaning motion methodRead atRefl X point.1)) rfl)⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((forwardLine source center meaning motion methodRead atRefl X).natural point sub))

/-- The small model changes only the presentation of the exact original
    all-filler pullback, preserving the argument and whole original cube. -/
def fillerIso : Iso (raw source center meaning motion methodRead atRefl X)
    (filler source center meaning motion methodRead atRefl X).family.total where
  forward := smallName source center meaning motion methodRead atRefl X
  backward := rawName source center meaning motion methodRead atRefl X
  backward_forward point := Subtype.ext (Prod.ext rfl (smallName_whole source center meaning motion methodRead atRefl X point))
  forward_backward point :=
    SignatureNativeMovingLowerPaths.ext _ _ _ rfl
      (smallName_whole source center meaning motion methodRead atRefl X
        ((rawName source center meaning motion methodRead atRefl X).apply point))

private abbrev one := unitFamily (S (site := site) X)
private abbrev unitPoint := (unit (S (site := site) X)).point

/-- The actual all-filler projection, named into the unit model of the
    original arity. -/
def left : Arrow (filler source center meaning motion methodRead atRefl X) (one (site := site) X) :=
  ⟨(filler source center meaning motion methodRead atRefl X).family.projection.thenMap (unitPoint (site := site) X),
    fun _ => rfl⟩

def leftUniform :
    UniformFillers (over := (left source center meaning motion methodRead atRefl X).value) Cofibrations.original :=
  UniformFillers.retract (larger := (filler source center meaning motion methodRead atRefl X).family.projection) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := (one (site := site) X).family.projection
    backBase := unitPoint (site := site) X
    intoSquare := fun _ => rfl
    backSquare := fun _ => rfl
    domainCancel := fun _ => rfl
    baseCancel := fun ⟨_, ⟨⟩⟩ => rfl }
    (SignatureNativeMovingLowerPaths.firstUniform (line source center X) (motiveFamily source center meaning X)
      (cap source center meaning motion methodRead atRefl X) (cap_section source center meaning motion methodRead atRefl X))

/-- The denominator is marked by the actual relative-lower Kan lifts. -/
theorem left_marked : Marked (left source center meaning motion methodRead atRefl X) :=
  ⟨leftUniform source center meaning motion methodRead atRefl X⟩

/-- The common target retains the entire reversed beta line over the
    original reflexive index. -/
abbrev target := SignatureNativeLinePathSpans.model (line source center X) (motiveFamily source center meaning X)

private def reversed : Map (filler source center meaning motion methodRead atRefl X).family.total
    (paths (E source center meaning X)) where
  apply {d} point := (E source center meaning X).restrict
    ((forwardLine source center meaning motion methodRead atRefl X).apply point) (reverseLineSub d)
  natural point sub :=
    (restrict_reverseLine_lift (E source center meaning X) _ sub).trans
      (congrArg (fun value => (E source center meaning X).restrict value (reverseLineSub _))
        ((forwardLine source center meaning motion methodRead atRefl X).natural point sub))

private theorem reversed_fits {d : Nat} (point : (filler source center meaning motion methodRead atRefl X).family.total.At d) :
    ((reversed source center meaning motion methodRead atRefl X).apply point).1 =
      (line source center X).line point.1 := by
  let base := Q source center X
  let original := (forwardLine source center meaning motion methodRead atRefl X).apply point
  let index := (lexicalIndex source center X).apply point.1
  calc
    _ = base.restrict original.1 (reverseLineSub d) := rfl
    _ = base.restrict (base.restrict index CubeSub.weaken) (reverseLineSub d) := rfl
    _ = base.restrict index CubeSub.weaken :=
      (base.compose index CubeSub.weaken (reverseLineSub d)).trans
        (congrArg (base.restrict index) (reverseLine_weaken d))

def right : Arrow (filler source center meaning motion methodRead atRefl X) (target source center meaning X) :=
  ⟨(SignatureNativeLinePathSpans.nameMap (line source center X) (motiveFamily source center meaning X)
    (filler source center meaning motion methodRead atRefl X).family.projection
    (reversed source center meaning motion methodRead atRefl X) (reversed_fits source center meaning motion methodRead atRefl X)).value,
    fun _ => rfl⟩

theorem right_trajectory {d : Nat}
    (point : (filler source center meaning motion methodRead atRefl X).family.total.At d) :
    (SignatureNativeLinePathSpans.trajectory (line source center X) (motiveFamily source center meaning X)).apply
      ((right source center meaning motion methodRead atRefl X).value.apply point) =
      (reversed source center meaning motion methodRead atRefl X).apply point :=
  SignatureNativeLinePathSpans.nameMap_trajectory (line source center X) (motiveFamily source center meaning X)
    (filler source center meaning motion methodRead atRefl X).family.projection
    (reversed source center meaning motion methodRead atRefl X) (reversed_fits source center meaning motion methodRead atRefl X) point

/-- The right leg reads the original complete beta line with the exact old
    address and whole reversed cube at every generalized probe. -/
theorem right_reads {d : Nat} (point : (raw source center meaning motion methodRead atRefl X).At d) :
    (SignatureNativeLinePathSpans.trajectory (line source center X) (motiveFamily source center meaning X)).apply
      ((right source center meaning motion methodRead atRefl X).value.apply
        ((smallName source center meaning motion methodRead atRefl X).apply point)) =
      ((whole source center meaning motion methodRead atRefl).map X).apply point := by
  refine (right_trajectory source center meaning motion methodRead atRefl X
    ((smallName source center meaning motion methodRead atRefl X).apply point)).trans ?_
  exact congrArg (fun cube => (E source center meaning X).restrict cube (reverseLineSub d))
    (smallName_whole source center meaning motion methodRead atRefl X point)

/-- The unchanged method stays the upper signed read for every allowable
    filler, independently of any preferred Kan choice. -/
theorem right_method {d : Nat} (point : (filler source center meaning motion methodRead atRefl X).family.total.At d) :
    (endpoint (E source center meaning X) true).apply
      ((SignatureNativeLinePathSpans.trajectory (line source center X) (motiveFamily source center meaning X)).apply
        ((right source center meaning motion methodRead atRefl X).value.apply point)) =
      (originalMethod source center meaning motion methodRead X).apply point.1 := by
  exact (congrArg (endpoint (E source center meaning X) true).apply
    (right_trajectory source center meaning motion methodRead atRefl X point)).trans
    ((restrict_reverseLine_close (E source center meaning X) ((forwardLine source center meaning motion methodRead atRefl X).apply point) true).trans
      ((lower_reads (line source center X) (motiveFamily source center meaning X)
        (cap source center meaning motion methodRead atRefl X) point).trans
          (cap_reads source center meaning motion methodRead atRefl X point.1)))

/-- One actual native roof represents the entire evaluated beta, without
    selecting a filler or varying the source context. -/
def roof : Roof (one (site := site) X) (target source center meaning X) :=
  ⟨filler source center meaning motion methodRead atRefl X,
    left source center meaning motion methodRead atRefl X,
    right source center meaning motion methodRead atRefl X,
    left_marked source center meaning motion methodRead atRefl X⟩

theorem denominator_inverts :
    Nonempty (RoofLocalization.Inverse ((includeGraphs (S (site := site) X)).map
      (left source center meaning motion methodRead atRefl X))) :=
  ⟨inverts (hypercovers _) _ (left_marked source center meaning motion methodRead atRefl X)⟩

section Choices

variable (choice : Map (S (site := site) X) (raw source center meaning motion methodRead atRefl X))
  (over : choice.thenMap (rawBase source center meaning motion methodRead atRefl X) = Map.identityMap _)

include over in
private theorem choice_parameter {d : Nat} (point : (S (site := site) X).At d) :
    (choice.apply point).val.1 = point :=
  congrArg (fun map => map.apply point) over

def choose : Arrow (one (site := site) X) (filler source center meaning motion methodRead atRefl X) :=
  ⟨((one (site := site) X).family.projection.thenMap choice).thenMap
    (smallName source center meaning motion methodRead atRefl X), fun point =>
      choice_parameter source center meaning motion methodRead atRefl X choice over point.1⟩

theorem choose_split :
    (choose source center meaning motion methodRead atRefl X choice over).thenFamily
      (left source center meaning motion methodRead atRefl X) =
        FamilyMap.identityFamily (one (site := site) X).family.projection :=
  FamilyMap.equal_of_value_eq fun point => Sigma.ext
    (choice_parameter source center meaning motion methodRead atRefl X choice over point.1)
    (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))

abbrev chosenMap := (choose source center meaning motion methodRead atRefl X choice over).thenFamily
  (right source center meaning motion methodRead atRefl X)

/-- Any natural choice of complete fillers refines the same roof,
    preserving the entire evaluated beta path. -/
def refinement :
    Cocycle.Refinement (D := SignatureNativeUniverseRoofs.category (S (site := site) X)) Marked
      (graph (hypercovers (S (site := site) X)) (chosenMap source center meaning motion methodRead atRefl X choice over))
      (roof source center meaning motion methodRead atRefl X) :=
  ⟨choose source center meaning motion methodRead atRefl X choice over,
    choose_split source center meaning motion methodRead atRefl X choice over, rfl⟩

theorem choice_represents :
    (includeGraphs (S (site := site) X)).map (chosenMap source center meaning motion methodRead atRefl X choice over) =
      ofRoof (roof source center meaning motion methodRead atRefl X) :=
  refine_eq (refinement source center meaning motion methodRead atRefl X choice over)

theorem choices_agree (next : Map (S (site := site) X) (raw source center meaning motion methodRead atRefl X))
    (nextOver : next.thenMap (rawBase source center meaning motion methodRead atRefl X) = Map.identityMap _) :
    (includeGraphs (S (site := site) X)).map (chosenMap source center meaning motion methodRead atRefl X choice over) =
      (includeGraphs (S (site := site) X)).map (chosenMap source center meaning motion methodRead atRefl X next nextOver) :=
  (choice_represents source center meaning motion methodRead atRefl X choice over).trans
    (choice_represents source center meaning motion methodRead atRefl X next nextOver).symm

end Choices

/-- The original unmodified raw beta kernel selects one specific section
    of the marked all-filler denominator. -/
abbrev kernelMap := chosenMap source center meaning motion methodRead atRefl X
  (atModel source center meaning motion methodRead atRefl X)
  (atModel_over source center meaning motion methodRead atRefl X)

theorem kernel_represents :
    (includeGraphs (S (site := site) X)).map (kernelMap source center meaning motion methodRead atRefl X) =
      ofRoof (roof source center meaning motion methodRead atRefl X) :=
  choice_represents source center meaning motion methodRead atRefl X _ _

/-- The distinguished localized representative reads the actual compact
    computation emitted at the raw root, including the entire decoded path. -/
theorem kernel_whole {d : Nat} (point : (S (site := site) X).At d) :
    (readMotive source center meaning X).value.apply
      ((SignatureNativeLinePathSpans.trajectory (line source center X) (motiveFamily source center meaning X)).apply
        ((kernelMap source center meaning motion methodRead atRefl X).value.apply ((unitPoint (site := site) X).apply point))) =
      source.based.data.betaLineValue (source.based.data.computation.apply ((site.chart X).apply point)) :=
  (congrArg (readMotive source center meaning X).value.apply
    (right_reads source center meaning motion methodRead atRefl X
      ((atModel source center meaning motion methodRead atRefl X).apply point))).trans
    (chosen_lexical_whole source center meaning motion methodRead atRefl X point)

section ExteriorRanks

open SignatureNativeUniverseEnrichedRoofs
open SignatureNativeUniverseRelativeCotensor (literalCotensor)
open SignatureNativeUniverseCotensorLocalization (literalUniform)

variable (rank : Nat)

private abbrev cotensor := literalCotensor (S (site := site) X) rank
private abbrev uniform : MarkedCotensor (cotensor (site := site) X rank) :=
  literalUniform (S (site := site) X) rank

/-- Keep the original beta clock in the path target and allow any independent
    exterior parameters in the choice of its full filler. -/
def rankedRoof : RankedRoof (one (site := site) X) (target source center meaning X) rank :=
  ⟨filler source center meaning motion methodRead atRefl X,
    left source center meaning motion methodRead atRefl X,
    left_marked source center meaning motion methodRead atRefl X,
    Cube.constant (right source center meaning motion methodRead atRefl X)⟩

private abbrev original := rankedRoof source center meaning motion methodRead atRefl X rank
private abbrev relative := RankedRoof.relativeRoof (uniform (site := site) X rank)
  (original source center meaning motion methodRead atRefl X rank)

/-- Localize the rank-indexed comparison at the actual native relative
    cotensor pullback of the chosen marked denominator. -/
def namedRoof : Roof (one (site := site) X) ((cotensor (site := site) X rank).model (target source center meaning X)) :=
  (cotensor (site := site) X rank).nameRoof (relative source center meaning motion methodRead atRefl X rank)

variable (chosen : Cube (one (site := site) X) (filler source center meaning motion methodRead atRefl X) rank)
  (splits : chosen.thenMap (Cube.constant (left source center meaning motion methodRead atRefl X)) =
    Cube.identity (one (site := site) X) rank)

include splits in
private theorem name_square :
    (FamilyMap.identityFamily (one (site := site) X).family.projection).thenFamily
        ((cotensor (site := site) X rank).constantArrow (one (site := site) X)) =
      ((cotensor (site := site) X rank).name chosen).thenFamily
        ((cotensor (site := site) X rank).diagonal (Cube.constant (left source center meaning motion methodRead atRefl X))) :=
  (((cotensor (site := site) X rank).name_diagonal chosen (Cube.constant (left source center meaning motion methodRead atRefl X))).trans
    (congrArg (cotensor (site := site) X rank).name splits)).symm

private abbrev cone := RelativeCotensor.pullback (uniform (site := site) X rank)
  (left source center meaning motion methodRead atRefl X) (left_marked source center meaning motion methodRead atRefl X)

private def liftChoice :=
  (cone source center meaning motion methodRead atRefl X rank).lift
    (FamilyMap.identityFamily (one (site := site) X).family.projection)
    ((cotensor (site := site) X rank).name chosen)
    (name_square source center meaning motion methodRead atRefl X rank chosen splits)

private theorem liftReads :
    (Cube.constant (liftChoice source center meaning motion methodRead atRefl X rank chosen splits)).thenMap
      (RelativeCotensor.evaluate (uniform (site := site) X rank)
        (left source center meaning motion methodRead atRefl X) (left_marked source center meaning motion methodRead atRefl X)) =
      chosen := by
  let p := cone source center meaning motion methodRead atRefl X rank
  let t := cotensor (site := site) X rank
  exact (t.read_precompose (liftChoice source center meaning motion methodRead atRefl X rank chosen splits) p.right).symm.trans
    ((congrArg t.read (p.lift_right _ _ (name_square source center meaning motion methodRead atRefl X rank chosen splits))).trans
      (t.read_name chosen))

/-- Every exterior family of natural choices names an ordinary refinement
    of the same actual cotensor roof. -/
def rankedRefinement : Cocycle.Refinement (D := SignatureNativeUniverseRoofs.category (S (site := site) X)) Marked
    (graph (hypercovers (S (site := site) X))
      ((cotensor (site := site) X rank).name
        (chosen.thenMap (original source center meaning motion methodRead atRefl X rank).right)))
    (namedRoof source center meaning motion methodRead atRefl X rank) :=
  let t := cotensor (site := site) X rank
  let selected := liftChoice source center meaning motion methodRead atRefl X rank chosen splits
  ⟨selected, (cone source center meaning motion methodRead atRefl X rank).lift_left _ _
      (name_square source center meaning motion methodRead atRefl X rank chosen splits),
    (t.name_precompose selected (relative source center meaning motion methodRead atRefl X rank).right).symm.trans
      (congrArg t.name ((Cube.thenMap_assoc _ _ _).symm.trans
        (congrArg (fun (cube : Cube (one (site := site) X) (filler source center meaning motion methodRead atRefl X) rank) =>
          cube.thenMap (original source center meaning motion methodRead atRefl X rank).right)
          (liftReads source center meaning motion methodRead atRefl X rank chosen splits))))⟩

include splits in
theorem ranked_choice_represents :
    (includeGraphs (S (site := site) X)).map ((cotensor (site := site) X rank).name
      (chosen.thenMap (original source center meaning motion methodRead atRefl X rank).right)) =
        ofRoof (namedRoof source center meaning motion methodRead atRefl X rank) :=
  refine_eq (rankedRefinement source center meaning motion methodRead atRefl X rank chosen splits)

include splits in
theorem ranked_choices_agree
    (next : Cube (one (site := site) X) (filler source center meaning motion methodRead atRefl X) rank)
    (nextSplits : next.thenMap (Cube.constant (left source center meaning motion methodRead atRefl X)) =
      Cube.identity (one (site := site) X) rank) :
    (includeGraphs (S (site := site) X)).map ((cotensor (site := site) X rank).name
      (chosen.thenMap (original source center meaning motion methodRead atRefl X rank).right)) =
    (includeGraphs (S (site := site) X)).map ((cotensor (site := site) X rank).name
      (next.thenMap (original source center meaning motion methodRead atRefl X rank).right)) :=
  (ranked_choice_represents source center meaning motion methodRead atRefl X rank chosen splits).trans
    (ranked_choice_represents source center meaning motion methodRead atRefl X rank next nextSplits).symm

end ExteriorRanks

end
end NatCubical.Glue.Sections.SignatureNativeMovingCodeBetaLocalization
