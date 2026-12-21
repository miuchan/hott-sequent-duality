import CubicalSignatureNativeCheckedTorusRelativeMatching

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRelativeRankSelection

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open ConstructorIdentityIntegration (NamedLine)
open PrincipalMatching (SortCategory)
open SignatureMixedFramePullbacks (constantLine)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow PreservesHorns)
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ wedgeIn originalWedge hornEnd)
open SignatureNativeCheckedTorusRecordedGuard (Recorded horns seedIn)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeRawTorusProduct (Wedge)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape matchingCone)
open SignatureNativeCheckedTorusMovingMatching (Downstream Compatibility branch)

universe u

noncomputable section

private theorem line_ext {A E : Context.{u}} {first next : NamedLine A E}
    (values : @first.value = @next.value) (ends : first.endpoint = next.endpoint) : first = next := by
  cases first
  cases next
  cases values
  cases ends
  rfl

private theorem constant_map {A E B : Context.{u}} (name : Map A E) (along : Map E B) :
    (constantLine name).map along = constantLine (name.thenMap along) :=
  line_ext (funext fun _ => funext fun p => (along.natural (name.apply p) CubeSub.weaken).symm) rfl

variable {J : SortCategory.{u+1,u+1}} (D : Diagram.{u,u+1,u+1} J) (shape : Shape J)

/-- Keep the display maps themselves as the diagram of cube presheaves. -/
def displays : PrincipalMatching.Diagram.{u+1,u+1,u+1} J where
  carrier i := (D.object i).E
  arrow edge := (D.family edge).value
  identity {i _} point := congrArg (fun map => map.apply point) (D.family_id i)
  compose first next point := (congrArg (fun map => map.apply point) (D.family_comp first next)).symm

private abbrev checked (i : shape.Node) := D.object (shape.sort i)
private abbrev space (i : shape.Node) := Q (checked D shape i)
private abbrev domain (i : shape.Node) := Product Globular.{u} (space D shape i)
private abbrev family {i j : shape.Node} (edge : shape.Edge i j) := D.family (shape.arrow edge)
private abbrev base {i j : shape.Node} (edge : shape.Edge i j) := D.base (shape.arrow edge)
private abbrev substitution {i j : shape.Node} (edge : shape.Edge i j) :=
  tensor (Map.identityMap Globular.{u}) (base D shape edge)

private theorem substitution_comp {i j k : shape.Node} (first : shape.Edge i j) (next : shape.Edge j k) :
    substitution D shape (shape.compose first next) =
      (substitution D shape first).thenMap (substitution D shape next) :=
  Map.equal_of_apply_eq fun point => Prod.ext rfl (congrArg (fun map => map.apply point.2)
    ((congrArg (fun edge : J.Hom (shape.sort i) (shape.sort k) => D.base edge) (shape.arrow_compose first next)).trans
      (D.base_comp (shape.arrow first) (shape.arrow next))))

private abbrev cone (i : shape.Node) := matchingCone shape (displays D) i

private theorem cone_over {i j : shape.Node} (edge : shape.Edge i j) :
    ((cone D shape i).thenMap (branch shape (displays D) i edge)).thenMap (checked D shape j).projection =
      (checked D shape i).projection.thenMap (base D shape edge) :=
  Map.equal_of_apply_eq (family D shape edge).over

/-- Actual relative matching map, retaining the checked source
    parameter and all target display values. -/
abbrev joint (i : shape.Node) := SignatureNativeCheckedTorusRelativeMatching.joint shape (displays D) i
  (checked D shape i) (space D shape) (fun j => (checked D shape j).projection) (@base J D shape i)
  (cone D shape i) (@cone_over J D shape i)

variable (original : ∀ i : shape.Node, Original (checked D shape i))

/-- The data carried at a vertex of a compatible reselected diagram. -/
structure Motion (i : shape.Node) where
  line : NamedLine (domain D shape i) (checked D shape i).E
  starts : line.endpoint false = (original i).map.value
  seed : (atQ (checked D shape i) seedIn).thenMap (line.endpoint true) = horns (checked D shape i)
  parameter : line.map (checked D shape i).projection = constantLine (snd Globular.{u} (space D shape i))
  wedge : ∀ {d} (p : (Product Wedge.{u} (space D shape i)).At d),
    line.value ((atQ (checked D shape i) wedgeIn).apply p) =
      (checked D shape i).E.restrict ((originalWedge (checked D shape i) (original i)).apply p) CubeSub.weaken

namespace Motion

variable {D shape original} {i : shape.Node} (motion : Motion D shape original i)

/-- The upper cap is an actual checked name in the original display. -/
def checkedUpper : Recorded (checked D shape i) where
  map := ⟨motion.line.endpoint true, fun p => congrArg (fun value => (value.endpoint true).apply p) motion.parameter⟩
  selected_seed := motion.seed

/-- An already checked name is a constant boundary row. -/
def stationary (selected : (atQ (checked D shape i) seedIn).thenMap (original i).map.value = horns (checked D shape i)) :
    Motion D shape original i where
  line := constantLine (original i).map.value
  starts := rfl
  seed := selected
  parameter := (constant_map (original i).map.value (checked D shape i).projection).trans
    (congrArg constantLine (Map.equal_of_apply_eq (original i).map.over))
  wedge _ := rfl

end Motion

variable (boundary : shape.Node → Prop) (prescribed : ∀ i, boundary i → Motion D shape original i)

/-- A strict table on all nodes below the indicated rank. -/
structure Below (rank : Nat) where
  row : ∀ i, shape.rank i < rank → Motion D shape original i
  natural : ∀ {i j} (edge : shape.Edge i j) (present : shape.rank i < rank),
    ((row i present).line.map (family D shape edge).value) =
      (row j (Nat.lt_trans (shape.descends edge) present)).line.substitute (substitution D shape edge)
  fixed : ∀ i (present : shape.rank i < rank) (hit : boundary i), row i present = prescribed i hit

private def empty : Below D shape original boundary prescribed 0 where
  row i present := False.elim (Nat.not_lt_zero (shape.rank i) present)
  natural {i _} _ present := False.elim (Nat.not_lt_zero (shape.rank i) present)
  fixed i present _ := False.elim (Nat.not_lt_zero (shape.rank i) present)

variable {rank : Nat} (known : Below D shape original boundary prescribed rank)
  {source : shape.Node} (atRank : shape.rank source = rank)

include atRank in
private theorem earlier {i : shape.Node} (edge : shape.Edge source i) : shape.rank i < rank :=
  atRank ▸ shape.descends edge

/-- All outgoing motions form the literal matching request for a new rank. -/
def downstream : Downstream shape (displays D) source (domain D shape source) where
  line edge := (known.row _ (earlier shape atRank edge)).line.substitute (substitution D shape edge)
  commutes edge further :=
    (congrArg (fun line => line.substitute (substitution D shape edge))
      (known.natural further (earlier shape atRank edge))).trans
        (congrArg ((known.row _ (earlier shape atRank (shape.compose edge further))).line).substitute
          (substitution_comp D shape edge further).symm)

private theorem downstream_fixed {i : shape.Node} (edge : shape.Edge source i) :
    ((downstream D shape original boundary prescribed known atRank).line edge).map (checked D shape i).projection =
      constantLine ((snd Globular.{u} (space D shape source)).thenMap (base D shape edge)) :=
  congrArg (fun line => line.substitute (substitution D shape edge)) (known.row i (earlier shape atRank edge)).parameter

variable (readsRaw : ∀ {i j : shape.Node} (edge : shape.Edge i j),
  (original i).map.value.thenMap (family D shape edge).value =
    (substitution D shape edge).thenMap (original j).map.value)
  (keepsHorns : ∀ {i j : shape.Node} (edge : shape.Edge i j),
    PreservesHorns (checked D shape i) (checked D shape j) (base D shape edge) (family D shape edge).value)

include readsRaw keepsHorns in
private theorem compatible : Compatibility shape (displays D) source (checked D shape source) (original source)
    (cone D shape source) (downstream D shape original boundary prescribed known atRank) where
  starts edge :=
    (congrArg (substitution D shape edge).thenMap (known.row _ (earlier shape atRank edge)).starts).trans
      (readsRaw edge).symm
  ends edge :=
    (congrArg (tensor (Map.identityMap FilledWedge.{u}) (base D shape edge)).thenMap
      (known.row _ (earlier shape atRank edge)).seed).trans (keepsHorns edge).symm
  wedge p edge :=
    ((known.row _ (earlier shape atRank edge)).wedge (p.1, (base D shape edge).apply p.2)).trans
      (congrArg (fun value => (checked D shape _).E.restrict value CubeSub.weaken)
        (congrArg (fun map => map.apply ((atQ (checked D shape source) wedgeIn).apply p)) (readsRaw edge)).symm)

variable (kan : Kan Cofibrations.original (joint D shape source))

/-- A node is filled relative to every already known strictly lower
    node, preserving its original exterior parameter and wedge. -/
def interior : Motion D shape original source := by
  let knownTarget := downstream D shape original boundary prescribed known atRank
  let fixed := @downstream_fixed J D shape original boundary prescribed rank known source atRank
  let fits := compatible D shape original boundary prescribed known atRank (@readsRaw) (@keepsHorns)
  let project := fun j => (checked D shape j).projection
  exact ⟨SignatureNativeCheckedTorusRelativeMatching.lifted shape (displays D) source (checked D shape source)
      (space D shape) project (@base J D shape source) (cone D shape source) (@cone_over J D shape source)
      knownTarget fixed (original source) fits kan,
    SignatureNativeCheckedTorusRelativeMatching.lifted_start shape (displays D) source (checked D shape source)
      (space D shape) project (@base J D shape source) (cone D shape source) (@cone_over J D shape source)
      knownTarget fixed (original source) fits kan,
    SignatureNativeCheckedTorusRelativeMatching.lifted_seed shape (displays D) source (checked D shape source)
      (space D shape) project (@base J D shape source) (cone D shape source) (@cone_over J D shape source)
      knownTarget fixed (original source) fits kan true,
    SignatureNativeCheckedTorusRelativeMatching.lifted_parameter shape (displays D) source (checked D shape source)
      (space D shape) project (@base J D shape source) (cone D shape source) (@cone_over J D shape source)
      knownTarget fixed (original source) fits kan,
    SignatureNativeCheckedTorusRelativeMatching.lifted_wedge shape (displays D) source (checked D shape source)
      (space D shape) project (@base J D shape source) (cone D shape source) (@cone_over J D shape source)
      knownTarget fixed (original source) fits kan⟩

theorem interior_natural {i : shape.Node} (edge : shape.Edge source i) :
    (interior D shape original boundary prescribed known atRank (@readsRaw) (@keepsHorns) kan).line.map
      (family D shape edge).value = (known.row i (earlier shape atRank edge)).line.substitute (substitution D shape edge) :=
  SignatureNativeCheckedTorusRelativeMatching.lifted_branch shape (displays D) source (checked D shape source)
    (space D shape) (fun j => (checked D shape j).projection) (@base J D shape source)
    (cone D shape source) (@cone_over J D shape source)
    (downstream D shape original boundary prescribed known atRank)
    (@downstream_fixed J D shape original boundary prescribed rank known source atRank) (original source)
    (compatible D shape original boundary prescribed known atRank (@readsRaw) (@keepsHorns)) kan edge

variable [decides : DecidablePred boundary]
  (closed : ∀ {i j : shape.Node}, shape.Edge i j → boundary i → boundary j)
  (boundaryNatural : ∀ {i j : shape.Node} (edge : shape.Edge i j) (hit : boundary i),
    ((prescribed i hit).line.map (family D shape edge).value) =
      (prescribed j (closed edge hit)).line.substitute (substitution D shape edge))
  (matchingKan : ∀ i : shape.Node, ¬ boundary i → Kan Cofibrations.original (joint D shape i))

private theorem newest {i : shape.Node} (present : shape.rank i < rank + 1) (late : ¬ shape.rank i < rank) :
    shape.rank i = rank := Nat.le_antisymm (Nat.le_of_lt_succ present) (Nat.le_of_not_gt late)

private def nextRow (i : shape.Node) (present : shape.rank i < rank + 1) : Motion D shape original i :=
  if early : shape.rank i < rank then known.row i early
  else if hit : boundary i then prescribed i hit
  else interior D shape original boundary prescribed known (newest shape present early) (@readsRaw) (@keepsHorns) (matchingKan i hit)

private theorem nextRow_old (i : shape.Node) (present : shape.rank i < rank + 1) (early : shape.rank i < rank) :
    nextRow D shape original boundary prescribed known (@readsRaw) (@keepsHorns) matchingKan i present = known.row i early := by
  unfold nextRow
  exact dite_eq_left early

/-- Extend the strict diagram by one rank. No boundary row is
    reselected, and all newly admitted edges commute as whole lines. -/
def extend : Below D shape original boundary prescribed (rank + 1) where
  row := nextRow D shape original boundary prescribed known (@readsRaw) (@keepsHorns) matchingKan
  natural {i j} edge present := by
    have lower : shape.rank j < rank := Nat.lt_of_lt_of_le (shape.descends edge) (Nat.le_of_lt_succ present)
    have targetReads := nextRow_old D shape original boundary prescribed known (@readsRaw) (@keepsHorns)
      matchingKan j (Nat.lt_trans (shape.descends edge) present) lower
    change ((nextRow D shape original boundary prescribed known (@readsRaw) (@keepsHorns) matchingKan i present).line.map
      (family D shape edge).value) =
        (nextRow D shape original boundary prescribed known (@readsRaw) (@keepsHorns) matchingKan j
          (Nat.lt_trans (shape.descends edge) present)).line.substitute (substitution D shape edge)
    rw [targetReads]
    by_cases early : shape.rank i < rank
    · rw [nextRow_old D shape original boundary prescribed known (@readsRaw) (@keepsHorns) matchingKan i present early]
      exact known.natural edge early
    · rw [nextRow, dite_eq_right early]
      by_cases hit : boundary i
      · rw [dite_eq_left hit, known.fixed j lower (closed edge hit)]
        exact boundaryNatural edge hit
      · rw [dite_eq_right hit]
        exact interior_natural D shape original boundary prescribed known (newest shape present early)
          (@readsRaw) (@keepsHorns) (matchingKan i hit) edge
  fixed i present hit := by
    change nextRow D shape original boundary prescribed known (@readsRaw) (@keepsHorns) matchingKan i present = prescribed i hit
    by_cases early : shape.rank i < rank
    · exact (nextRow_old D shape original boundary prescribed known (@readsRaw) (@keepsHorns) matchingKan i present early).trans
        (known.fixed i early hit)
    · rw [nextRow, dite_eq_right early, dite_eq_left hit]

/-- Normalize a ranked diagram against its entire specified boundary.
    Each induction step uses actual relative matching Kan and the
    two specified checker-seed equations, before any localization. -/
def normalize : (bound : Nat) → Below D shape original boundary prescribed bound
  | 0 => empty D shape original boundary prescribed
  | n+1 => extend D shape original boundary prescribed
      (normalize n) (@readsRaw) (@keepsHorns) (@closed) (@boundaryNatural) matchingKan

variable (bound : Nat) (bounded : ∀ i : shape.Node, shape.rank i < bound)

private abbrev finished := normalize D shape original boundary prescribed (@readsRaw) (@keepsHorns)
  (@closed) (@boundaryNatural) matchingKan bound

/-- The actual checker-selected model at each vertex of the strict diagram. -/
def model (i : shape.Node) : RecordedModel D :=
  ⟨shape.sort i, ((finished D shape original boundary prescribed (@readsRaw) (@keepsHorns)
    (@closed) (@boundaryNatural) matchingKan bound).row i (bounded i)).checkedUpper⟩

/-- Each strict diagram arrow has its original prefix and reads the whole
    reselected fifth name at its original target. -/
def map {i j : shape.Node} (edge : shape.Edge i j) :
    RecordedArrow D
      (model D shape original boundary prescribed (@readsRaw) (@keepsHorns) (@closed) (@boundaryNatural) matchingKan bound bounded i)
      (model D shape original boundary prescribed (@readsRaw) (@keepsHorns) (@closed) (@boundaryNatural) matchingKan bound bounded j) where
  old := shape.arrow edge
  agrees := congrArg (fun line => line.endpoint true)
    ((finished D shape original boundary prescribed (@readsRaw) (@keepsHorns) (@closed) (@boundaryNatural)
      matchingKan bound).natural edge (bounded i))

theorem map_comp {i j k : shape.Node} (first : shape.Edge i j) (next : shape.Edge j k) :
    map D shape original boundary prescribed (@readsRaw) (@keepsHorns) (@closed) (@boundaryNatural) matchingKan bound bounded
      (shape.compose first next) =
      (map D shape original boundary prescribed (@readsRaw) (@keepsHorns) (@closed) (@boundaryNatural) matchingKan bound bounded first).thenMap
      (map D shape original boundary prescribed (@readsRaw) (@keepsHorns) (@closed) (@boundaryNatural) matchingKan bound bounded next) :=
  RecordedArrow.ext (shape.arrow_compose first next)

abbrev boundaryModel (i : shape.Node) (hit : boundary i) : RecordedModel D :=
  ⟨shape.sort i, (prescribed i hit).checkedUpper⟩

theorem model_fixed (i : shape.Node) (hit : boundary i) :
    model D shape original boundary prescribed (@readsRaw) (@keepsHorns) (@closed) (@boundaryNatural) matchingKan bound bounded i =
    boundaryModel D shape original boundary prescribed i hit :=
  congrArg (fun motion : Motion D shape original i => RecordedModel.mk (shape.sort i) motion.checkedUpper)
    ((finished D shape original boundary prescribed (@readsRaw) (@keepsHorns) (@closed) (@boundaryNatural)
      matchingKan bound).fixed i (bounded i) hit)

def boundaryMap {i j : shape.Node} (edge : shape.Edge i j) (hit : boundary i) : RecordedArrow D
    (boundaryModel D shape original boundary prescribed i hit)
    (boundaryModel D shape original boundary prescribed j (closed edge hit)) where
  old := shape.arrow edge
  agrees := congrArg (fun line => line.endpoint true) (boundaryNatural edge hit)

private theorem retag_arrow {A A' B B' : RecordedModel D} (left : A = A') (right : B = B')
    (one : RecordedArrow D A B) (two : RecordedArrow D A' B') (same : HEq one.old two.old) : HEq one two := by
  cases left
  cases right
  exact heq_of_eq (RecordedArrow.ext (eq_of_heq same))

/-- Boundary arrows are the prescribed strict arrows after identifying
    their exactly retained source and target labels. -/
theorem map_fixed {i j : shape.Node} (edge : shape.Edge i j) (hit : boundary i) :
    HEq (map D shape original boundary prescribed (@readsRaw) (@keepsHorns) (@closed) (@boundaryNatural) matchingKan bound bounded edge)
      (boundaryMap D shape original boundary prescribed (@closed) (@boundaryNatural) edge hit) :=
  retag_arrow D
    (model_fixed D shape original boundary prescribed (@readsRaw) (@keepsHorns) (@closed) (@boundaryNatural) matchingKan bound bounded i hit)
    (model_fixed D shape original boundary prescribed (@readsRaw) (@keepsHorns) (@closed) (@boundaryNatural) matchingKan bound bounded j (closed edge hit))
    _ _ HEq.rfl

section ConstantBoundary

variable {fixedBoundary : shape.Node → Prop}
  (boundaryClosed : ∀ {i j : shape.Node}, shape.Edge i j → fixedBoundary i → fixedBoundary j)
  (boundarySelected : ∀ i, fixedBoundary i →
    (atQ (checked D shape i) seedIn).thenMap (original i).map.value = horns (checked D shape i))

private abbrev stationaryRow (i : shape.Node) (hit : fixedBoundary i) :=
  Motion.stationary (boundarySelected i hit)

include readsRaw in
private theorem stationary_natural {i j : shape.Node} (edge : shape.Edge i j) (hit : fixedBoundary i) :
    ((stationaryRow D shape original boundarySelected i hit).line.map (family D shape edge).value) =
      (stationaryRow D shape original boundarySelected j (boundaryClosed edge hit)).line.substitute (substitution D shape edge) :=
  (constant_map (original i).map.value (family D shape edge).value).trans (congrArg constantLine (readsRaw edge))

variable [DecidablePred fixedBoundary]
  (interiorKan : ∀ i : shape.Node, ¬ fixedBoundary i → Kan Cofibrations.original (joint D shape i))
  (ceiling : Nat)

/-- Prescribed already selected boundary names are held constantly.
    Their exact arrow compatibility follows from the original diagram. -/
abbrev normalizeSelectedBoundary := normalize D shape original fixedBoundary (stationaryRow D shape original boundarySelected)
  (@readsRaw) (@keepsHorns) (@boundaryClosed) (@stationary_natural J D shape original (@readsRaw) fixedBoundary
    (@boundaryClosed) boundarySelected) interiorKan ceiling

end ConstantBoundary

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRelativeRankSelection
