import CubicalSignatureNativeCheckedTorusProfileMatching

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusProfileRankSelection

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open PrincipalMatching (SortCategory Diagram DiagramMap)
open SignatureIdentityCompiler (Context)
open SignatureMixedFramePullbacks (constantLine)
open SignatureNativeCheckedTorusFifthStrict renaming Diagram → CheckedDiagram
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ wedgeIn)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativeCheckedTorusRecordedArrows (PreservesHorns RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRelativeRankSelection (displays Motion downstream)
open SignatureNativeCheckedTorusRelativeRankSelection renaming Below → RankTable
open SignatureNativeCheckedTorusMovingMatching (Compatibility)
open SignatureNativeCheckedTorusProfileMatching (joint lifted lifted_profile lifted_start lifted_seed lifted_wedge lifted_arity lifted_branch constant_map)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape matchingCone)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} (D : CheckedDiagram.{u,u+1,u+1} J) (shape : Shape J)
  (P : Diagram.{u+1,u+1,u+1} J) (profile : DiagramMap (displays D) P)

private abbrev checked (i : shape.Node) := D.object (shape.sort i)
private abbrev toProfile (i : shape.Node) := profile.component (shape.sort i)
private abbrev family {i j : shape.Node} (edge : shape.Edge i j) := (D.family (shape.arrow edge)).value
private abbrev base {i j : shape.Node} (edge : shape.Edge i j) := D.base (shape.arrow edge)
private abbrev substitute {i j : shape.Node} (edge : shape.Edge i j) := tensor (Map.identityMap Globular.{u}) (base D shape edge)

variable (original : ∀ i : shape.Node, Original (checked D shape i))

private abbrev originalProfile (i : shape.Node) := (original i).map.value.thenMap (toProfile D shape P profile i)

/-- The upper checker horns and the original lower name agree in the
    entire exterior profile of the source. -/
abbrev SeedAt (i : shape.Node) := (atQ (checked D shape i) seedIn).thenMap (originalProfile D shape P profile original i) =
  (horns (checked D shape i)).thenMap (toProfile D shape P profile i)

/-- One whole checked name motion with its original exterior profile held fixed. -/
structure Row (i : shape.Node) where
  motion : Motion D shape original i
  fixesProfile : motion.line.map (toProfile D shape P profile i) = constantLine (originalProfile D shape P profile original i)

variable (boundary : shape.Node → Prop)
  (selected : ∀ i, boundary i → (atQ (checked D shape i) seedIn).thenMap (original i).map.value = horns (checked D shape i))

private abbrev stationary (i : shape.Node) (hit : boundary i) : Motion D shape original i :=
  Motion.stationary (selected i hit)

private def atBoundary (i : shape.Node) (hit : boundary i) : Row D shape P profile original i where
  motion := stationary D shape original boundary selected i hit
  fixesProfile := constant_map (original i).map.value (toProfile D shape P profile i)

/-- Keep the ordinary strict rank table, together with the invariant in
    the prescribed exterior profile for every member of the table. -/
structure Below (rank : Nat) where
  rows : RankTable D shape original boundary (stationary D shape original boundary selected) rank
  fixesProfile : ∀ i (present : shape.rank i < rank),
    (rows.row i present).line.map (toProfile D shape P profile i) = constantLine (originalProfile D shape P profile original i)

private def empty : Below D shape P profile original boundary selected 0 where
  rows := ⟨fun i present => False.elim (Nat.not_lt_zero (shape.rank i) present),
    fun {_ _} _ present => False.elim (Nat.not_lt_zero _ present),
    fun _ present _ => False.elim (Nat.not_lt_zero _ present)⟩
  fixesProfile _ present := False.elim (Nat.not_lt_zero _ present)

variable (readsRaw : ∀ {i j : shape.Node} (edge : shape.Edge i j),
    (original i).map.value.thenMap (family D shape edge) = (substitute D shape edge).thenMap (original j).map.value)
  (keepsHorns : ∀ {i j : shape.Node} (edge : shape.Edge i j),
    PreservesHorns (checked D shape i) (checked D shape j) (base D shape edge) (family D shape edge))

include readsRaw in
private theorem name_change {i j : shape.Node} (edge : shape.Edge i j) :
    (substitute D shape edge).thenMap (originalProfile D shape P profile original j) =
      (originalProfile D shape P profile original i).thenMap (P.arrow (shape.arrow edge)) := by
  have commutes : (family D shape edge).thenMap (toProfile D shape P profile j) =
      (toProfile D shape P profile i).thenMap (P.arrow (shape.arrow edge)) :=
    Map.equal_of_apply_eq fun point => (profile.commutes (shape.arrow edge) point).symm
  exact (congrArg (fun name => name.thenMap (toProfile D shape P profile j)) (readsRaw edge).symm).trans
    (congrArg (original i).map.value.thenMap commutes)

variable {rank : Nat} (prior : Below D shape P profile original boundary selected rank)
  {source : shape.Node} (atRank : shape.rank source = rank)

include atRank in
private theorem earlier {i : shape.Node} (edge : shape.Edge source i) : shape.rank i < rank := atRank ▸ shape.descends edge

private abbrev lower := downstream D shape original boundary (stationary D shape original boundary selected) prior.rows atRank

include readsRaw in
private theorem fixed_downstream {i : shape.Node} (edge : shape.Edge source i) :
    ((lower D shape P profile original boundary selected prior atRank).line edge).map (toProfile D shape P profile i) =
      (constantLine (originalProfile D shape P profile original source)).map (P.arrow (shape.arrow edge)) :=
  (congrArg (fun line => line.substitute (substitute D shape edge)) (prior.fixesProfile i (earlier shape atRank edge))).trans
    ((congrArg constantLine (name_change D shape P profile original (@readsRaw) edge)).trans
      (constant_map (originalProfile D shape P profile original source) (P.arrow (shape.arrow edge))).symm)

include readsRaw keepsHorns in
private theorem compatible : Compatibility shape (displays D) source (checked D shape source) (original source)
    (matchingCone shape (displays D) source) (lower D shape P profile original boundary selected prior atRank) where
  starts edge :=
    (congrArg (substitute D shape edge).thenMap (prior.rows.row _ (earlier shape atRank edge)).starts).trans (readsRaw edge).symm
  ends edge :=
    (congrArg (tensor (Map.identityMap FilledWedge.{u}) (base D shape edge)).thenMap
      (prior.rows.row _ (earlier shape atRank edge)).seed).trans (keepsHorns edge).symm
  wedge p edge :=
    ((prior.rows.row _ (earlier shape atRank edge)).wedge (p.1, (base D shape edge).apply p.2)).trans
      (congrArg (fun value => (checked D shape _).E.restrict value CubeSub.weaken)
        (congrArg (fun map => map.apply ((atQ (checked D shape source) wedgeIn).apply p)) (readsRaw edge)).symm)

variable (arity : ∀ i, Map (P.carrier (shape.sort i)) (Q (checked D shape i)))
  (over : ∀ i, (toProfile D shape P profile i).thenMap (arity i) = (checked D shape i).projection)
  (seed : SeedAt D shape P profile original source)
  (kan : Kan Cofibrations.original (joint D shape P profile source))

/-- Fill the newly reached rank over its full matching profile and
    all earlier compatible checker motions. -/
def interior : Row D shape P profile original source := by
  let target := lower D shape P profile original boundary selected prior atRank
  let fixed := @fixed_downstream J D shape P profile original boundary selected (@readsRaw) rank prior source atRank
  let fits := compatible D shape P profile original boundary selected (@readsRaw) (@keepsHorns) prior atRank
  exact ⟨⟨lifted D shape P profile source (original source) target (@fixed) fits seed kan,
    lifted_start D shape P profile source (original source) target (@fixed) fits seed kan,
    lifted_seed D shape P profile source (original source) target (@fixed) fits seed kan true,
    lifted_arity D shape P profile source (original source) target (@fixed) fits seed kan (arity source) (over source),
    lifted_wedge D shape P profile source (original source) target (@fixed) fits seed kan⟩,
    lifted_profile D shape P profile source (original source) target (@fixed) fits seed kan⟩

theorem interior_natural {i : shape.Node} (edge : shape.Edge source i) :
    (interior D shape P profile original boundary selected (@readsRaw) (@keepsHorns) prior atRank arity over seed kan).motion.line.map
      (family D shape edge) = (prior.rows.row i (earlier shape atRank edge)).line.substitute (substitute D shape edge) :=
  lifted_branch D shape P profile source (original source) (lower D shape P profile original boundary selected prior atRank)
    (@fixed_downstream J D shape P profile original boundary selected (@readsRaw) rank prior source atRank)
    (compatible D shape P profile original boundary selected (@readsRaw) (@keepsHorns) prior atRank) seed kan edge

variable [DecidablePred boundary] (closed : ∀ {i j : shape.Node}, shape.Edge i j → boundary i → boundary j)
  (seeds : ∀ i, ¬ boundary i → SeedAt D shape P profile original i)
  (matchingKan : ∀ i, ¬ boundary i → Kan Cofibrations.original (joint D shape P profile i))

private theorem newRank {i : shape.Node} (present : shape.rank i < rank+1) (late : ¬ shape.rank i < rank) :
    shape.rank i = rank := Nat.le_antisymm (Nat.le_of_lt_succ present) (Nat.le_of_not_gt late)

private def addRow (i : shape.Node) (present : shape.rank i < rank+1) : Row D shape P profile original i :=
  if early : shape.rank i < rank then ⟨prior.rows.row i early, prior.fixesProfile i early⟩
  else if hit : boundary i then atBoundary D shape P profile original boundary selected i hit
  else interior D shape P profile original boundary selected (@readsRaw) (@keepsHorns) prior (newRank shape present early)
    arity over (seeds i hit) (matchingKan i hit)

private theorem keeps_old (i : shape.Node) (present : shape.rank i < rank+1) (early : shape.rank i < rank) :
    (addRow D shape P profile original boundary selected (@readsRaw) (@keepsHorns) prior arity over seeds matchingKan i present).motion =
      prior.rows.row i early := by
  rw [addRow, dite_eq_left early]

include readsRaw in
omit [DecidablePred boundary] in
private theorem boundary_natural {i j : shape.Node} (edge : shape.Edge i j) (hit : boundary i) :
    (stationary D shape original boundary selected i hit).line.map (family D shape edge) =
      (stationary D shape original boundary selected j (closed edge hit)).line.substitute (substitute D shape edge) :=
  (constant_map (original i).map.value (family D shape edge)).trans (congrArg constantLine (readsRaw edge))

/-- Add the next rank without changing any prescribed boundary or
    any previously selected row or original exterior profile. -/
def extend : Below D shape P profile original boundary selected (rank+1) where
  rows := {
    row := fun i present => (addRow D shape P profile original boundary selected (@readsRaw) (@keepsHorns) prior arity over seeds matchingKan i present).motion
    natural := by
      intro i j edge present
      let row := addRow D shape P profile original boundary selected (@readsRaw) (@keepsHorns) prior arity over seeds matchingKan
      have lower : shape.rank j < rank := Nat.lt_of_lt_of_le (shape.descends edge) (Nat.le_of_lt_succ present)
      change (row i present).motion.line.map (family D shape edge) =
        (row j (Nat.lt_trans (shape.descends edge) present)).motion.line.substitute (substitute D shape edge)
      rw [keeps_old D shape P profile original boundary selected (@readsRaw) (@keepsHorns) prior arity over seeds matchingKan j _ lower]
      by_cases early : shape.rank i < rank
      · rw [keeps_old D shape P profile original boundary selected (@readsRaw) (@keepsHorns) prior arity over seeds matchingKan i _ early]
        exact prior.rows.natural edge early
      · unfold row addRow
        rw [dite_eq_right early]
        by_cases hit : boundary i
        · rw [dite_eq_left hit, prior.rows.fixed j lower (closed edge hit)]
          exact boundary_natural D shape original boundary selected (@readsRaw) (@closed) edge hit
        · rw [dite_eq_right hit]
          exact interior_natural D shape P profile original boundary selected (@readsRaw) (@keepsHorns) prior
            (newRank shape present early) arity over (seeds i hit) (matchingKan i hit) edge
    fixed := by
      intro i present hit
      change (addRow D shape P profile original boundary selected (@readsRaw) (@keepsHorns) prior arity over seeds matchingKan i present).motion = _
      by_cases early : shape.rank i < rank
      · exact (keeps_old D shape P profile original boundary selected (@readsRaw) (@keepsHorns) prior arity over seeds matchingKan i _ early).trans
          (prior.rows.fixed i early hit)
      · rw [addRow, dite_eq_right early, dite_eq_left hit]
        rfl }
  fixesProfile i present :=
    (addRow D shape P profile original boundary selected (@readsRaw) (@keepsHorns) prior arity over seeds matchingKan i present).fixesProfile

/-- Normalize the whole ranked diagram over its original fixed exterior
    profile and its exact selected boundary. -/
def normalize : (rank : Nat) → Below D shape P profile original boundary selected rank
  | 0 => empty D shape P profile original boundary selected
  | n+1 => extend D shape P profile original boundary selected (@readsRaw) (@keepsHorns) (normalize n) arity over
      (@closed) seeds matchingKan

variable (bound : Nat) (bounded : ∀ i, shape.rank i < bound)

private abbrev table := normalize D shape P profile original boundary selected (@readsRaw) (@keepsHorns) arity over (@closed) seeds matchingKan bound

/-- The reselected model at each node keeps its original checked prefix. -/
def model (i : shape.Node) : RecordedModel D :=
  ⟨shape.sort i, ((table D shape P profile original boundary selected (@readsRaw) (@keepsHorns) arity over (@closed) seeds matchingKan bound).rows.row i
    (bounded i)).checkedUpper⟩

/-- The original prefix arrow carries the full selected name by a strict equation. -/
def map {i j : shape.Node} (edge : shape.Edge i j) : RecordedArrow D
    (model D shape P profile original boundary selected (@readsRaw) (@keepsHorns) arity over (@closed) seeds matchingKan bound bounded i)
    (model D shape P profile original boundary selected (@readsRaw) (@keepsHorns) arity over (@closed) seeds matchingKan bound bounded j) where
  old := shape.arrow edge
  agrees := congrArg (fun line => line.endpoint true)
    ((table D shape P profile original boundary selected (@readsRaw) (@keepsHorns) arity over (@closed) seeds matchingKan bound).rows.natural edge (bounded i))

theorem map_comp {i j k : shape.Node} (first : shape.Edge i j) (next : shape.Edge j k) :
    map D shape P profile original boundary selected (@readsRaw) (@keepsHorns) arity over (@closed) seeds matchingKan bound bounded
      (shape.compose first next) =
      (map D shape P profile original boundary selected (@readsRaw) (@keepsHorns) arity over (@closed) seeds matchingKan bound bounded first).thenMap
      (map D shape P profile original boundary selected (@readsRaw) (@keepsHorns) arity over (@closed) seeds matchingKan bound bounded next) :=
  RecordedArrow.ext (shape.arrow_compose first next)

/-- The original entire exterior name reads identically at the selected upper cap. -/
theorem model_profile (i : shape.Node) :
    (model D shape P profile original boundary selected (@readsRaw) (@keepsHorns) arity over (@closed) seeds matchingKan bound bounded i).geometry.map.value.thenMap
      (toProfile D shape P profile i) = originalProfile D shape P profile original i :=
  congrArg (fun line => line.endpoint true)
    ((table D shape P profile original boundary selected (@readsRaw) (@keepsHorns) arity over (@closed) seeds matchingKan bound).fixesProfile i
      (bounded i))

/-- At a prescribed boundary node the selected model is literally the
    original stationary checked model. -/
theorem model_fixed (i : shape.Node) (hit : boundary i) :
    model D shape P profile original boundary selected (@readsRaw) (@keepsHorns) arity over (@closed) seeds matchingKan bound bounded i =
      ⟨shape.sort i, (stationary D shape original boundary selected i hit).checkedUpper⟩ :=
  congrArg (fun motion : Motion D shape original i => RecordedModel.mk (shape.sort i) motion.checkedUpper)
    ((table D shape P profile original boundary selected (@readsRaw) (@keepsHorns) arity over (@closed) seeds matchingKan bound).rows.fixed i
      (bounded i) hit)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusProfileRankSelection
