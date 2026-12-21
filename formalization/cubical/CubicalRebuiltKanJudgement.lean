import CubicalFormationReindex
import CubicalCheckedKanJudgement
import CubicalRussellIsoPathReindex

namespace NatCubical.Glue.Sections.RebuiltKanJudgement

open BoundSides (CubeSub)
open AnnotatedJudgementCheck (Language CodedMap RawBox)
open FormationCompiler (Comparison Derivation Rebuilt)
open ScheduledRussellProducts (Small)
open JudgementCompiler (JudgementResult)

section Comparisons

variable {old localContext : Presheaf.{0}} {original : Small old}
variable {left right further : Small localContext} {change : Map localContext old}

private def inverseIso (iso : FibrantIso left right) : FibrantIso right left where
  forward := iso.backward
  backward := iso.forward
  backward_forward := iso.forward_backward
  forward_backward := iso.backward_forward
  forward_preserves := iso.backward_preserves
  backward_preserves := iso.forward_preserves

private theorem backward_projects (c : Comparison right original change)
    (member : (original.reindex change).family.total.At d) :
    c.map.value.apply (c.iso.backward.value.apply member) =
      (original.family.reindexFamilyMap change).value.apply member := by
  have eq := Fibrant.reindexIso_forward_project c.map c.lift c.preserves (c.iso.backward.value.apply member)
  change (original.family.reindexFamilyMap change).value.apply
    (c.iso.forward.value.apply (c.iso.backward.value.apply member)) = _ at eq
  rw [c.iso.forward_backward] at eq
  exact eq.symm

/-- Change between two rebuilt presentations of the same pulled family. -/
def convert (lhs : Comparison left original change) (rhs : Comparison right original change) :
    FibrantIso left right :=
  lhs.iso.thenIso (inverseIso rhs.iso)

theorem convert_projects (lhs : Comparison left original change) (rhs : Comparison right original change)
    (member : left.family.total.At d) :
    rhs.map.value.apply ((convert lhs rhs).forward.value.apply member) =
      lhs.map.value.apply member := by
  change rhs.map.value.apply (rhs.iso.backward.value.apply (lhs.iso.forward.value.apply member)) =
    lhs.map.value.apply member
  exact (backward_projects rhs (lhs.iso.forward.value.apply member)).trans
    (Fibrant.reindexIso_forward_project lhs.map lhs.lift lhs.preserves member)

/-- The change of presentation is characterized by its two actual
    projections, so dependent equality can be reflected at a common boundary. -/
theorem convert_eq_iff (lhs : Comparison left original change) (rhs : Comparison right original change)
    (before : left.family.total.At d) (after : right.family.total.At d) :
    (convert lhs rhs).forward.value.apply before = after ↔
      left.family.projection.apply before = right.family.projection.apply after ∧
        lhs.map.value.apply before = rhs.map.value.apply after := by
  constructor
  · intro same
    constructor
    · have proj := (convert lhs rhs).forward.over before
      rw [same] at proj
      exact proj.symm
    · rw [← same, convert_projects]
  · rintro ⟨bases, values⟩
    apply rhs.lift.ext
    · exact ((convert lhs rhs).forward.over before).trans bases
    · exact (convert_projects lhs rhs before).trans values

/-- Converting through an intermediate rebuilt presentation leaves
    the actual member unchanged. -/
theorem convert_trans (lhs : Comparison left original change) (middle : Comparison right original change)
    (rhs : Comparison further original change) (member : left.family.total.At d) :
    (convert middle rhs).forward.value.apply ((convert lhs middle).forward.value.apply member) =
      (convert lhs rhs).forward.value.apply member := by
  apply rhs.lift.ext
  · exact (((convert middle rhs).forward.over _).trans ((convert lhs middle).forward.over member)).trans
      ((convert lhs rhs).forward.over member).symm
  · rw [convert_projects, convert_projects, convert_projects]

end Comparisons

section Iterated

variable {base middle localContext : Presheaf.{0}} {old : Small base}
variable (tree : Derivation base old) (outer : Map middle base) (inner : Map localContext middle)

abbrev afterFirst := tree.rebuild outer
abbrev afterSecond := (afterFirst tree outer).tree.rebuild inner
abbrev atComposite := tree.rebuild (inner.thenMap outer)

def sequentialComparison : Comparison (afterSecond tree outer inner).value old (inner.thenMap outer) :=
  let left := (afterSecond tree outer inner).comparison
  let right := (afterFirst tree outer).comparison
  ⟨left.map.thenFamily right.map, left.lift.thenLift right.lift,
    FamilyMap.Preserves.thenFamily left.preserves right.preserves⟩

/-- Rebuilding domain-dependent formations after successive substitutions
    has an exact Kan conversion to rebuilding along their composite. -/
def successiveIso : FibrantIso (afterSecond tree outer inner).value (atComposite tree outer inner).value :=
  convert (sequentialComparison tree outer inner) (atComposite tree outer inner).comparison

theorem successive_projects (member : (afterSecond tree outer inner).value.family.total.At d) :
    (atComposite tree outer inner).comparison.map.value.apply
      ((successiveIso tree outer inner).forward.value.apply member) =
      (afterFirst tree outer).comparison.map.value.apply
        ((afterSecond tree outer inner).comparison.map.value.apply member) :=
  convert_projects (sequentialComparison tree outer inner) (atComposite tree outer inner).comparison member

end Iterated

section Results

variable {context : Presheaf.{0}} {before after : Small context}
  {site : context.At d} {member : before.family.total.At d}

private def actualMember (input : JudgementResult site member) : before.family.total.At d :=
  cast (congrArg (fun type : Small context => type.family.total.At d) input.atType) input.member

private theorem actualMember_exact (input : JudgementResult site member) :
    actualMember input = member := by
  obtain ⟨type, value, over, typeEq, valueEq⟩ := input
  cases typeEq
  exact eq_of_heq valueEq

private theorem uniqueResult (first second : JudgementResult site member) : first = second := by
  obtain ⟨_, _, _, rfl, firstEq⟩ := first
  obtain ⟨_, _, _, rfl, secondEq⟩ := second
  cases firstEq
  cases secondEq
  rfl

/-- The scheduled output's actual member goes through the conversion
    map, and the original judgement's fibre index is retained. -/
def translateResult (iso : FibrantIso before after) (input : JudgementResult site member) :
    JudgementResult site (iso.forward.value.apply member) where
  type := after
  member := iso.forward.value.apply (actualMember input)
  over := by
    rw [iso.forward.over]
    change before.family.projection.apply (actualMember input) = site
    obtain ⟨type, value, over, typeEq, valueEq⟩ := input
    cases typeEq
    exact over
  atType := rfl
  atValue := heq_of_eq (congrArg iso.forward.value.apply (actualMember_exact input))

end Results

section Interpreted

variable {source target : Language} {coded : CodedMap source target}
variable {old localContext : Presheaf.{0}} {original : Small old}
variable {presented : Small localContext} {change : Map localContext old}
variable (comparison : Comparison presented original change) (parameter : Map target.family localContext)
variable (model : FamilyMap coded.map original.family.projection (parameter.thenMap change))

private def liftCode {d : Nat} (value : source.family.At d) : presented.family.total.At d :=
  comparison.lift.lift (parameter.apply (coded.map.apply value)) (model.value.apply value) (model.over value)

private theorem liftCode_over {d : Nat} (value : source.family.At d) :
    presented.family.projection.apply (liftCode comparison parameter model value) =
      parameter.apply (coded.map.apply value) :=
  comparison.lift.lift_parameter _ _ _

private theorem liftCode_projects {d : Nat} (value : source.family.At d) :
    comparison.map.value.apply (liftCode comparison parameter model value) = model.value.apply value :=
  comparison.lift.lift_value _ _ _

/-- Lift the finite input interpretation through the actual family
    returned by hereditary formation. -/
def interpretation : FamilyMap coded.map presented.family.projection parameter where
  value := {
    apply := liftCode comparison parameter model
    natural value sub := by
      apply comparison.lift.ext
      · rw [← presented.family.projection.natural, liftCode_over, liftCode_over]
        rw [parameter.natural, coded.map.natural]
      · rw [← comparison.map.value.natural, liftCode_projects, liftCode_projects]
        exact model.value.natural value sub
  }
  over := liftCode_over comparison parameter model

theorem interpretation_projects :
    (interpretation comparison parameter model).thenFamily comparison.map = model :=
  FamilyMap.equal_of_value_eq (fun value => liftCode_projects comparison parameter model value)

variable {other : Small localContext} (next : Comparison other original change)

theorem interpretation_convert :
    (interpretation comparison parameter model).thenFamily (convert comparison next).forward =
      interpretation next parameter model := by
  apply FamilyMap.equal_of_value_eq
  intro d value
  apply (convert_eq_iff comparison next _ _).mpr
  exact ⟨(liftCode_over comparison parameter model value).trans
    (liftCode_over next parameter model value).symm,
    (liftCode_projects comparison parameter model value).trans (liftCode_projects next parameter model value).symm⟩

variable {raw : RawBox source target d} (checked : RawBox.Checked coded raw)

/-- Perform the actual composition in a rebuilt family and identify its
    projected value in the original family. -/
theorem output_projects :
    comparison.map.value.apply (CheckedKanJudgement.output (interpretation comparison parameter model) checked).val =
      (CheckedKanJudgement.output model checked).val := by
  let localModel := interpretation comparison parameter model
  refine (comparison.preserves (localModel.mapBox checked.box) checked.allowed).trans ?_
  apply original.kan.compose_equal _ checked.allowed checked.allowed
  exact (FamilyMap.mapBox_then localModel comparison.map checked.box).trans
    (congrArg (fun originalModel => originalModel.mapBox checked.box)
      (interpretation_projects comparison parameter model))

theorem output_convert :
    (convert comparison next).forward.value.apply
      (CheckedKanJudgement.output (interpretation comparison parameter model) checked).val =
      (CheckedKanJudgement.output (interpretation next parameter model) checked).val := by
  let localModel := interpretation comparison parameter model
  let iso := convert comparison next
  refine (iso.forward_preserves (localModel.mapBox checked.box) checked.allowed).trans ?_
  apply other.kan.compose_equal _ checked.allowed checked.allowed
  exact (FamilyMap.mapBox_then localModel iso.forward checked.box).trans
    (congrArg (fun localInterpretation => localInterpretation.mapBox checked.box)
      (interpretation_convert comparison parameter model next))

/-- The executable finite cover comparison remains exact after the
    conversion between two actual rebuilt types. -/
theorem compare_convertedBox_iff {otherRaw : RawBox source target d}
    (otherChecked : RawBox.Checked coded otherRaw)
    (reflectParameter : ∀ {size} {x y : target.family.At size},
      parameter.apply x = parameter.apply y → x = y)
    (reflectValue : ∀ {size} {x y : source.family.At size},
      model.value.apply x = model.value.apply y → x = y) :
    CheckedBoxComparison.compare raw otherRaw = true ↔
      (convert comparison next).forward.mapBox ((interpretation comparison parameter model).mapBox checked.box) =
        (interpretation next parameter model).mapBox otherChecked.box := by
  let lhs := interpretation comparison parameter model
  let rhs := interpretation next parameter model
  let iso := convert comparison next
  have sameBox : iso.forward.mapBox (lhs.mapBox checked.box) = rhs.mapBox checked.box :=
    (FamilyMap.mapBox_then lhs iso.forward checked.box).trans
      (congrArg (fun interp => interp.mapBox checked.box) (interpretation_convert comparison parameter model next))
  rw [sameBox]
  exact CheckedBoxComparison.compare_iff_interpretedBox checked otherChecked rhs reflectParameter
    (fun same => reflectValue ((liftCode_projects next parameter model _).symm.trans
      ((congrArg next.map.value.apply same).trans (liftCode_projects next parameter model _))))

/-- Compute an upper member and convert its actual presentation,
    even if the two accepted derivations use different written covers. -/
theorem output_convert_compare {otherRaw : RawBox source target d}
    (otherChecked : RawBox.Checked coded otherRaw)
    (same : CheckedBoxComparison.compare raw otherRaw = true) :
    (convert comparison next).forward.value.apply
      (CheckedKanJudgement.output (interpretation comparison parameter model) checked).val =
      (CheckedKanJudgement.output (interpretation next parameter model) otherChecked).val :=
  (output_convert comparison parameter model next checked).trans
    (CheckedKanJudgement.output_equal_presentations (interpretation next parameter model) checked otherChecked same)

/-- Add the exact presentation change as a continuation of the left
    graph. The existing formation and operand nodes remain in that graph. -/
def convertCompile (tree : Derivation localContext presented) :
    ReadyCuts.Rooted (JudgementResult
      (CheckedKanJudgement.actualBox (interpretation next parameter model) checked).upper
      (CheckedKanJudgement.output (interpretation next parameter model) checked).val) :=
  (CheckedKanJudgement.compile (interpretation comparison parameter model) checked tree).map fun result =>
    cast (congrArg
      (fun member => JudgementResult
        (CheckedKanJudgement.actualBox (interpretation next parameter model) checked).upper member)
      (output_convert comparison parameter model next checked))
      (translateResult (convert comparison next) result)

/-- The replayed conversion returns exactly the judgement obtained by
    independently building and composing in the right presentation. -/
theorem convertCompile_canonical (tree : Derivation localContext presented)
    (direct : Derivation localContext other) :
    (convertCompile comparison parameter model next checked tree).canonical =
      (CheckedKanJudgement.compile (interpretation next parameter model) checked direct).canonical :=
  uniqueResult _ _

theorem convertCompile_terminal (tree : Derivation localContext presented)
    (direct : Derivation localContext other)
    {state : ReadyCuts.State (convertCompile comparison parameter model next checked tree).program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial
      (convertCompile comparison parameter model next checked tree).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let job := convertCompile comparison parameter model next checked tree
    (state.values job.root).map (cast job.resultType) =
      some (CheckedKanJudgement.compile (interpretation next parameter model) checked direct).canonical :=
  ((convertCompile comparison parameter model next checked tree).terminal_value reaches terminal).trans
    (congrArg some (convertCompile_canonical comparison parameter model next checked tree direct))

/-- A genuinely rebuilt type supports the same finite checking and
    compiled judgement as a literal pullback. -/
def checkAndRebuild (tree : Derivation old original) (raw : RawBox source target d) :
    Option (CheckedKanJudgement.AcceptedJudgement localContext (tree.rebuild change).value d) :=
  let rebuilt := tree.rebuild change
  CheckedKanJudgement.checkAndCompile (interpretation rebuilt.comparison parameter model) raw rebuilt.tree

theorem checkAndRebuild_accepted (tree : Derivation old original) (raw : RawBox source target d) :
    (checkAndRebuild parameter model tree raw).isSome = true ↔ RawBox.Valid coded raw :=
  CheckedKanJudgement.checkAndCompile_accepted _ _ _

end Interpreted

namespace Example

open AnnotatedJudgementCheck (natLanguage natOver terminalLanguage)
open PresheafNat (discreteMotive fibrantNat naturals terminal)

private abbrev domain : Small naturals := fibrantNat.reindex PresheafNat.projection

private def fibreIndex : Map domain.family.total naturals :=
  ⟨fun value => (show Nat from value.1) + (show Nat from value.2), fun _ _ => rfl⟩

private abbrev codomain : Small domain.family.total :=
  (discreteMotive (fun k => Fin (k + 1))).reindex fibreIndex

private abbrev family : Small naturals := domain.sigma codomain

private def tree : Derivation naturals family :=
  .sigma (.given domain) (.given codomain)

private def sectionAt (k : Nat) : Map terminal naturals :=
  ⟨fun _ => k, fun _ _ => rfl⟩

private def ambientModel (k : Nat) :
    FamilyMap natOver.map family.family.projection ((Map.identityMap terminal).thenMap (sectionAt k)) where
  value := ⟨fun value => ⟨k, ⟨value.2, ⟨k + (show Nat from value.2), Nat.lt_succ_self _⟩⟩⟩, fun _ _ => rfl⟩
  over _ := rfl

private def raw : RawBox natLanguage terminalLanguage 1 :=
  ⟨(), .numeral 3, [⟨.top, .next (.numeral 2)⟩]⟩

private def checked : RawBox.Checked natOver raw := raw.certify natOver rfl

private abbrev rebuilt (k : Nat) := tree.rebuild (sectionAt k)

private theorem ambientOutput (k : Nat) :
    (CheckedKanJudgement.output (ambientModel k) checked).val =
      (ambientModel k).value.apply (natLanguage.denote (.numeral 3)) := by
  have exactRow := CheckedKanJudgement.output_onRow (ambientModel k) checked
    ⟨.top, .next (.numeral 2)⟩ (List.mem_singleton_self _) (CubeSub.identity : CubeSub 1 1) rfl
  rw [cube_lift_identity] at exactRow
  rw [family.family.total.identity, family.family.total.identity, (ambientModel k).value.natural] at exactRow
  exact exactRow

#guard (checkAndRebuild (Map.identityMap terminal) (ambientModel 0) tree raw).isSome
#guard (checkAndRebuild (Map.identityMap terminal) (ambientModel 2) tree raw).isSome

theorem projectedFibre (k : Nat) :
    HEq ((rebuilt k).comparison.map.value.apply
      (CheckedKanJudgement.output
        (interpretation (rebuilt k).comparison (Map.identityMap terminal) (ambientModel k)) checked).val).2.2
      (⟨k + 3, Nat.lt_succ_self _⟩ : Fin (k + 3 + 1)) := by
  rw [output_projects, ambientOutput]
  rfl

theorem fourElementFibre :
    HEq ((rebuilt 0).comparison.map.value.apply
      (CheckedKanJudgement.output
        (interpretation (rebuilt 0).comparison (Map.identityMap terminal) (ambientModel 0)) checked).val).2.2
      (⟨3, by decide⟩ : Fin 4) :=
  projectedFibre 0

theorem sixElementFibre :
    HEq ((rebuilt 2).comparison.map.value.apply
      (CheckedKanJudgement.output
        (interpretation (rebuilt 2).comparison (Map.identityMap terminal) (ambientModel 2)) checked).val).2.2
      (⟨5, by decide⟩ : Fin 6) :=
  projectedFibre 2

private abbrev directComparison (k : Nat) := Comparison.canonical family (sectionAt k)

private def conversionGraph (k : Nat) :=
  convertCompile (rebuilt k).comparison (Map.identityMap terminal) (ambientModel k)
    (directComparison k) checked (rebuilt k).tree

/-- When the selected external parameter is two, every terminal run of
    the graph with a scheduled presentation change gives label five in
    the actual six-element dependent fibre after projection. -/
theorem terminalConvertedFibre {state : ReadyCuts.State (conversionGraph 2).program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial (conversionGraph 2).program) state)
    (ended : ReadyCuts.Terminal state) :
    let job := conversionGraph 2
    ∃ selected, (state.values job.root).map (cast job.resultType) = some selected ∧
      HEq (((directComparison 2).map.value.apply (actualMember selected)).2.2) (⟨5, by decide⟩ : Fin 6) := by
  let direct : Derivation terminal (family.reindex (sectionAt 2)) := .pull tree (sectionAt 2)
  have selected := convertCompile_terminal (rebuilt 2).comparison (Map.identityMap terminal) (ambientModel 2)
    (directComparison 2) checked (rebuilt 2).tree direct reaches ended
  refine ⟨_, selected, ?_⟩
  rw [actualMember_exact, output_projects, ambientOutput]
  rfl

private def redundant : RawBox natLanguage terminalLanguage 1 :=
  ⟨(), .numeral 3, [⟨.literal 0 false, .numeral 3⟩, ⟨.top, .numeral 3⟩]⟩

private def redundantChecked : RawBox.Checked natOver redundant := redundant.certify natOver rfl

#guard CheckedBoxComparison.compare raw redundant

theorem alternateCover :
    (convert (rebuilt 2).comparison (directComparison 2)).forward.value.apply
      (CheckedKanJudgement.output
        (interpretation (rebuilt 2).comparison (Map.identityMap terminal) (ambientModel 2)) checked).val =
      (CheckedKanJudgement.output
        (interpretation (directComparison 2) (Map.identityMap terminal) (ambientModel 2)) redundantChecked).val :=
  output_convert_compare (rebuilt 2).comparison (Map.identityMap terminal) (ambientModel 2)
    (directComparison 2) checked redundantChecked rfl

end Example

end NatCubical.Glue.Sections.RebuiltKanJudgement
