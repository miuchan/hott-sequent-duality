import CubicalSignatureMixedGuardCompiler

namespace NatCubical.Glue.Sections.SignatureMixedParametricInitiality

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration ScheduledTarget
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature RawTerm)
open SignatureKaposiKovacsLargeGuardedFields (Graph choose)
open SignatureMixedHistoryGuards (LargeSite)
open SignatureCompleteSignature (TypeHost)

universe u v m w

noncomputable section

/-- A parameter object for a mixed history is an actual substitution into its checked final
    native context. An arrow compares substitutions without discarding the large fields. -/
structure Frame (finish : Scope.{u}) where
  scope : Scope.{u}
  chart : Map scope.total finish.total

namespace Frame

variable {finish : Scope.{u}}

structure Arrow (before after : Frame finish) where
  map : Map before.scope.total after.scope.total
  same : map.thenMap after.chart = before.chart

def id (frame : Frame finish) : Arrow frame frame :=
  ⟨Map.identityMap _, Map.equal_of_apply_eq fun _ => rfl⟩

def thenMap {first middle last : Frame finish} (one : Arrow first middle) (two : Arrow middle last) : Arrow first last :=
  ⟨one.map.thenMap two.map, Map.equal_of_apply_eq fun point =>
    (congrArg (fun name => name.apply (one.map.apply point)) two.same).trans
      (congrArg (fun name => name.apply point) one.same)⟩

theorem Arrow.ext {first last : Frame finish} {one two : Arrow first last} (same : one.map = two.map) : one = two := by
  cases one
  cases two
  cases same
  rfl

def category (finish : Scope.{u}) : SortCategory where
  Obj := Frame finish
  Hom := Arrow
  id := id
  thenDo := thenMap
  id_then _ := Arrow.ext (Map.equal_of_apply_eq fun _ => rfl)
  then_id _ := Arrow.ext (Map.equal_of_apply_eq fun _ => rfl)
  assoc _ _ _ := Arrow.ext (Map.equal_of_apply_eq fun _ => rfl)

variable (site : LargeSite.{u,v} native finish)

/-- The large guard at this field is checked on the literal chart of the frame. -/
theorem admits (frame : Frame finish) :
    let localMap := frame.chart.thenMap site.suffix
    let graph := (Graph.generic site.accepted.formed).pull localMap
    (choose graph (fun index => ((site.policy site.accepted.formed site.accepted.native).2 index).pull localMap)).isSome ∧
      graph.lift = localMap :=
  site.replay frame.chart

theorem arrow_preserves {before after : Frame finish} (arrow : Arrow before after) :
    arrow.map.thenMap (after.chart.thenMap site.suffix) = before.chart.thenMap site.suffix :=
  Map.equal_of_apply_eq fun point =>
    congrArg site.suffix.apply (congrArg (fun name => name.apply point) arrow.same)

end Frame

section RowFamilies

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {original terminal : Stage} (chain : AdaptiveSequential.Chain original terminal)
  {X Y Z : Diagram.{m,m,m} J}

private theorem restrict_identity (rows : terminal.Rows X) (separated : RowImage.Separated rows) :
    chain.restrictStrict (RowImage.Strict.id rows) = RowImage.Strict.id (chain.reduct rows) :=
  RowImage.Strict.ext (chain.reduct_separated rows separated) rfl

variable {finish : Scope.{u}}

/-- At each admitted native substitution, the ordinary seed can be a different row model. -/
structure Seeds (original : Stage) (finish : Scope.{u}) where
  carrier : Frame finish → Diagram.{m,m,m} J
  rows : ∀ frame, original.Rows (carrier frame)
  map : ∀ {before after}, Frame.Arrow before after → RowImage.Strict (rows before) (rows after)
  identity : ∀ frame, map (Frame.id frame) = RowImage.Strict.id (rows frame)
  compose : ∀ {first middle last} (one : Frame.Arrow first middle) (two : Frame.Arrow middle last),
    map (Frame.thenMap one two) = (map one).thenMap (map two)

variable (seed : Seeds original finish)

set_option hygiene false in
local notation "Free" frame:arg => chain.freeStrictRows (seed.rows frame)
set_option hygiene false in
local notation "Unit" frame:arg => chain.strictSeed (seed.rows frame)

theorem freeFull (frame : Frame finish) : terminal.Full (Free frame) :=
  terminal.compiled.free_is_source_model (chain.seedRows (seed.rows frame))

theorem freeSeparated (frame : Frame finish) : RowImage.Separated (Free frame) :=
  terminal.compiled.free_separated (chain.seedRows (seed.rows frame))

variable {before after : Frame finish} (arrow : Frame.Arrow before after)

def freeMap : RowImage.Strict (Free before) (Free after) :=
  Classical.choose (chain.free_strict_initial (seed.rows before) (Free after)
    (freeFull chain seed after) (freeSeparated chain seed after) ((seed.map arrow).thenMap (Unit after)))

theorem freeMap_factors :
    (Unit before).thenMap (chain.restrictStrict (freeMap chain seed arrow)) = (seed.map arrow).thenMap (Unit after) :=
  (Classical.choose_spec (chain.free_strict_initial (seed.rows before) (Free after)
    (freeFull chain seed after) (freeSeparated chain seed after) ((seed.map arrow).thenMap (Unit after)))).1

theorem freeMap_unique (other : RowImage.Strict (Free before) (Free after))
    (factors : (Unit before).thenMap (chain.restrictStrict other) = (seed.map arrow).thenMap (Unit after)) :
    other = freeMap chain seed arrow :=
  (Classical.choose_spec (chain.free_strict_initial (seed.rows before) (Free after)
    (freeFull chain seed after) (freeSeparated chain seed after) ((seed.map arrow).thenMap (Unit after)))).2 other factors

theorem freeMap_id (frame : Frame finish) :
    freeMap chain seed (Frame.id frame) = RowImage.Strict.id (Free frame) := by
  symm
  apply freeMap_unique
  rw [restrict_identity chain _ (freeSeparated chain seed frame), seed.identity]
  apply RowImage.Strict.ext (chain.reduct_separated (Free frame) (freeSeparated chain seed frame))
  rfl

theorem freeMap_compose {first middle last : Frame finish} (one : Frame.Arrow first middle) (two : Frame.Arrow middle last) :
    freeMap chain seed (Frame.thenMap one two) = (freeMap chain seed one).thenMap (freeMap chain seed two) := by
  symm
  apply freeMap_unique
  apply RowImage.Strict.ext (chain.reduct_separated (Free last) (freeSeparated chain seed last))
  have firstAt := congrArg Sigma.fst (freeMap_factors chain seed one)
  have secondAt := congrArg Sigma.fst (freeMap_factors chain seed two)
  change composeMap (Unit first).1 (composeMap (freeMap chain seed one).1 (freeMap chain seed two).1) =
    composeMap (seed.map (Frame.thenMap one two)).1 (Unit last).1
  change composeMap (Unit first).1 (freeMap chain seed one).1 = composeMap (seed.map one).1 (Unit middle).1 at firstAt
  change composeMap (Unit middle).1 (freeMap chain seed two).1 = composeMap (seed.map two).1 (Unit last).1 at secondAt
  rw [seed.compose]
  calc
    _ = composeMap (composeMap (Unit first).1 (freeMap chain seed one).1) (freeMap chain seed two).1 := rfl
    _ = composeMap (seed.map one).1 (composeMap (Unit middle).1 (freeMap chain seed two).1) :=
      congrArg (fun map => composeMap map (freeMap chain seed two).1) firstAt
    _ = _ := congrArg (composeMap (seed.map one).1) secondAt

/-- A comparison target varies with the actual native parameters. Its transport must preserve the
    seed squares, so a target at the next frame cannot be chosen independently of that comparison. -/
structure Targets where
  carrier : Frame finish → Diagram.{m,m,m} J
  rows : ∀ frame, terminal.Rows (carrier frame)
  full : ∀ frame, terminal.Full (rows frame)
  separated : ∀ frame, RowImage.Separated (rows frame)
  unit : ∀ frame, RowImage.Strict (seed.rows frame) (chain.reduct (rows frame))
  map : ∀ {before after}, Frame.Arrow before after → RowImage.Strict (rows before) (rows after)
  seed_square : ∀ {before after} (arrow : Frame.Arrow before after),
    (unit before).thenMap (chain.restrictStrict (map arrow)) = (seed.map arrow).thenMap (unit after)
  identity : ∀ frame, map (Frame.id frame) = RowImage.Strict.id (rows frame)
  compose : ∀ {first middle last} (one : Frame.Arrow first middle) (two : Frame.Arrow middle last),
    map (Frame.thenMap one two) = (map one).thenMap (map two)

def freeTargets : Targets chain seed where
  carrier := fun frame => terminal.compiled.Free (chain.seedRows (seed.rows frame))
  rows := fun frame => Free frame
  full := freeFull chain seed
  separated := freeSeparated chain seed
  unit := fun frame => Unit frame
  map := fun arrow => freeMap chain seed arrow
  seed_square := fun arrow => freeMap_factors chain seed arrow
  identity := freeMap_id chain seed
  compose := fun first next => freeMap_compose chain seed first next

variable (target : Targets chain seed)

def compare (frame : Frame finish) : RowImage.Strict (Free frame) (target.rows frame) :=
  Classical.choose (chain.free_strict_initial (seed.rows frame) (target.rows frame)
    (target.full frame) (target.separated frame) (target.unit frame))

theorem compare_factors (frame : Frame finish) :
    (Unit frame).thenMap (chain.restrictStrict (compare chain seed target frame)) = target.unit frame :=
  (Classical.choose_spec (chain.free_strict_initial (seed.rows frame) (target.rows frame)
    (target.full frame) (target.separated frame) (target.unit frame))).1

theorem compare_unique (frame : Frame finish) (other : RowImage.Strict (Free frame) (target.rows frame))
    (factors : (Unit frame).thenMap (chain.restrictStrict other) = target.unit frame) :
    other = compare chain seed target frame :=
  (Classical.choose_spec (chain.free_strict_initial (seed.rows frame) (target.rows frame)
    (target.full frame) (target.separated frame) (target.unit frame))).2 other factors

/-- Uniqueness over the original seeds forces naturality over every compatible native parameter
    change. The proof compares the actual strict maps, including their functions on rows. -/
theorem comparison_natural {before after : Frame finish} (arrow : Frame.Arrow before after) :
    (freeMap chain seed arrow).thenMap (compare chain seed target after) =
      (compare chain seed target before).thenMap (target.map arrow) := by
  let extend := chain.free_strict_initial (seed.rows before) (target.rows after) (target.full after)
    (target.separated after) ((seed.map arrow).thenMap (target.unit after))
  obtain ⟨_, _, unique⟩ := extend
  have onFree := congrArg Sigma.fst (freeMap_factors chain seed arrow)
  have onAfter := congrArg Sigma.fst (compare_factors chain seed target after)
  have onBefore := congrArg Sigma.fst (compare_factors chain seed target before)
  have onTarget := congrArg Sigma.fst (target.seed_square arrow)
  have viaFree : (Unit before).thenMap (chain.restrictStrict
        ((freeMap chain seed arrow).thenMap (compare chain seed target after))) =
      (seed.map arrow).thenMap (target.unit after) := by
    apply RowImage.Strict.ext (chain.reduct_separated _ (target.separated after))
    change composeMap (Unit before).1 (composeMap (freeMap chain seed arrow).1 (compare chain seed target after).1) = _
    calc
      _ = composeMap (composeMap (Unit before).1 (freeMap chain seed arrow).1) (compare chain seed target after).1 := rfl
      _ = composeMap (seed.map arrow).1 (composeMap (Unit after).1 (compare chain seed target after).1) :=
        congrArg (fun map => composeMap map (compare chain seed target after).1) onFree
      _ = _ := congrArg (composeMap (seed.map arrow).1) onAfter
  have viaTarget : (Unit before).thenMap (chain.restrictStrict
        ((compare chain seed target before).thenMap (target.map arrow))) =
      (seed.map arrow).thenMap (target.unit after) := by
    apply RowImage.Strict.ext (chain.reduct_separated _ (target.separated after))
    change composeMap (Unit before).1 (composeMap (compare chain seed target before).1 (target.map arrow).1) = _
    calc
      _ = composeMap (composeMap (Unit before).1 (compare chain seed target before).1) (target.map arrow).1 := rfl
      _ = composeMap (target.unit before).1 (target.map arrow).1 :=
        congrArg (fun map => composeMap map (target.map arrow).1) onBefore
      _ = _ := onTarget
  exact (unique _ viaFree).trans (unique _ viaTarget).symm

structure Morphism (first next : Targets chain seed) where
  map : ∀ frame, RowImage.Strict (first.rows frame) (next.rows frame)
  over : ∀ frame, (first.unit frame).thenMap (chain.restrictStrict (map frame)) = next.unit frame
  natural : ∀ {before after} (arrow : Frame.Arrow before after),
    (first.map arrow).thenMap (map after) = (map before).thenMap (next.map arrow)

namespace Morphism

theorem ext {first next : Targets chain seed} {a b : Morphism chain seed first next}
    (maps : ∀ frame, a.map frame = b.map frame) : a = b := by
  cases a
  cases b
  have same := funext maps
  cases same
  rfl

def identity (model : Targets chain seed) : Morphism chain seed model model where
  map frame := RowImage.Strict.id (model.rows frame)
  over frame := by
    rw [restrict_identity chain _ (model.separated frame)]
    apply RowImage.Strict.ext (chain.reduct_separated _ (model.separated frame))
    rfl
  natural arrow := RowImage.Strict.ext (model.separated _) rfl

def thenMap {first middle last : Targets chain seed} (one : Morphism chain seed first middle)
    (two : Morphism chain seed middle last) : Morphism chain seed first last where
  map frame := (one.map frame).thenMap (two.map frame)
  over frame := by
    apply RowImage.Strict.ext (chain.reduct_separated _ (last.separated frame))
    have oneAt := congrArg Sigma.fst (one.over frame)
    have twoAt := congrArg Sigma.fst (two.over frame)
    change composeMap (first.unit frame).1 (composeMap (one.map frame).1 (two.map frame).1) = _
    calc
      _ = composeMap (composeMap (first.unit frame).1 (one.map frame).1) (two.map frame).1 := rfl
      _ = composeMap (middle.unit frame).1 (two.map frame).1 := congrArg (fun map => composeMap map (two.map frame).1) oneAt
      _ = _ := twoAt
  natural arrow := by
    apply RowImage.Strict.ext (last.separated _)
    have oneAt := congrArg Sigma.fst (one.natural arrow)
    have twoAt := congrArg Sigma.fst (two.natural arrow)
    change composeMap (first.map arrow).1 (composeMap (one.map _).1 (two.map _).1) = _
    calc
      _ = composeMap (composeMap (first.map arrow).1 (one.map _).1) (two.map _).1 := rfl
      _ = composeMap (one.map _).1 (composeMap (middle.map arrow).1 (two.map _).1) :=
        congrArg (fun map => composeMap map (two.map _).1) oneAt
      _ = composeMap (one.map _).1 (composeMap (two.map _).1 (last.map arrow).1) :=
        congrArg (composeMap (one.map _).1) twoAt
      _ = _ := rfl

end Morphism

def category : SortCategory where
  Obj := Targets chain seed
  Hom := Morphism chain seed
  id := Morphism.identity chain seed
  thenDo := Morphism.thenMap chain seed
  id_then := by
    intro first last arrow
    exact Morphism.ext chain seed fun frame => RowImage.Strict.ext (last.separated frame) rfl
  then_id := by
    intro first last arrow
    exact Morphism.ext chain seed fun frame => RowImage.Strict.ext (last.separated frame) rfl
  assoc := by
    intro first middle next last one two three
    exact Morphism.ext chain seed fun frame => RowImage.Strict.ext (last.separated frame) rfl

abbrev Comparison := Morphism chain seed (freeTargets chain seed) target

def naturalComparison : Comparison chain seed target :=
  ⟨compare chain seed target, compare_factors chain seed target, comparison_natural chain seed target⟩

theorem comparison_unique (other : Comparison chain seed target) : other = naturalComparison chain seed target := by
  obtain ⟨map, over, natural⟩ := other
  have agrees : map = compare chain seed target := funext fun frame => compare_unique chain seed target frame (map frame) (over frame)
  cases agrees
  rfl

/-- The free family is strictly initial among the full separated row families over these
    substitutions into the accepted native context. -/
theorem initial : ∃ extension : (category chain seed).Hom (freeTargets chain seed) target,
    ∀ other : (category chain seed).Hom (freeTargets chain seed) target, other = extension :=
  ⟨naturalComparison chain seed target, comparison_unique chain seed target⟩

end RowFamilies

end
end NatCubical.Glue.Sections.SignatureMixedParametricInitiality
