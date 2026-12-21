import CubicalSignatureMixedChoiceInitiality
import CubicalSignatureCertifiedRoofEndpointChange
import CubicalSignatureGuardedDerivedInitiality

namespace NatCubical.Glue.Sections.SignatureVaryingMixedModels

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrefixLimits.CoverModels.CertifiedRoofEndpointChange (StrictAdjunction)
open PrefixLimits.CoverModels.GuardedDerivedInitiality (Initial nerveContraction)
open LedgerIteration ScheduledTarget
open DeclarativeRaw.Named (Names)
open SignatureCompleteSignature (TypeHost)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawSignature)
open SignatureMixedParametricInitiality (Frame Seeds freeFull freeSeparated freeMap freeMap_factors freeMap_id freeMap_compose)
open SignatureMixedChoiceInitiality (fields fields_chart parameter parameter_arrow fields_natural)
open SignatureKaposiKovacsLargeGuardedFields (History)
open SignatureMixedDependentChoices (Choices)

universe m u v w

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {original terminal : Stage} (chain : AdaptiveSequential.Chain original terminal)
  {finish : Scope.{u}} (seeds : Seeds original finish)

/-- The native chart can vary between objects. The ordinary seed of each object is the seed
    at its own native chart. -/
structure Model where
  frame : Frame finish
  carrier : Diagram.{m,m,m} J
  rows : terminal.Rows carrier
  full : terminal.Full rows
  separated : RowImage.Separated rows
  unit : RowImage.Strict (seeds.rows frame) (chain.reduct rows)

/-- The ordinary map lies over the actual chart substitution: on seeds it must use precisely
    the seed map that substitution determines. -/
structure Hom (first next : Model chain seeds) where
  chart : Frame.Arrow first.frame next.frame
  rows : RowImage.Strict first.rows next.rows
  over : first.unit.thenMap (chain.restrictStrict rows) = (seeds.map chart).thenMap next.unit

namespace Hom

variable {chain seeds}

theorem ext {first next : Model chain seeds} {one two : Hom chain seeds first next}
    (charts : one.chart = two.chart) (rows : one.rows = two.rows) : one = two := by
  cases one
  cases two
  cases charts
  cases rows
  rfl

def id (model : Model chain seeds) : Hom chain seeds model model where
  chart := Frame.id model.frame
  rows := RowImage.Strict.id model.rows
  over := by
    rw [seeds.identity]
    apply RowImage.Strict.ext (chain.reduct_separated _ model.separated)
    rfl

def thenMap {first middle last : Model chain seeds} (one : Hom chain seeds first middle)
    (two : Hom chain seeds middle last) : Hom chain seeds first last where
  chart := Frame.thenMap one.chart two.chart
  rows := one.rows.thenMap two.rows
  over := by
    rw [seeds.compose]
    apply RowImage.Strict.ext (chain.reduct_separated _ last.separated)
    have atOne := congrArg Sigma.fst one.over
    have atTwo := congrArg Sigma.fst two.over
    change composeMap first.unit.1 (composeMap one.rows.1 two.rows.1) =
      composeMap (composeMap (seeds.map one.chart).1 (seeds.map two.chart).1) last.unit.1
    calc
      _ = composeMap (composeMap first.unit.1 one.rows.1) two.rows.1 := rfl
      _ = composeMap (seeds.map one.chart).1 (composeMap middle.unit.1 two.rows.1) :=
        congrArg (fun map => composeMap map two.rows.1) atOne
      _ = _ := congrArg (composeMap (seeds.map one.chart).1) atTwo

end Hom

def category : SortCategory where
  Obj := Model chain seeds
  Hom := Hom chain seeds
  id := Hom.id
  thenDo := Hom.thenMap
  id_then := by
    intro first next arrow
    exact Hom.ext ((Frame.category finish).id_then arrow.chart) (RowImage.Strict.ext next.separated rfl)
  then_id := by
    intro first next arrow
    exact Hom.ext ((Frame.category finish).then_id arrow.chart) (RowImage.Strict.ext next.separated rfl)
  assoc := by
    intro first middle next last one two three
    exact Hom.ext ((Frame.category finish).assoc one.chart two.chart three.chart) (RowImage.Strict.ext last.separated rfl)

def forget : Functor (category chain seeds) (Frame.category finish) where
  obj model := model.frame
  map arrow := arrow.chart
  map_id _ := rfl
  map_comp _ _ := rfl

def freeAt (frame : Frame finish) : Model chain seeds where
  frame := frame
  carrier := terminal.compiled.Free (chain.seedRows (seeds.rows frame))
  rows := chain.freeStrictRows (seeds.rows frame)
  full := freeFull chain seeds frame
  separated := freeSeparated chain seeds frame
  unit := chain.strictSeed (seeds.rows frame)

def free : Functor (Frame.category finish) (category chain seeds) where
  obj := freeAt chain seeds
  map arrow := ⟨arrow, freeMap chain seeds arrow, freeMap_factors chain seeds arrow⟩
  map_id frame := Hom.ext rfl (freeMap_id chain seeds frame)
  map_comp one two := Hom.ext rfl (freeMap_compose chain seeds one two)

variable {start : Frame finish} (target : Model chain seeds) (chart : Frame.Arrow start target.frame)

private theorem over_exists :
    ∃ rows : RowImage.Strict ((freeAt chain seeds start).rows) target.rows,
      (freeAt chain seeds start).unit.thenMap (chain.restrictStrict rows) = (seeds.map chart).thenMap target.unit ∧
      ∀ other : RowImage.Strict ((freeAt chain seeds start).rows) target.rows,
        (freeAt chain seeds start).unit.thenMap (chain.restrictStrict other) = (seeds.map chart).thenMap target.unit →
          other = rows :=
  chain.free_strict_initial (seeds.rows start) target.rows target.full target.separated ((seeds.map chart).thenMap target.unit)

/-- Extend the actual seed map along one given native chart substitution. -/
def lift : Hom chain seeds (freeAt chain seeds start) target :=
  ⟨chart, Classical.choose (over_exists chain seeds target chart),
    (Classical.choose_spec (over_exists chain seeds target chart)).1⟩

theorem lift_unique (other : Hom chain seeds (freeAt chain seeds start) target) (same : other.chart = chart) :
    other = lift chain seeds target chart := by
  apply Hom.ext same
  exact (Classical.choose_spec (over_exists chain seeds target chart)).2 other.rows (same ▸ other.over)

/-- The free mixed model is left adjoint to forgetting to the actual native parameter frame. Both
    naturality squares compare whole strict maps, so the row witness functions are preserved too. -/
def adjunction : StrictAdjunction (free chain seeds) (forget chain seeds) where
  raise arrow := arrow.chart
  lower arrow := lift chain seeds _ arrow
  lower_raise arrow := (lift_unique chain seeds _ arrow.chart arrow rfl).symm
  raise_lower _ := rfl
  pre first next := (lift_unique chain seeds _ _ (Hom.thenMap ((free chain seeds).map first) (lift chain seeds _ next)) rfl).symm
  post first next := (lift_unique chain seeds _ _ (Hom.thenMap (lift chain seeds _ first) next) rfl).symm

/-- Prescribe the incoming native seed chart, while allowing the target chart itself to vary. -/
structure Under (start : Frame finish) where
  model : Model chain seeds
  incoming : Frame.Arrow start model.frame

namespace Under

variable {chain seeds} {start : Frame finish}

structure Arrow (first next : Under chain seeds start) where
  model : Hom chain seeds first.model next.model
  chart : Frame.thenMap first.incoming model.chart = next.incoming

theorem Arrow.ext {first next : Under chain seeds start} {one two : Arrow first next}
    (same : one.model = two.model) : one = two := by
  cases one
  cases two
  cases same
  rfl

def category (start : Frame finish) : SortCategory where
  Obj := Under chain seeds start
  Hom := Arrow
  id model := ⟨Hom.id model.model, (Frame.category finish).then_id model.incoming⟩
  thenDo {first _ _} one two := ⟨Hom.thenMap one.model two.model,
    ((Frame.category finish).assoc first.incoming one.model.chart two.model.chart).symm.trans
      ((congrArg (fun name => Frame.thenMap name two.model.chart) one.chart).trans two.chart)⟩
  id_then arrow := Arrow.ext ((SignatureVaryingMixedModels.category chain seeds).id_then arrow.model)
  then_id arrow := Arrow.ext ((SignatureVaryingMixedModels.category chain seeds).then_id arrow.model)
  assoc one two three := Arrow.ext ((SignatureVaryingMixedModels.category chain seeds).assoc one.model two.model three.model)

def free (start : Frame finish) : Under chain seeds start := ⟨freeAt chain seeds start, Frame.id start⟩

/-- Over an actual incoming seed chart, the free object is strictly initial in the total mixed
    category under that chart, including all possible target charts and their row models. -/
theorem initial (target : Under chain seeds start) :
    ∃ arrow : Arrow (free start) target, ∀ other : Arrow (free start) target, other = arrow := by
  refine ⟨⟨lift chain seeds target.model target.incoming, (Frame.category finish).id_then target.incoming⟩, ?_⟩
  intro other
  exact Arrow.ext (lift_unique chain seeds target.model target.incoming other.model
    (((Frame.category finish).id_then other.model.chart).symm.trans other.chart))

def initialPoint (start : Frame finish) : Initial (D := category (chain := chain) (seeds := seeds) start) (free start) :=
  ⟨fun target => Classical.choose (initial target),
    fun target => (Classical.choose_spec (initial target))⟩

/-- The strict cocycle nerve in the category under the given native seed chart contracts at
    the graph of the canonical mixed comparison. -/
def cocycleContraction
    (marked : ∀ {A B : Under chain seeds start}, Arrow A B → Prop)
    (markedId : marked ((category (chain := chain) (seeds := seeds) start).id (free start)))
    (target : Under chain seeds start) :=
  nerveContraction (D := category (chain := chain) (seeds := seeds) start) (initialPoint (chain := chain) (seeds := seeds) start)
    (fun arrow => marked arrow) markedId target

end Under

section NativePreservation

variable {native : Host.{u}} {TermSyntax : Type w} {lexical : TypeHost.{u,w} TermSyntax} {translate : RawTerm → TermSyntax}
  {scope : Scope.{u}} {written : RawSignature}
  (history : History.{u,v,m,w} native lexical translate scope original written finish terminal)
  (seeds : Seeds original finish) {first next : Model history.ordinaryChain seeds}
  (arrow : Hom history.ordinaryChain seeds first next)

/-- A map of the varying models preserves the dependent native choices by reindexing along its
    actual chart, including the original guards of separate large fields. -/
theorem preserves_fields :
    (show Choices history (parameter history first.frame) from
      parameter_arrow history arrow.chart ▸ Choices.pull history (fields history next.frame) arrow.chart.map) =
      fields history first.frame :=
  fields_natural history arrow.chart

end NativePreservation

section ActualCompiler

variable {native : Host.{u}} {TermSyntax : Type w} {lexical : TypeHost.{u,w} TermSyntax} {translate : RawTerm → TermSyntax}
  {scope : Scope.{u}} {written : RawSignature}
  (policy : SignatureMixedGuardCompiler.Policy.{u,v,m,w} native lexical translate)
  (accepted : (SignatureMixedGuardCompiler.compile policy written scope original).isSome)

set_option hygiene false in
local notation "Result" => (SignatureMixedGuardCompiler.compile policy written scope original).get accepted
set_option hygiene false in
local notation "Chain" => (Result).history.ordinaryChain

/-- The actual mixed compiler output has the varying-chart strict initial property under each
    chosen native seed chart and compatible ordinary seed diagram. -/
theorem compiled_under_initial (seeds : Seeds original (Result).finish) (start : Frame (Result).finish)
    (target : Under (Chain) seeds start) :
    ∃ comparison : Under.Arrow (Under.free start) target, ∀ other : Under.Arrow (Under.free start) target,
      other = comparison :=
  Under.initial target

end ActualCompiler

end
end NatCubical.Glue.Sections.SignatureVaryingMixedModels
