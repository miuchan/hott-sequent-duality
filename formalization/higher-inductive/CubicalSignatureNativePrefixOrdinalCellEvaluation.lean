import CubicalSignatureNativePrefixOrdinalCellAssembly

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower.Directed
open PrincipalMatching (OrdinalShape)

universe u

noncomputable section

variable {A : Context.{u}} {O : OrdinalShape.{u}} {theory : Signature A} {initial : Object A}

section Transport

variable {target : Algebra theory}

private theorem stageMap_ext {stage : Stage theory} {first next : StageMap theory stage target}
    (before : first.before.val = next.before.val) (after : first.after.val = next.after.val) : first = next := by
  cases first
  cases next
  cases Subtype.ext before
  cases Subtype.ext after
  rfl

def retagMap {before after : Stage theory} (same : before = after) (m : StageMap theory before target) :
    StageMap theory after target :=
  same ▸ m

theorem retagMap_back {before after : Stage theory} (same : before = after) (m : StageMap theory before target) :
    retagMap same.symm (retagMap same m) = m := by
  cases same
  rfl

private theorem transport_before {fromOld one two : Stage theory} (same : one = two)
    {first : StageArrow fromOld one} {next : StageArrow fromOld two} (tags : HEq first next)
    (map : StageMap theory one target) :
    first.before.val.thenMap map.before.val = next.before.val.thenMap (retagMap same map).before.val := by
  cases same
  cases tags
  rfl

private theorem transport_after {fromOld one two : Stage theory} (same : one = two)
    {first : StageArrow fromOld one} {next : StageArrow fromOld two} (tags : HEq first next)
    (map : StageMap theory one target) :
    first.after.val.thenMap map.after.val = next.after.val.thenMap (retagMap same map).after.val := by
  cases same
  cases tags
  rfl

private def initialRetag {next : Stage theory} (same : next = first theory initial) : Move initial next.before :=
  (congrArg Stage.before same).symm ▸ Move.id initial

private theorem initial_retag_reads {next : Stage theory} (same : next = first theory initial)
    (map : StageMap theory next target) :
    (initialRetag same).val.thenMap map.before.val = (retagMap same map).before.val := by
  cases same
  rfl

end Transport

variable {seed : O.Index} (least : ∀ a, O.atOrBefore seed a)

include least in
private theorem noEarlier : ¬ Nonempty {a : O.Index // O.before a seed} := by
  rintro ⟨⟨a, below⟩⟩
  rcases least a with same | strict
  · subst a
    exact O.no_self seed below
  · exact O.no_self seed (O.trans strict below)

private abbrev seedEq := first_stage (O := O) (theory := theory) (initial := initial) (noEarlier least)

def seedAt (cut : O.Index) : Move initial (stage (O := O) (theory := theory) (initial := initial) cut).before :=
  (initialRetag (seedEq (theory := theory) (initial := initial) least)).thenDo
    (advance (O := O) (theory := theory) (initial := initial) (least cut)).before

theorem seedAt_natural {a b : O.Index} (step : O.atOrBefore a b) :
    (seedAt (O := O) (theory := theory) (initial := initial) least a).thenDo
      (advance (O := O) (theory := theory) (initial := initial) step).before =
    seedAt (O := O) (theory := theory) (initial := initial) least b :=
  congrArg (fun move : StageArrow (stage (O := O) theory initial seed) (stage (O := O) theory initial b) =>
    (initialRetag (seedEq (theory := theory) (initial := initial) least)).thenDo move.before)
    ((history (O := O) (theory := theory) (initial := initial) seed).advance_comp (least a) step)

private theorem seedAt_first :
    seedAt (O := O) (theory := theory) (initial := initial) least seed =
      initialRetag (seedEq (theory := theory) (initial := initial) least) :=
  congrArg (fun move : StageArrow (stage (O := O) theory initial seed) (stage (O := O) theory initial seed) =>
    (initialRetag (seedEq (theory := theory) (initial := initial) least)).thenDo move.before)
    ((history (O := O) (theory := theory) (initial := initial) seed).advance_id seed)

variable {target : Algebra theory} (incoming : Move initial target.carrier)

abbrev Seeded (cut : O.Index) :=
  {map : StageMap theory (stage (O := O) (theory := theory) (initial := initial) cut) target //
    (seedAt (O := O) (theory := theory) (initial := initial) least cut).val.thenMap map.before.val = incoming.val}

def restrict {a b : O.Index} (step : O.atOrBefore a b) (chosen : Seeded least incoming b) : Seeded least incoming a :=
  ⟨chosen.val.restrict (advance (O := O) (theory := theory) (initial := initial) step),
    (congrArg (fun map => map.val.thenMap chosen.val.before.val)
      (seedAt_natural (theory := theory) (initial := initial) least step)).trans chosen.property⟩

private theorem seed_initial_reads (selected : Seeded least incoming seed) :
    (retagMap (seedEq (theory := theory) (initial := initial) least) selected.val).before.val = incoming.val :=
  (initial_retag_reads (seedEq (theory := theory) (initial := initial) least) selected.val).symm.trans
    ((congrArg (fun map => map.val.thenMap selected.val.before.val) (seedAt_first (theory := theory) (initial := initial) least)).symm.trans
      selected.property)

private theorem first_unique (earlier later : Seeded least incoming seed) : earlier = later := by
  let same := seedEq (theory := theory) (initial := initial) least
  let a := retagMap same earlier.val
  let b := retagMap same later.val
  have before : a.before.val = b.before.val :=
    (seed_initial_reads least incoming earlier).trans (seed_initial_reads least incoming later).symm
  have whole : a = b := stageMap_ext before
    (SignatureNativePrefixCellAttachment.ext (theory.includeGuard initial).val (theory.boundary initial).val
      (a.onSeed.trans (before.trans b.onSeed.symm))
      (a.onOperations.trans ((congrArg (fun map => (target.evaluate map).val) (Subtype.ext before)).trans b.onOperations.symm)))
  apply Subtype.ext
  exact (retagMap_back same earlier.val).symm.trans
    ((congrArg (retagMap same.symm) whole).trans (retagMap_back same later.val))

include least in
private theorem least_strict {cut : O.Index} (available : Nonempty {a : O.Index // O.before a cut}) :
    O.before seed cut := by
  rcases least cut with same | below
  · subst cut
    exact (noEarlier least available).elim
  · exact below

/-- Two target maps with the same seed agree at each constructed cut.
    At a limit this uses the genuine colimit of all prior carriers. -/
theorem seeded_unique (cut : O.Index) : ∀ first next : Seeded least incoming cut, first = next := by
  induction cut using O.wellFounded.induction with
  | h cut priorUnique =>
    intro first next
    by_cases available : Nonempty {a : O.Index // O.before a cut}
    · let pred := strictPredecessors (O := O) (theory := theory) (initial := initial) cut available
      let shape := stage_from_predecessors (O := O) (theory := theory) (initial := initial) cut available
      let a := retagMap shape first.val
      let b := retagMap shape next.val
      have inherited (old : {a : O.Index // O.before a cut}) :
          (pred.includeStage old).after.val.thenMap a.after.val =
            (pred.includeStage old).after.val.thenMap b.after.val := by
        let step : O.atOrBefore old.val cut := .inr old.property
        have compared := congrArg (fun move : Seeded least incoming old.val => move.val.after.val)
          (priorUnique old.val old.property (restrict least incoming step first) (restrict least incoming step next))
        change ((advance (O := O) (theory := theory) (initial := initial) step).after.val.thenMap first.val.after.val) =
          ((advance (O := O) (theory := theory) (initial := initial) step).after.val.thenMap next.val.after.val) at compared
        have tags := advance_from_predecessor (O := O) (theory := theory) (initial := initial) available old
        exact (transport_after shape tags first.val).symm.trans (compared.trans (transport_after shape tags next.val))
      have before : a.before.val = b.before.val := pred.after.chain.ext fun old =>
        (congrArg (pred.after.leg old).val.thenMap a.onSeed).symm.trans
          ((inherited old).trans (congrArg (pred.after.leg old).val.thenMap b.onSeed))
      have whole : a = b := stageMap_ext before
        (pred.attach_ext (a.onSeed.trans (before.trans b.onSeed.symm))
          (a.onOperations.trans ((congrArg (fun map => (target.evaluate map).val) (Subtype.ext before)).trans b.onOperations.symm)))
      apply Subtype.ext
      exact (retagMap_back shape first.val).symm.trans
        ((congrArg (retagMap shape.symm) whole).trans (retagMap_back shape next.val))
    · have same : seed = cut := (least cut).resolve_right (fun witness => available ⟨⟨seed, witness⟩⟩)
      subst cut
      exact first_unique least incoming first next

private def initialMap : Seeded least incoming seed := by
  let same := seedEq (theory := theory) (initial := initial) least
  let next := StageMap.firstMap target incoming
  let mapped := retagMap same.symm next
  refine ⟨mapped, ?_⟩
  exact (congrArg (fun map => map.val.thenMap mapped.before.val) (seedAt_first (theory := theory) (initial := initial) least)).trans
    ((initial_retag_reads same mapped).trans (congrArg (fun result => result.before.val) (retagMap_back same.symm next)))

def atNext (cut : O.Index) (available : Nonempty {a : O.Index // O.before a cut})
    (prior : ∀ a : O.Index, O.before a cut → Seeded least incoming a) : Seeded least incoming cut := by
  let pred := strictPredecessors (O := O) (theory := theory) (initial := initial) cut available
  let cone : pred.TargetCone target := {
    stages a := (prior a.val a.property).val
    compatible {a b} step := by
      have together := congrArg (fun map : Seeded least incoming a.val => map.val.after)
        (seeded_unique least incoming a.val (restrict least incoming step (prior b.val b.property)) (prior a.val a.property))
      change (advance (O := O) (theory := theory) (initial := initial) step).after.thenDo
        (prior b.val b.property).val.after = (prior a.val a.property).val.after at together
      exact (congrArg (fun map => map.after.thenDo (prior b.val b.property).val.after)
        (previous_advance (O := O) (theory := theory) (initial := initial) available step)).trans together }
  let shape := stage_from_predecessors (O := O) (theory := theory) (initial := initial) cut available
  let moved := retagMap shape.symm cone.extend
  let seedLabel := (⟨seed, least_strict least available⟩ : {a // O.before a cut})
  have read := transport_before shape.symm
    (advance_from_predecessor (O := O) (theory := theory) (initial := initial) available seedLabel).symm cone.extend
  refine ⟨moved, ?_⟩
  exact (congrArg (initialRetag (seedEq (theory := theory) (initial := initial) least)).val.thenMap read).symm.trans
    ((congrArg (initialRetag (seedEq (theory := theory) (initial := initial) least)).val.thenMap
      (History.TargetCone.before_reads pred cone seedLabel)).trans
        ((congrArg (fun map => map.val.thenMap (prior seed (least_strict least available)).val.before.val)
          (seedAt_first (theory := theory) (initial := initial) least)).symm.trans
          (prior seed (least_strict least available)).property))

/-- Well-founded recursion gives the actual universal target map at
    every cut. Coherence follows from uniqueness under the seed. -/
def evaluate : ∀ cut, Seeded least incoming cut :=
  O.wellFounded.fix fun cut prior => by
    classical
    exact if available : Nonempty {a : O.Index // O.before a cut} then
      atNext least incoming cut available prior
    else
      have same : seed = cut := (least cut).resolve_right (fun witness => available ⟨⟨seed, witness⟩⟩)
      same ▸ initialMap least incoming

theorem evaluate_commutes {a b : O.Index} (step : O.atOrBefore a b) :
    restrict least incoming step (evaluate least incoming b) = evaluate least incoming a :=
  seeded_unique least incoming a _ _

section Completed

private abbrev rawHistory := history (O := O) theory initial seed

variable (complete : (rawHistory (O := O) (theory := theory) (initial := initial) (seed := seed)).Complete)

/-- The chosen initial carrier enters the completed algebra by
    its actual inclusion into the original ordinal diagram. -/
def unit : Move initial complete.algebra.carrier :=
  (seedAt least seed).thenDo ((rawHistory (O := O) (theory := theory) (initial := initial) (seed := seed)).retained.leg seed)

def targetCone : (rawHistory (O := O) (theory := theory) (initial := initial) (seed := seed)).TargetCone target where
  stages a := (evaluate least incoming a).val
  compatible {a _b} step := congrArg (fun map : Seeded least incoming a => map.val.after)
    (evaluate_commutes least incoming step)

def extend : Move complete.algebra.carrier target.carrier :=
  History.TargetCone.baseMap _ (targetCone least incoming)

theorem extend_seed : (unit least complete).val.thenMap (extend least incoming complete).val = incoming.val :=
  (congrArg (seedAt least seed).val.thenMap (History.TargetCone.before_reads _ (targetCone least incoming) seed)).trans
    (evaluate least incoming seed).property

theorem extend_preserves : Preserves theory complete.algebra target (extend least incoming complete) :=
  History.Complete.target_preserves complete (targetCone least incoming)

variable (candidate : Move complete.algebra.carrier target.carrier)
  (preserved : Preserves theory complete.algebra target candidate)
  (agrees : (unit least complete).val.thenMap candidate.val = incoming.val)

include preserved agrees in
private def candidateStage (a : O.Index) : Seeded least incoming a := by
  let past := rawHistory (O := O) (theory := theory) (initial := initial) (seed := seed)
  let before := (past.retained.leg a).thenDo candidate
  have maps := theory.input.map_comp_val (past.retained.leg a) candidate
  have operation :
      (stage (O := O) theory initial a).operation.val.thenMap ((past.after.leg a).thenDo candidate).val =
        (target.evaluate before).val :=
    (congrArg (fun map => map.thenMap candidate.val) (History.Complete.stage_operation complete a)).symm.trans
      ((congrArg (theory.input.map (past.retained.leg a)).val.thenMap preserved).trans
        (congrArg (fun map => map.thenMap target.operation.val) maps).symm)
  let atA : StageMap theory (stage (O := O) theory initial a) target :=
    ⟨before, (past.after.leg a).thenDo candidate, rfl, operation⟩
  refine ⟨atA, ?_⟩
  have seedEq := congrArg Subtype.val (past.retained.law (least a))
  have thenSeed := congrArg Subtype.val (seedAt_natural (theory := theory) (initial := initial) least (least a))
  exact (congrArg (fun map => (map.thenMap (past.retained.leg a).val).thenMap candidate.val) thenSeed).symm.trans
    ((congrArg (fun map => ((seedAt least seed).val.thenMap map).thenMap candidate.val) seedEq).trans agrees)

include preserved agrees in
/-- Once the actual input and guard comparisons exhaust the final
    carrier, the well-founded construction has the strict free universal
    property over the original seed. -/
theorem extend_unique : candidate = extend least incoming complete := by
  let past := rawHistory (O := O) (theory := theory) (initial := initial) (seed := seed)
  apply Subtype.ext
  apply past.after.chain.ext
  intro a
  have same := seeded_unique least incoming a (candidateStage least incoming complete candidate preserved agrees a)
    (evaluate least incoming a)
  exact (congrArg (fun map : Seeded least incoming a => map.val.after.val) same).trans
    ((History.TargetCone.carrierCone past (targetCone least incoming)).reads a).symm

end Completed
end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal
