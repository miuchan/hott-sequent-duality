import CubicalSignatureNativePrefixOrdinalCellEvaluation

namespace NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower.Directed
open PrincipalMatching (OrdinalShape)

universe u

noncomputable section

variable {A : Context.{u}} {O : OrdinalShape.{u}} {theory : Signature A} {base : Stage theory}
variable {target : Algebra theory}

private theorem map_ext {stage : Stage theory} {first next : StageMap theory stage target}
    (before : first.before.val = next.before.val) (after : first.after.val = next.after.val) : first = next := by
  cases first
  cases next
  cases Subtype.ext before
  cases Subtype.ext after
  rfl

private theorem restrict_comp {X Y Z : Stage theory} (map : StageMap theory Z target)
    (first : StageArrow X Y) (next : StageArrow Y Z) :
    (map.restrict next).restrict first = map.restrict (first.thenDo next) :=
  map_ext rfl rfl

private theorem restrict_retag {X Y Z : Stage theory} (same : Y = Z)
    {first : StageArrow X Y} {next : StageArrow X Z} (tags : HEq first next)
    (map : StageMap theory Y target) :
    (retagMap same map).restrict next = map.restrict first := by
  cases same
  cases tags
  rfl

variable {seed : O.Index} (least : ∀ a, O.atOrBefore seed a)

include least in
private theorem noEarlier : ¬ Nonempty {a : O.Index // O.before a seed} := by
  rintro ⟨⟨a, below⟩⟩
  rcases least a with same | strict
  · subst a
    exact O.no_self seed below
  · exact O.no_self seed (O.trans strict below)

include least in
theorem seed_eq : stage (O := O) theory base seed = base :=
  FromStage.first_stage (O := O) (theory := theory) (base := base) (noEarlier least)

include least in
private theorem least_strict {cut : O.Index} (available : Nonempty {a : O.Index // O.before a cut}) :
    O.before seed cut := by
  rcases least cut with same | below
  · subst cut
    exact (noEarlier least available).elim
  · exact below

variable (anchor : StageMap theory base target)

/-- The restriction at the least cut is the entire supplied stage map,
    including its value on the already interpreted operation. -/
abbrev Anchored (cut : O.Index) :=
  { map : StageMap theory (stage (O := O) theory base cut) target //
    map.restrict (advance (O := O) (theory := theory) (base := base) (least cut)) =
      retagMap (seed_eq (theory := theory) (base := base) least).symm anchor }

def restrict {a b : O.Index} (step : O.atOrBefore a b) (selected : Anchored least anchor b) :
    Anchored least anchor a :=
  ⟨selected.val.restrict (advance (O := O) (theory := theory) (base := base) step),
    (restrict_comp selected.val _ _).trans
      ((congrArg selected.val.restrict
        ((history (O := O) theory base seed).advance_comp (least a) step)).trans selected.property)⟩

include least in
private theorem restrict_at_seed (map : StageMap theory (stage (O := O) theory base seed) target) :
    map.restrict (advance (O := O) (theory := theory) (base := base) (least seed)) = map :=
  (congrArg map.restrict ((history (O := O) theory base seed).advance_id seed)).trans (map_ext rfl rfl)

theorem at_seed (selected : Anchored least anchor seed) :
    selected.val = retagMap (seed_eq (theory := theory) (base := base) least).symm anchor :=
  (restrict_at_seed least selected.val).symm.trans selected.property

private def initial : Anchored least anchor seed :=
  let moved := retagMap (seed_eq (theory := theory) (base := base) least).symm anchor
  ⟨moved, restrict_at_seed least moved⟩

/-- Each cut has at most one target map with the supplied complete map at the
    least cut. At a nonempty cut the predecessor stage maps determine
    the map on the newly attached cell. -/
theorem anchored_unique (cut : O.Index) : ∀ first next : Anchored least anchor cut, first = next := by
  induction cut using O.wellFounded.induction with
  | h cut priorUnique =>
    intro first next
    by_cases available : Nonempty {a : O.Index // O.before a cut}
    · let pred := strictPredecessors (O := O) (theory := theory) (base := base) cut available
      let shape := stage_from_predecessors (O := O) (theory := theory) (base := base) cut available
      let a := retagMap shape first.val
      let b := retagMap shape next.val
      have inherited (old : {a : O.Index // O.before a cut}) :
          (pred.includeStage old).after.val.thenMap a.after.val =
            (pred.includeStage old).after.val.thenMap b.after.val := by
        let step : O.atOrBefore old.val cut := .inr old.property
        have compared := congrArg Subtype.val
          (priorUnique old.val old.property (restrict least anchor step first) (restrict least anchor step next))
        have tags := advance_from_predecessor (O := O) (theory := theory) (base := base) available old
        exact congrArg (fun map => map.after.val)
          ((restrict_retag shape tags first.val).trans (compared.trans (restrict_retag shape tags next.val).symm))
      have before : a.before.val = b.before.val := pred.after.chain.ext fun old =>
        (congrArg (pred.after.leg old).val.thenMap a.onSeed).symm.trans
          ((inherited old).trans (congrArg (pred.after.leg old).val.thenMap b.onSeed))
      have whole : a = b := map_ext before
        (pred.attach_ext (a.onSeed.trans (before.trans b.onSeed.symm))
          (a.onOperations.trans ((congrArg (fun map => (target.evaluate map).val) (Subtype.ext before)).trans
            b.onOperations.symm)))
      apply Subtype.ext
      exact (retagMap_back shape first.val).symm.trans
        ((congrArg (retagMap shape.symm) whole).trans (retagMap_back shape next.val))
    · have same : seed = cut := (least cut).resolve_right (fun witness => available ⟨⟨seed, witness⟩⟩)
      subst cut
      exact Subtype.ext ((at_seed least anchor first).trans (at_seed least anchor next).symm)

private def atNext (cut : O.Index) (available : Nonempty {a : O.Index // O.before a cut})
    (prior : ∀ a : O.Index, O.before a cut → Anchored least anchor a) : Anchored least anchor cut := by
  let pred := strictPredecessors (O := O) (theory := theory) (base := base) cut available
  let cone : pred.TargetCone target := {
    stages a := (prior a.val a.property).val
    compatible {a b} step := by
      have together := congrArg (fun map : Anchored least anchor a.val => map.val.after)
        (anchored_unique least anchor a.val
          (restrict least anchor step (prior b.val b.property)) (prior a.val a.property))
      change (advance (O := O) (theory := theory) (base := base) step).after.thenDo
        (prior b.val b.property).val.after = (prior a.val a.property).val.after at together
      exact (congrArg (fun map => map.after.thenDo (prior b.val b.property).val.after)
        (previous_advance (O := O) (theory := theory) (base := base) available step)).trans together }
  let shape := stage_from_predecessors (O := O) (theory := theory) (base := base) cut available
  let old := (⟨seed, least_strict least available⟩ : {a // O.before a cut})
  have read : cone.extend.restrict (pred.includeStage old) = (prior old.val old.property).val :=
    map_ext (History.TargetCone.before_reads pred cone old)
      (congrArg Subtype.val (History.TargetCone.extend_restrict pred cone old))
  refine ⟨retagMap shape.symm cone.extend, ?_⟩
  have tags := advance_from_predecessor (O := O) (theory := theory) (base := base) available old
  exact (restrict_retag shape.symm tags.symm cone.extend).trans
    (read.trans (at_seed least anchor (prior old.val old.property)))

/-- Construct the extension at every ordinal cut by well-founded
    recursion, from the chosen map on the actual initial stage. -/
def evaluate : ∀ cut, Anchored least anchor cut :=
  O.wellFounded.fix fun cut prior => by
    classical
    exact if available : Nonempty {a : O.Index // O.before a cut} then
      atNext least anchor cut available prior
    else
      have same : seed = cut := (least cut).resolve_right (fun witness => available ⟨⟨seed, witness⟩⟩)
      same ▸ initial least anchor

theorem evaluate_seed :
    (evaluate least anchor seed).val = retagMap (seed_eq (theory := theory) (base := base) least).symm anchor :=
  at_seed least anchor (evaluate least anchor seed)

theorem evaluate_commutes {a b : O.Index} (step : O.atOrBefore a b) :
    restrict least anchor step (evaluate least anchor b) = evaluate least anchor a :=
  anchored_unique least anchor a _ _

theorem evaluate_unique (cut : O.Index) (candidate : Anchored least anchor cut) :
    candidate = evaluate least anchor cut :=
  anchored_unique least anchor cut _ _

def targetCone : (history (O := O) theory base seed).TargetCone target where
  stages a := (evaluate least anchor a).val
  compatible {a _b} step := congrArg (fun map : Anchored least anchor a => map.val.after)
    (evaluate_commutes least anchor step)

end
end NatCubical.Glue.Sections.SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative
