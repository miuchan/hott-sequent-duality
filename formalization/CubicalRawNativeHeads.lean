import CubicalNativeCutJudgements

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open MixedSubstitution (Code)
open BoundSides (Dimension)

/-- A checked native proof of the same observed ordinary elaboration,
indexed by the actual type and section selected by that elaboration. -/
structure NativeReading {context : Presheaf.{0}} {scope : Telescope context count} (typed : Typed scope) where
  proof : NativeJudgement true scope typed.checked.member
  formation : proof.formation = typed.checked.derivation.formation

namespace NativeReading

variable {context : Presheaf.{0}} {scope : Telescope context count}

theorem coerce {registry : Conversions} {input : Typed scope} {type : Small context}
    {form : Derivation context type} {output : TypedAt scope type}
    (prior : NativeReading input) (choice : input.coerceTo registry form = some output) :
    ∃ next : NativeReading (⟨type, output⟩ : Typed scope), next.proof.tree = prior.proof.tree := by
  obtain ⟨iso, _, rfl⟩ := (input.coerceTo_exact registry form output).mp choice
  exact ⟨⟨.convert form iso prior.proof, rfl⟩, rfl⟩

private theorem same_section {type : Small context} {left right : Section type}
    (same : left.member = right.member) : left = right := by
  cases left
  cases right
  cases same
  rfl

/-- Exposing an elimination head under a formation pull preserves the
whole operand derivation. The exact rebuilt comparison supplies a
checked conversion from an identity lift of the original proof. -/
def expose {input : Typed scope} (before : NativeReading input) :
    NativeReading (Typed.given (scope := scope)
      (input.checked.derivation.formation.rebuild (Map.identityMap context)).tree
      (input.checked.member.rebuilt input.checked.derivation.formation (Map.identityMap context))) :=
  let change := Map.identityMap context
  let saved := input.checked.derivation.formation
  let head := saved.rebuild change
  let comparison := head.comparison
  let localize := CutFreeJudgement.reverseIso comparison.iso
  let lifted := (NativeJudgement.substitute rfl (Code.factor scope change) before.proof :
    NativeJudgement true scope (input.checked.member.pull change))
  let rebuilt := NativeJudgement.convert head.tree localize lifted
  have sections : CutFreeJudgement.localize comparison input.checked.member =
      input.checked.member.rebuilt saved change :=
    same_section (Section.recover_unique comparison (input.checked.member.along change)
      (CutFreeJudgement.localize comparison input.checked.member)
      (CutFreeJudgement.localize_compares comparison input.checked.member))
  ⟨sections ▸ rebuilt, NativeJudgement.cast_formation rebuilt sections⟩

theorem expose_tree {input : Typed scope} (before : NativeReading input) :
    before.expose.proof.tree = before.proof.tree := by
  simp only [expose]
  erw [NativeJudgement.cast_tree]
  rfl

/-- Preserve the actual operand proof at a visible Path head. -/
private theorem pathAtHead {type : Small context} (form : Derivation context type) (member : Section type)
    (premise : NativeJudgement true scope member) (position : Dimension scope.dimensionCount)
    {output : Typed scope} (read : Typed.readPathHead scope position form member = some output) :
    ∃ result : NativeReading output,
      result.proof.tree = .node .pathApply [premise.tree] := by
  cases form with
  | path ambient line =>
    cases Option.some.inj read
    exact ⟨⟨.pathApply ambient line premise (DependentPaths.scopedPosition scope position), rfl⟩, rfl⟩
  | _ => cases read

theorem pathApply {input output : Typed scope} (before : NativeReading input)
    (position : Dimension scope.dimensionCount) (read : input.pathApply position = some output) :
    ∃ result : NativeReading output, result.proof.tree = .node .pathApply [before.proof.tree] := by
  unfold Typed.pathApply at read
  dsimp only at read
  split at read
  · rename_i direct computed
    exact pathAtHead input.checked.derivation.formation _ before.proof position (computed.trans read)
  · obtain ⟨result, same⟩ := pathAtHead _ _ before.expose.proof position read
    exact ⟨result, same.trans (congrArg (fun p => NativeJudgement.RuleTree.node .pathApply [p]) before.expose_tree)⟩

private theorem glueAtHead {type : Small context} (form : Derivation context type) (member : Section type)
    (premise : NativeJudgement true scope member)
    {output : Typed scope} (read : Typed.readGlueHead scope form member = some output) :
    ∃ result : NativeReading output, result.proof.tree = .node .unglue [premise.tree] := by
  cases form with
  | glue base part extension =>
    cases Option.some.inj read
    exact ⟨⟨.unglue ⟨_, base, part, extension⟩ premise, rfl⟩, rfl⟩
  | _ => cases read

theorem unglue {input output : Typed scope} (before : NativeReading input)
    (read : input.unglueValue = some output) :
    ∃ result : NativeReading output, result.proof.tree = .node .unglue [before.proof.tree] := by
  unfold Typed.unglueValue at read
  dsimp only at read
  split at read
  · rename_i direct computed
    exact glueAtHead input.checked.derivation.formation _ before.proof (computed.trans read)
  · obtain ⟨result, same⟩ := glueAtHead _ _ before.expose.proof read
    exact ⟨result, same.trans (congrArg (fun p => NativeJudgement.RuleTree.node .unglue [p]) before.expose_tree)⟩

end NativeReading

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
