import CubicalParameterSurfaceReading

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.SurfaceReading

open BoundSides (Dimension)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {scope : Telescope context count}

def pathAtHead (position : WrittenPosition scope) :
    {type : Small context} → Derivation context type → {member : Section type} →
    ParameterDecorated scope member → Option (SurfaceReading scope)
  | _, .path family line, _, term => some (ofDecorated (.pathApply family line term position position.interpret rfl))
  | _, _, _, _ => none

def unglueAtHead : {type : Small context} → Derivation context type → {member : Section type} →
    ParameterDecorated scope member → Option (SurfaceReading scope)
  | _, .glue (input := input) base part extension, _, term =>
    some (ofDecorated (.unglue ⟨input, base, part, extension⟩ term))
  | _, _, _, _ => none

/-- Synthesize Path application from the operand's own checked Path
line and the actual position map, using a visible head if available. -/
def pathApply (operand : SurfaceReading scope) (position : WrittenPosition scope) : Option (SurfaceReading scope) :=
  match pathAtHead position operand.formation operand.term with
  | some result => some result
  | none => pathAtHead position operand.expose.formation operand.expose.term

def pathApplyScoped (operand : SurfaceReading scope) (position : Dimension scope.dimensionCount) :
    Option (SurfaceReading scope) :=
  operand.pathApply (WrittenPosition.ofScoped scope position)

/-- Inspect the operand's formation to select the actual Glue input
and its base; the result retains the unglue rule and its operand. -/
def unglue (operand : SurfaceReading scope) : Option (SurfaceReading scope) :=
  match unglueAtHead operand.formation operand.term with
  | some result => some result
  | none => unglueAtHead operand.expose.formation operand.expose.term

private theorem pathAtHead_operand {type : Small context} (formation : Derivation context type)
    {member : Section type} (term : ParameterDecorated scope member) (position : WrittenPosition scope)
    {result : SurfaceReading scope} (picked : pathAtHead position formation term = some result) :
    ∃ (lineContext : Presheaf.{0}) (family : Small lineContext) (form : Derivation lineContext family)
      (line : PathLine context family.family.projection) (path : Section (line.fibrant family.kan))
      (body : ParameterDecorated scope path),
      ofDecorated body = ofDecorated term ∧
        result = ofDecorated (.pathApply form line body position position.interpret rfl) := by
  cases formation <;> try contradiction
  case path form line =>
    cases Option.some.inj picked
    exact ⟨_, _, form, line, _, term, rfl, rfl⟩

private theorem unglueAtHead_operand {type : Small context} (formation : Derivation context type)
    {member : Section type} (term : ParameterDecorated scope member) {result : SurfaceReading scope}
    (picked : unglueAtHead formation term = some result) :
    ∃ (formed : DependentGlue.Formation context) (value : Section formed.type)
      (body : ParameterDecorated scope value),
      ofDecorated body = ofDecorated term ∧ result = ofDecorated (.unglue formed body) := by
  cases formation <;> try contradiction
  case glue base part extension =>
    cases Option.some.inj picked
    exact ⟨⟨_, base, part, extension⟩, _, term, rfl, rfl⟩

/-- A successful Path application retains its complete operand proof,
with the exposed conversion exactly when the visible head was absent. -/
theorem pathApply_operand {operand result : SurfaceReading scope} (position : WrittenPosition scope)
    (picked : operand.pathApply position = some result) :
    ∃ (lineContext : Presheaf.{0}) (family : Small lineContext) (form : Derivation lineContext family)
      (line : PathLine context family.family.projection) (path : Section (line.fibrant family.kan))
      (body : ParameterDecorated scope path),
      (ofDecorated body = operand ∨ ofDecorated body = operand.expose) ∧
        result = ofDecorated (.pathApply form line body position position.interpret rfl) := by
  unfold pathApply at picked
  split at picked
  · rename_i direct found
    obtain ⟨_, _, form, line, _, body, same, rfl⟩ := pathAtHead_operand _ _ _ found
    exact ⟨_, _, form, line, _, body, .inl same, (Option.some.inj picked).symm⟩
  · obtain ⟨_, _, form, line, _, body, same, rfl⟩ := pathAtHead_operand _ _ _ picked
    exact ⟨_, _, form, line, _, body, .inr same, rfl⟩

/-- Retain the whole operand of an unglue head, including any exposed
conversion selected by the checker. -/
theorem unglue_operand {operand result : SurfaceReading scope} (picked : operand.unglue = some result) :
    ∃ (formed : DependentGlue.Formation context) (value : Section formed.type)
      (body : ParameterDecorated scope value),
      (ofDecorated body = operand ∨ ofDecorated body = operand.expose) ∧
        result = ofDecorated (.unglue formed body) := by
  unfold unglue at picked
  split at picked
  · rename_i direct found
    obtain ⟨formed, _, body, same, rfl⟩ := unglueAtHead_operand _ _ found
    exact ⟨formed, _, body, .inl same, (Option.some.inj picked).symm⟩
  · obtain ⟨formed, _, body, same, rfl⟩ := unglueAtHead_operand _ _ picked
    exact ⟨formed, _, body, .inr same, rfl⟩

theorem pathApply_visible {lineContext : Presheaf.{0}} {family : Small lineContext}
    (form : Derivation lineContext family) (line : PathLine context family.family.projection)
    {path : Section (line.fibrant family.kan)} (operand : ParameterDecorated scope path)
    (visible : operand.read.formation = .path form line) (position : WrittenPosition scope) :
    (ofDecorated operand).pathApply position =
      some (ofDecorated (.pathApply form line operand position position.interpret rfl)) := by
  unfold pathApply
  change (match pathAtHead position operand.read.formation operand with
    | some result => some result
    | none => _) = _
  rw [visible]
  rfl

theorem unglue_visible (formed : DependentGlue.Formation context) {member : Section formed.type}
    (operand : ParameterDecorated scope member) (visible : operand.read.formation = formed.tree) :
    (ofDecorated operand).unglue = some (ofDecorated (.unglue formed operand)) := by
  unfold unglue
  change (match unglueAtHead operand.read.formation operand with
    | some result => some result
    | none => _) = _
  rw [visible]
  cases formed
  rfl

private theorem pathAtHead_observation {type : Small context} (position : WrittenPosition scope)
    (form : Derivation context type) {member : Section type} (term : ParameterDecorated scope member) :
    (pathAtHead position form term).map inferredMember =
      (Typed.readPathAt scope position.interpret form member).map Typed.inferredMember := by
  cases form <;> rfl

private theorem unglueAtHead_observation {type : Small context} (form : Derivation context type)
    {member : Section type} (term : ParameterDecorated scope member) :
    (unglueAtHead form term).map inferredMember = (Typed.readGlueHead scope form member).map Typed.inferredMember := by
  cases form <;> rfl

/-- The exact observation agrees with the prior annotated checker,
including failure, the dependent result fibre, and the chosen rebuilt
formation when the visible head was unavailable. -/
theorem pathApply_recheck (operand : SurfaceReading scope) (position : WrittenPosition scope)
    {prior : Typed scope} (same : operand.inferredMember = prior.inferredMember) :
    (operand.pathApply position).map inferredMember = (prior.pathApplyWritten position).map Typed.inferredMember := by
  have old := congrArg (fun read : InferredMember context => (read.restore scope).pathApplyWritten position) same
  change (operand.inferredMember.restore scope).pathApplyWritten position = prior.pathApplyWritten position at old
  rw [← old]
  unfold pathApply Typed.pathApplyWritten
  dsimp only [InferredMember.restore, inferredMember, Typed.given, Judgement.formation]
  have visible := pathAtHead_observation position operand.formation operand.term
  cases direct : pathAtHead position operand.formation operand.term <;>
    cases observed : Typed.readPathAt scope position.interpret operand.formation operand.member
  · rw [pathAtHead_observation, expose_formation, expose_member]
    rfl
  all_goals
    rw [direct, observed] at visible
    first | exact visible | cases visible

theorem pathApplyScoped_recheck (operand : SurfaceReading scope) (position : Dimension scope.dimensionCount)
    {prior : Typed scope} (same : operand.inferredMember = prior.inferredMember) :
    (operand.pathApplyScoped position).map inferredMember = (prior.pathApply position).map Typed.inferredMember := by
  rw [pathApplyScoped, pathApply_recheck operand _ same, Typed.pathApplyWritten_scoped]

theorem unglue_recheck (operand : SurfaceReading scope) {prior : Typed scope}
    (same : operand.inferredMember = prior.inferredMember) :
    (operand.unglue).map inferredMember = (prior.unglueValue).map Typed.inferredMember := by
  have old := congrArg (fun read : InferredMember context => (read.restore scope).unglueValue) same
  change (operand.inferredMember.restore scope).unglueValue = prior.unglueValue at old
  rw [← old]
  unfold unglue Typed.unglueValue
  dsimp only [InferredMember.restore, inferredMember, Typed.given, Judgement.formation]
  have visible := unglueAtHead_observation operand.formation operand.term
  cases direct : unglueAtHead operand.formation operand.term <;>
    cases observed : Typed.readGlueHead scope operand.formation operand.member
  · rw [unglueAtHead_observation, expose_formation, expose_member]
    rfl
  all_goals
    rw [direct, observed] at visible
    first | exact visible | cases visible

theorem pathApply_none_iff (operand : SurfaceReading scope) (position : WrittenPosition scope)
    {prior : Typed scope} (same : operand.inferredMember = prior.inferredMember) :
    operand.pathApply position = none ↔ prior.pathApplyWritten position = none := by
  rw [← Option.map_eq_none_iff (f := inferredMember), operand.pathApply_recheck position same,
    Option.map_eq_none_iff]

theorem unglue_none_iff (operand : SurfaceReading scope) {prior : Typed scope}
    (same : operand.inferredMember = prior.inferredMember) : operand.unglue = none ↔ prior.unglueValue = none := by
  rw [← Option.map_eq_none_iff (f := inferredMember), operand.unglue_recheck same, Option.map_eq_none_iff]

private theorem pathAtHead_tree {type : Small context} (position : WrittenPosition scope)
    (form : Derivation context type) {member : Section type} (term : ParameterDecorated scope member)
    {found : SurfaceReading scope} (checked : pathAtHead position form term = some found) :
    found.term.ruleTree = .node .pathApply [term.ruleTree] := by
  cases form <;> cases checked
  rfl

private theorem unglueAtHead_tree {type : Small context} (form : Derivation context type)
    {member : Section type} (term : ParameterDecorated scope member) {found : SurfaceReading scope}
    (checked : unglueAtHead form term = some found) : found.term.ruleTree = .node .unglue [term.ruleTree] := by
  cases form <;> cases checked
  rfl

theorem pathApply_tree (operand : SurfaceReading scope) (position : WrittenPosition scope)
    {found : SurfaceReading scope} (checked : operand.pathApply position = some found) :
    found.term.ruleTree = .node .pathApply [operand.term.ruleTree] := by
  unfold pathApply at checked
  split at checked
  · rename_i result seen
    exact pathAtHead_tree position operand.formation operand.term (seen.trans checked)
  · rw [← operand.expose_tree]
    exact pathAtHead_tree position operand.expose.formation operand.expose.term checked

theorem unglue_tree (operand : SurfaceReading scope) {found : SurfaceReading scope}
    (checked : operand.unglue = some found) : found.term.ruleTree = .node .unglue [operand.term.ruleTree] := by
  unfold unglue at checked
  split at checked
  · rename_i result seen
    exact unglueAtHead_tree operand.formation operand.term (seen.trans checked)
  · rw [← operand.expose_tree]
    exact unglueAtHead_tree operand.expose.formation operand.expose.term checked

namespace SignedSurfacePath

open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)

private abbrev openContext := intervalProduct terminal
private abbrev openScope := Telescope.dimension (Telescope.empty terminal)

private def closeBase : Map (intervalProduct openContext) terminal :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private abbrev ambient : DependentPaths.Ambient openContext := fibrantNat.reindex closeBase

private def body : Section ambient :=
  ⟨⟨fun point => ⟨point, (5 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def path : SurfaceReading openScope :=
  ofDecorated (.pathAbstract (.given (.given ambient) body))

private def signed : Dimension openScope.dimensionCount := .literal ⟨0, by decide⟩ false

private def identity : Map openContext openContext := Map.identityMap openContext
private def hidden : SurfaceReading openScope := path.pull openScope identity
private def prior : Typed openScope := .given (.pull path.formation identity) (path.member.pull identity)

/-- A chosen Path whose formation is hidden beneath an actual pull
still synthesizes at the signed name in an open interval scope.
The old checker returns the identical dependent reading. -/
theorem hidden_signed_application :
    hidden.inferredMember = prior.inferredMember ∧
      ∃ (result : SurfaceReading openScope) (oldResult : Typed openScope),
        hidden.pathApplyScoped signed = some result ∧ prior.pathApply signed = some oldResult ∧
        result.inferredMember = oldResult.inferredMember ∧
        result.term.ruleTree = .node .pathApply [.node .path [.node .leaf []]] := by
  have hiddenRead : hidden.inferredMember = prior.inferredMember := path.pull_reading openScope identity
  have observed := hidden.pathApplyScoped_recheck signed hiddenRead
  have oldSucceeds : (prior.pathApply signed).isSome = true := rfl
  obtain ⟨oldResult, oldRead⟩ := Option.isSome_iff_exists.mp oldSucceeds
  have newSucceeds : (hidden.pathApplyScoped signed).isSome = true := by
    simpa only [Option.isSome_map, oldSucceeds] using congrArg Option.isSome observed
  obtain ⟨result, newRead⟩ := Option.isSome_iff_exists.mp newSucceeds
  rw [oldRead, newRead] at observed
  have operandTree : hidden.term.ruleTree = .node .path [.node .leaf []] := by
    change (path.term.pull openScope identity).ruleTree = _
    rw [← ParameterDecorated.read_tree, ParameterDecorated.pull, NativeJudgement.eliminateDecoratedAlong_read,
      NativeJudgement.eliminateAlong_tree]
    rfl
  have selected := hidden.pathApply_tree (WrittenPosition.ofScoped openScope signed) newRead
  exact ⟨hiddenRead, result, oldResult, newRead, oldRead, Option.some.inj observed,
    selected.trans (congrArg (fun tree => NativeJudgement.RuleTree.node .pathApply [tree]) operandTree)⟩

private def opaquePath : SurfaceReading openScope := ofDecorated (.given (.given path.type) path.member)

/-- The formation is essential for head synthesis even when the
underlying small type and section happen to be the same. -/
theorem opaque_path_rejected : opaquePath.pathApplyScoped signed = none := rfl

end SignedSurfacePath

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.SurfaceReading
