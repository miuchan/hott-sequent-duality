import CubicalMixedGeometryReadback
import CubicalRawNativeHeads
import CubicalRawKanHeadReduction
import CubicalVertexLabelKernel

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open DependentPaths (Interval evaluationSite applyHead)
open BoundSides (Dimension)

namespace Typed

def readPathAt {context : Presheaf.{0}} (scope : Telescope context count) (position : Map context Interval) :
    {type : Small context} → Derivation context type → Section type → Option (Typed scope)
  | _, .path ambient declaration, path =>
    some (.given (.pull ambient (evaluationSite declaration position)) (applyHead declaration path position))
  | _, _, _ => none

theorem readPathAt_scoped {context : Presheaf.{0}} (scope : Telescope context count)
    (position : Dimension scope.dimensionCount) {type : Small context}
    (form : Derivation context type) (member : Section type) :
    readPathAt scope (DependentPaths.scopedPosition scope position) form member =
      readPathHead scope position form member := by
  cases form <;> rfl

/-- Run the existing visible-head and formation-rebuilding policy at a
position given by the actual natural family of dimension codes. -/
def pathApplyWritten {context : Presheaf.{0}} {scope : Telescope context count}
    (path : Typed scope) (position : WrittenPosition scope) : Option (Typed scope) :=
  let form := path.checked.derivation.formation
  match readPathAt scope position.interpret form path.checked.member with
  | some result => some result
  | none =>
    let change := Map.identityMap context
    let rebuilt := form.rebuild change
    readPathAt scope position.interpret rebuilt.tree (path.checked.member.rebuilt form change)

theorem pathApplyWritten_scoped {context : Presheaf.{0}} {scope : Telescope context count}
    (path : Typed scope) (position : Dimension scope.dimensionCount) :
    path.pathApplyWritten (WrittenPosition.ofScoped scope position) = path.pathApply position := by
  unfold pathApplyWritten pathApply
  simp only [WrittenPosition.interpret_scoped, readPathAt_scoped]
  cases readPathHead scope position path.checked.derivation.formation path.checked.member <;> rfl

end Typed

namespace NativeReading

private theorem written_at_head {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} (form : Derivation context type) (member : Section type)
    (premise : NativeJudgement true scope member) (position : Map context Interval)
    {output : Typed scope} (read : Typed.readPathAt scope position form member = some output) :
    ∃ result : NativeReading output,
      result.proof.tree = .node .pathApply [premise.tree] := by
  cases form with
  | path ambient line =>
    cases Option.some.inj read
    exact ⟨⟨.pathApply ambient line premise position, rfl⟩, rfl⟩
  | _ => cases read

theorem pathApplyWritten {context : Presheaf.{0}} {scope : Telescope context count}
    {input output : Typed scope} (before : NativeReading input) (position : WrittenPosition scope)
    (read : input.pathApplyWritten position = some output) :
    ∃ result : NativeReading output, result.proof.tree = .node .pathApply [before.proof.tree] := by
  unfold Typed.pathApplyWritten at read
  dsimp only at read
  split at read
  · rename_i direct computed
    exact written_at_head input.checked.derivation.formation _ before.proof position.interpret (computed.trans read)
  · obtain ⟨result, same⟩ := written_at_head _ _ before.expose.proof position.interpret read
    exact ⟨result, same.trans (congrArg (fun tree => NativeJudgement.RuleTree.node .pathApply [tree]) before.expose_tree)⟩

end NativeReading

namespace Raw

def inferWrittenPath {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (path : Raw scope) (position : WrittenPosition scope) : Option (Typed scope) :=
  (path.infer registry).bind (Typed.pathApplyWritten · position)

theorem inferWrittenPath_exact {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (path : Raw scope) (position : WrittenPosition scope) (output : Typed scope) :
    inferWrittenPath registry path position = some output ↔
      ∃ input, Elaborates registry path input ∧ input.pathApplyWritten position = some output := by
  simp only [inferWrittenPath, Option.bind_eq_some_iff, Raw.infer_iff]

theorem inferWrittenPath_scoped {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (path : Raw scope) (position : Dimension scope.dimensionCount) :
    inferWrittenPath registry path (WrittenPosition.ofScoped scope position) =
      (Raw.pathApply path position).infer registry := by
  rw [Raw.infer_pathApply, inferWrittenPath]
  simp only [Typed.pathApplyWritten_scoped]

end Raw

/-- A written Kan head with chart-coded faces. Its cap and whole
wall operands remain terms of the existing annotated raw grammar. -/
structure CodedComposition {context : Presheaf.{0}} (scope : Telescope context count) (arity : Nat) where
  ambient : DependentPaths.Ambient context
  formed : Derivation _ ambient
  guards : Fin arity → WrittenFace scope
  boundary : DependentKan.BoundaryCheck (fun i => (guards i).interpret) ambient

namespace CodedComposition

variable {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
variable (written : CodedComposition scope arity)

abbrev faces := fun i => (written.guards i).interpret
abbrev sideScope (i : Fin arity) := Telescope.dimension (Telescope.face scope (written.faces i).face)
abbrev capType := written.ambient.reindex (DependentPaths.endpointSite context false)
abbrev sideType (i : Fin arity) := written.ambient.reindex (written.faces i).includeInterval
abbrev resultType := written.ambient.reindex (DependentPaths.endpointSite context true)

def capFormation : Derivation context written.capType :=
  .pull written.formed (DependentPaths.endpointSite context false)

def sideFormation (i : Fin arity) : Derivation _ (written.sideType i) :=
  .pull written.formed (written.faces i).includeInterval

def resultFormation : Derivation context written.resultType :=
  .pull written.formed (DependentPaths.endpointSite context true)

structure Inputs (registry : Conversions) (cap : Raw scope) (walls : (i : Fin arity) → Raw (written.sideScope i)) where
  capRead : SelectedArgument registry written.capFormation cap
  wallReads : ∀ i, SelectedArgument registry (written.sideFormation i) (walls i)
  checked : written.boundary.test capRead.checked.member (fun i => (wallReads i).checked.member) = true

def check (registry : Conversions) (cap : Raw scope) (walls : (i : Fin arity) → Raw (written.sideScope i)) :
    Option (written.Inputs registry cap walls) := do
  let lower ← SelectedArgument.select registry written.capFormation cap
  let sides ← allTable (fun i => SelectedArgument.select registry (written.sideFormation i) (walls i))
  if verified : written.boundary.test lower.checked.member (fun i => (sides i).checked.member) = true then
    some ⟨lower, sides, verified⟩
  else none

namespace Inputs

variable {written : CodedComposition scope arity} {registry : Conversions}
variable {cap : Raw scope} {walls : (i : Fin arity) → Raw (written.sideScope i)}
variable (input : written.Inputs registry cap walls)

abbrev valid : DependentKan.Valid written.faces input.capRead.checked.member
    (fun i => (input.wallReads i).checked.member) :=
  (written.boundary.exact _ _).mp input.checked

def result : Typed scope :=
  .given written.resultFormation (DependentKan.compose input.valid)

theorem check_complete : written.check registry cap walls = some input := by
  unfold check
  rw [input.capRead.select_complete]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [allTable_complete _ input.wallReads (fun i => (input.wallReads i).select_complete), Option.bind_some,
    dite_eq_left input.checked]

end Inputs

def infer (registry : Conversions) (cap : Raw scope) (walls : (i : Fin arity) → Raw (written.sideScope i)) :
    Option (Typed scope) :=
  (written.check registry cap walls).map Inputs.result

theorem infer_exact (registry : Conversions) (cap : Raw scope) (walls : (i : Fin arity) → Raw (written.sideScope i))
    (result : Typed scope) :
    written.infer registry cap walls = some result ↔
      ∃ input : written.Inputs registry cap walls, input.result = result := by
  constructor
  · intro computed
    obtain ⟨input, _, same⟩ := Option.map_eq_some_iff.mp computed
    exact ⟨input, same⟩
  · rintro ⟨input, rfl⟩
    unfold infer
    rw [input.check_complete, Option.map_some]

end CodedComposition

namespace WrittenPathExample

open PresheafNat (terminal)
open Russell.UATransport (intervalProduct intervalEndpoint)
open VertexLabelKernel (Vertex display evaluate evaluate_subst pre_congruent)
open BoundSides (CubeSub)
open FormationCompiler (Comparison)

private abbrev parameters := intervalProduct terminal
private abbrev scope := Telescope.empty parameters

private def parameterMap : Map parameters Interval := MixedSubstitution.dimComponent terminal
private def position : WrittenPosition scope := WrittenPosition.reflect scope parameterMap
private def baseMap : Map (intervalProduct parameters) terminal :=
  (forgetDimension _).thenMap (forgetDimension terminal)

private noncomputable abbrev boolLabels := VertexLabelKernel.family Bool
private noncomputable abbrev ambient : DependentPaths.Ambient parameters := boolLabels.reindex baseMap

private def labels (coordinate : Interval.At d) : Vertex d → Bool :=
  Quot.lift (fun (name : CubeSub 1 d) vertex => evaluate vertex (name 0))
    (fun _ _ agrees => funext fun vertex => congrArg (fun (table : Vertex 1) => table 0) (pre_congruent agrees vertex))
    coordinate

private def bodyLabels : Map (intervalProduct parameters) (display Bool).total where
  apply site := ⟨(), labels site.2⟩
  natural site sub := by
    obtain ⟨_, interval⟩ := site
    induction interval using Quot.ind with
    | mk name =>
      exact Sigma.ext rfl (heq_of_eq (funext fun vertex => (evaluate_subst (name 0) sub vertex).symm))

private noncomputable def body : Section ambient :=
  Section.recover (Comparison.canonical boolLabels baseMap) ⟨bodyLabels, fun _ => rfl⟩

private noncomputable def path : Raw scope :=
  .pathAbstract (.given (.given ambient) body)

private def noConversions : Conversions := ⟨fun _ _ => none⟩

private noncomputable abbrev ends := DependentPaths.computedEndpoints body
private noncomputable abbrev line := DependentPaths.line ends

private noncomputable def result : Typed scope :=
  .given (.pull (.given ambient) (evaluationSite line position.interpret))
    (applyHead line (DependentPaths.abstract body) position.interpret)

theorem parameter_path_accepted :
    Raw.inferWrittenPath noConversions path position = some result :=
  rfl

private def probe (side : Bool) : parameters.At 0 := ((), intervalEndpoint side)

/-- There are no scoped dimension names. Evaluation on the same
checked raw path gives distinct values at the two actual parameter sites. -/
theorem parameter_path_reads_endpoint (side : Bool) :
    (result.checked.member.member.apply (probe side)).2 Fin.elim0 = side := by
  have computes := DependentPaths.abstractAt_apply_value body ends (fun _ => rfl) position.interpret (probe side)
  have label := congrArg (fun value : ambient.family.total.At 0 => value.2 Fin.elim0) computes
  change (result.checked.member.member.apply (probe side)).2 Fin.elim0 =
    (body.member.apply ((probe side), position.interpret.apply (probe side))).2 Fin.elim0 at label
  have reads : position.interpret = parameterMap := WrittenPosition.interpret_reflect scope parameterMap
  rw [reads] at label
  cases side <;> exact label

end WrittenPathExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
