import CubicalParameterSurfaceTree

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open MixedSubstitution (Code)
open ParameterRaw (RawScope)

namespace SurfaceTerm

/-- Synthesize the written source once, then perform its checked
mixed cut on the resulting proof. The target is certificate-decorated
syntax, so no target registry is consulted. -/
def elaborateAlong {scope : RawScope} (registry : Conversions) (raw : SurfaceTerm scope)
    {new : Presheaf.{0}} (target : Telescope new newCount) {change : Map new scope.context}
    (_written : Code new scope.telescope change) : Option (ParameterSurface target) :=
  (raw.synthesize registry).map fun source => .decorated (source.pull target change).term

theorem elaborateAlong_same_map {scope : RawScope} (registry : Conversions) (raw : SurfaceTerm scope)
    {new : Presheaf.{0}} (target : Telescope new newCount) {change : Map new scope.context}
    (first next : Code new scope.telescope change) :
    raw.elaborateAlong registry target first = raw.elaborateAlong registry target next := rfl

theorem elaborateAlong_reading {scope : RawScope} (registry receiver : Conversions) (raw : SurfaceTerm scope)
    {new : Presheaf.{0}} (target : Telescope new newCount) {change : Map new scope.context}
    (written : Code new scope.telescope change) :
    (raw.elaborateAlong registry target written).bind (ParameterSurface.infer receiver) =
      (raw.synthesize registry).map (fun read =>
        ⟨read.type.reindex change, read.member.pull change, .pull read.formation change⟩) := by
  unfold elaborateAlong
  cases selected : raw.synthesize registry with
  | none => rfl
  | some read => exact congrArg some (read.pull_reading target change)

theorem elaborateAlong_exact {scope : RawScope} (registry : Conversions) (raw : SurfaceTerm scope)
    {new : Presheaf.{0}} (target : Telescope new newCount) {change : Map new scope.context}
    (written : Code new scope.telescope change) (result : ParameterSurface target) :
    raw.elaborateAlong registry target written = some result ↔
      ∃ source, SurfaceElaborates registry raw source ∧ .decorated (source.pull target change).term = result := by
  simp only [elaborateAlong, Option.map_eq_some_iff, synthesize_iff]

theorem elaborateAlong_none_iff {scope : RawScope} (registry : Conversions) (raw : SurfaceTerm scope)
    {new : Presheaf.{0}} (target : Telescope new newCount) {change : Map new scope.context}
    (written : Code new scope.telescope change) :
    raw.elaborateAlong registry target written = none ↔ ∀ source, ¬SurfaceElaborates registry raw source := by
  rw [elaborateAlong, Option.map_eq_none_iff, synthesize_none_iff]

theorem elaborateAlong_tree {scope : RawScope} {registry : Conversions} {raw : SurfaceTerm scope}
    {new : Presheaf.{0}} {target : Telescope new newCount} {change : Map new scope.context}
    {written : Code new scope.telescope change} {result : ParameterSurface target}
    (accepted : raw.elaborateAlong registry target written = some result) :
    result.CutFreeSyntax ∧ result.ruleTree = raw.ruleTree := by
  obtain ⟨source, checked, rfl⟩ := (raw.elaborateAlong_exact registry target written result).mp accepted
  exact ⟨True.intro, (source.pull_tree target change).trans checked.ruleTree⟩

end SurfaceTerm

namespace SurfaceMixedPathExample

open BoundSides (Dimension)
open DependentPaths (Ambient abstract computedEndpoints endpointPosition formPath pathType)
open FormationCompiler (Derivation)
open NativeJudgement (RuleTree)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalEndpoint intervalProduct)
open ScheduledRussellProducts (Small)

private abbrev outer := intervalProduct terminal
private abbrev scope := Telescope.dimension (.empty terminal)

private def terminalMap (context : Presheaf.{0}) : Map context terminal :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private abbrev domain : Small outer := fibrantNat.reindex (terminalMap outer)
private def head : Derivation outer domain := .pull (.given fibrantNat) (terminalMap outer)
private abbrev ambient : Ambient domain.family.total :=
  fibrantNat.reindex (terminalMap (intervalProduct domain.family.total))

-- The Path in the second field is constant in its own dimension,
-- with endpoints equal to the actual first component of the pair.
private def body : Section ambient :=
  ⟨⟨fun site => ⟨site, site.1.2⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def ambientForm : Derivation _ ambient :=
  .pull (.given fibrantNat) (terminalMap (intervalProduct domain.family.total))

private abbrev fibre := pathType (computedEndpoints body)
private def tail : Derivation _ fibre := formPath ambientForm (computedEndpoints body)

private def first : Section domain :=
  ⟨⟨fun site => ⟨site, (8 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def second : Section (fibre.reindex first.member) := (abstract body).pull first.member
private def supplied : ParameterRaw scope := .given (.sigma head tail) (pairTerm first second)

private def sign : Dimension scope.dimensionCount := .literal ⟨0, by decide⟩ false
private def nested : SurfaceTerm (.of scope) := .pathApply (.second (.embed supplied)) sign

private abbrev scalarFibre : Small domain.family.total := fibrantNat.reindex (terminalMap domain.family.total)
private def scalarTail : Derivation _ scalarFibre := .pull (.given fibrantNat) (terminalMap domain.family.total)
private def scalarSecond : Section (scalarFibre.reindex first.member) :=
  ⟨⟨fun site => ⟨site, (8 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def wrongOperand : ParameterRaw scope := .given (.sigma head scalarTail) (pairTerm first scalarSecond)
private def scalarProjection : SurfaceTerm (.of scope) := .second (.embed wrongOperand)
private def wrong : SurfaceTerm (.of scope) := .pathApply scalarProjection sign

private def noQueries : Conversions := ⟨fun _ _ => none⟩

private def target := Telescope.empty terminal
private def atLower : Map terminal outer :=
  MixedSubstitution.pairDimension (Map.identityMap terminal) (endpointPosition terminal false)
private def lowerCode : Code terminal scope atLower :=
  .dimension (.parameters (Map.identityMap terminal)) (endpointPosition terminal false)

private def readsNegative : SurfaceReading scope → Bool
  | ⟨_, _, .pathApply _ _ _ written _ _⟩ =>
    let lower := written.codes.apply (d := 0) ((), intervalEndpoint false)
    let upper := written.codes.apply (d := 0) ((), intervalEndpoint true)
    lower.val.erase.eval (fun _ => false) && !(upper.val.erase.eval (fun _ => false))
  | _ => false

private def hasNestedTree : RuleTree → Bool
  | .node .pathApply [.node .second [.node .leaf []]] => true
  | _ => false

#guard ((nested.synthesize noQueries).map readsNegative).getD false
#guard (scalarProjection.synthesize noQueries).isSome
#guard !(wrong.synthesize noQueries).isSome
#guard ((nested.elaborateAlong noQueries target lowerCode).map fun output => hasNestedTree output.ruleTree).getD false

private theorem embed_given {context : Presheaf.{0}} {localScope : Telescope context count}
    {type : Small context} (form : Derivation context type) (member : Section type) :
    SurfaceTerm.embed (.given (scope := localScope) form member) =
      .node (.annotated (.given form member)) (fun i => Fin.elim0 i) := by
  rw [SurfaceTerm.embed]
  apply congrArg (SurfaceTerm.node (.annotated (.given form member)))
  funext i
  exact i.elim0

theorem nested_position_is_negative : ((nested.synthesize noQueries).map readsNegative).getD false = true := by
  rw [nested, supplied, embed_given]
  rfl

/-- Execute a checked mixed cut on unannotated Path application of an
unannotated dependent second projection. Rechecking the resulting
certificates uses the same reading and retains both source nodes. -/
theorem nested_signed_path_pulls :
    ∃ (source : SurfaceReading scope) (result : ParameterSurface target),
      nested.synthesize noQueries = some source ∧
      nested.elaborateAlong noQueries target lowerCode = some result ∧ result.CutFreeSyntax ∧
      result.ruleTree = .node .pathApply [.node .second [.node .leaf []]] ∧
      ∀ receiver, result.infer receiver = some
        ⟨source.type.reindex atLower, source.member.pull atLower, .pull source.formation atLower⟩ := by
  have accepted : (nested.synthesize noQueries).isSome = true := by
    rw [nested, supplied, embed_given]
    rfl
  obtain ⟨source, read⟩ := Option.isSome_iff_exists.mp accepted
  refine ⟨source, .decorated (source.pull target atLower).term, read, ?_, True.intro, ?_, ?_⟩
  · rw [SurfaceTerm.elaborateAlong, read]
    rfl
  · refine (source.pull_tree target atLower).trans (((nested.synthesize_iff noQueries source).mp read).ruleTree.trans ?_)
    rw [nested, supplied, embed_given]
    rfl
  · intro receiver
    exact congrArg some (source.pull_reading target atLower)

/-- The other unannotated second projection is accepted. Its selected
fibre is a scalar, and the same outer Path application is rejected. -/
theorem wrong_second_rejected :
    (scalarProjection.synthesize noQueries).isSome = true ∧
      wrong.elaborateAlong noQueries target lowerCode = none := by
  rw [wrong, scalarProjection, wrongOperand, embed_given]
  exact ⟨rfl, rfl⟩

end SurfaceMixedPathExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
