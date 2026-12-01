import CubicalParameterSurfaceTree

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ParameterRaw (RawScope)
open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

namespace ParameterDecorated

/-- Normal written values retain introductions and explicit
conversion certificates. A checked elimination can be recorded
as its actual supplied result at its formed type. -/
def ValueNormal :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → ParameterDecorated scope member → Prop
  | _, _, _, _, _, .given .. | _, _, _, _, _, .variable .. => True
  | _, _, _, _, _, .lambda _ body | _, _, _, _, _, .pathAbstract body
  | _, _, _, _, _, .convert _ _ body => body.ValueNormal
  | _, _, _, _, _, .pair _ lhs rhs | _, _, _, _, _, .glue _ lhs rhs _ =>
    lhs.ValueNormal ∧ rhs.ValueNormal
  | _, _, _, _, _, .pathAbstractAt ends body _ =>
    (∀ side, (ends side).ValueNormal) ∧ body.ValueNormal
  | _, _, _, _, _, _ => False

structure ValueNormalization {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (source : ParameterDecorated scope member) where
  term : ParameterDecorated scope member
  formation : term.read.formation = source.read.formation
  normal : term.ValueNormal

/-- Record the exact members computed by decorated eliminations and
recurse through all retained introduction and conversion premises.
Indices contain their actual sections, so evaluating a proved
elimination requires no further registry queries. -/
def normalizeValues :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} →
    (source : ParameterDecorated scope member) → ValueNormalization source
  | _, _, _, _, _, .given form member => ⟨.given form member, rfl, True.intro⟩
  | _, _, _, _, _, .variable scope index => ⟨.variable scope index, rfl, True.intro⟩
  | _, _, _, _, _, .lambda form body =>
    let argument := body.normalizeValues
    ⟨.lambda form argument.term, congrArg (Derivation.pi form) argument.formation, argument.normal⟩
  | _, _, _, _, _, .pair form lhs rhs =>
    let left := lhs.normalizeValues
    let right := rhs.normalizeValues
    ⟨.pair form left.term right.term, congrArg (fun head => Derivation.sigma head form) left.formation,
      ⟨left.normal, right.normal⟩⟩
  | _, _, _, _, _, .convert form iso term =>
    let value := term.normalizeValues
    ⟨.convert form iso value.term, rfl, value.normal⟩
  | _, _, _, _, _, .pathAbstract term =>
    let value := term.normalizeValues
    ⟨.pathAbstract value.term, congrArg (fun form => DependentPaths.formPath form _) value.formation, value.normal⟩
  | _, _, _, _, _, .pathAbstractAt ends body ready =>
    let value := body.normalizeValues
    let endpoints := fun side => (ends side).normalizeValues
    ⟨.pathAbstractAt (fun side => (endpoints side).term) value.term ready,
      congrArg (fun form => DependentPaths.formPath form _) value.formation,
      ⟨fun side => (endpoints side).normal, value.normal⟩⟩
  | _, _, _, _, _, .glue form lhs rhs compatible =>
    let base := lhs.normalizeValues
    let part := rhs.normalizeValues
    ⟨.glue form base.term part.term compatible, rfl, ⟨base.normal, part.normal⟩⟩
  | _, _, _, _, _, .apply (function := function) (argument := argument) form _ _ =>
    ⟨.given (.pull form argument.member) (application function argument), rfl, True.intro⟩
  | _, _, _, _, _, .first (pair := input) form _ =>
    ⟨.given form (sigmaFirst input), rfl, True.intro⟩
  | _, _, _, _, _, .second (pair := input) form _ =>
    ⟨.given (.pull form (sigmaFirst input).member) (sigmaSecond input), rfl, True.intro⟩
  | _, _, _, _, _, .pathApply form line _ _ position _ =>
    ⟨.given (.pull form (DependentPaths.evaluationSite line position)) _, rfl, True.intro⟩
  | context, _, _, _, _, .compose _ _ _ form _ _ ready =>
    ⟨.given (.pull form (DependentPaths.endpointSite context true)) (DependentKan.compose ready), rfl, True.intro⟩
  | _, _, _, _, _, .unglue formed _ =>
    ⟨.given formed.base _, rfl, True.intro⟩
  | _, _, _, _, _, .ascribeRussell (code := code) meaning _ _ =>
    ⟨.given (DependentRussell.selectedFormation code meaning) _, rfl, True.intro⟩

theorem normalizeValues_reading {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (term : ParameterDecorated scope member) :
    term.normalizeValues.term.inferredMember = term.inferredMember :=
  congrArg (InferredMember.mk type member) term.normalizeValues.formation

theorem normalizeValues_fixed {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (term : ParameterDecorated scope member) :
    term.ValueNormal → term.normalizeValues.term = term := by
  induction term <;> intro ready
  all_goals simp_all only [normalizeValues, ValueNormal]

theorem normalizeValues_idempotent {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (term : ParameterDecorated scope member) :
    term.normalizeValues.term.normalizeValues.term = term.normalizeValues.term :=
  normalizeValues_fixed _ term.normalizeValues.normal

/-- Both orders retain the same whole reading at a mixed site,
including the literal pulled formation. -/
theorem normalizeValues_pull_reading {context new : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (term : ParameterDecorated scope member)
    (target : Telescope new newCount) (change : Map new context) :
    ((term.normalizeValues.term.pull target change).normalizeValues.term).inferredMember =
      ((term.pull target change).normalizeValues.term).inferredMember := by
  rw [normalizeValues_reading, normalizeValues_reading]
  simp only [inferredMember, pull_formation, term.normalizeValues.formation]

end ParameterDecorated

namespace SurfaceTerm

/-- Check the written input then produce certificate-decorated
value syntax. All rechecking of the resulting term is local. -/
def normalizeValues {scope : RawScope} (registry : Conversions) (source : SurfaceTerm scope) :
    Option (ParameterSurface scope.telescope) :=
  (source.synthesize registry).map fun read => .decorated read.term.normalizeValues.term

theorem normalizeValues_reading {scope : RawScope} (registry receiver : Conversions) (source : SurfaceTerm scope) :
    (source.normalizeValues registry).bind (ParameterSurface.infer receiver) =
      (source.synthesize registry).map SurfaceReading.inferredMember := by
  unfold normalizeValues
  cases source.synthesize registry with
  | none => rfl
  | some checked =>
    exact congrArg some (ParameterDecorated.normalizeValues_reading checked.term)

theorem normalizeValues_failure {scope : RawScope} (registry : Conversions) (source : SurfaceTerm scope) :
    source.normalizeValues registry = none ↔ ∀ result, ¬SurfaceElaborates registry source result := by
  rw [normalizeValues, Option.map_eq_none_iff, source.synthesize_none_iff]

theorem normalizeValues_normal {scope : RawScope} (registry : Conversions) (source : SurfaceTerm scope)
    {result : ParameterSurface scope.telescope}
    (selected : source.normalizeValues registry = some result) :
    ∃ (type : Small scope.context) (member : Section type) (term : ParameterDecorated scope.telescope member),
      result = .decorated term ∧ term.ValueNormal := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp selected
  exact ⟨_, _, _, rfl, ParameterDecorated.ValueNormalization.normal _⟩

end SurfaceTerm

namespace SurfaceValueExample

open PresheafNat (terminal fibrantNat)

private abbrev scope := Telescope.empty terminal
private abbrev ambient : DependentPaths.Ambient terminal := fibrantNat.reindex (forgetDimension terminal)

private def body : Section ambient :=
  ⟨⟨fun site => ⟨site, (9 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def path : ParameterRaw scope :=
  .given (DependentPaths.formPath (.given ambient) (DependentPaths.computedEndpoints body))
    (DependentPaths.abstract body)

private def term : SurfaceTerm (.of scope) := .pathApply (SurfaceTerm.embed path) .bottom
private def rejectsConversions : Conversions := ⟨fun _ _ => none⟩

#guard match term.normalizeValues rejectsConversions with
  | some (.decorated (.given _ _)) => true
  | _ => false

end SurfaceValueExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
