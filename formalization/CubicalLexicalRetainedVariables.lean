import CubicalLexicalReplayContext
import CubicalLexicalTermCatalogue

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open BoundSides (Dimension)
open LexicalSubstitution (Geometry)

/-- A retained declaration compares the actual prefix types of its
two telescope fields. Both dependency projections and field values
are computed at the actual changed environment. -/
structure ComparedFields {old new : Presheaf.{0}} (source : Field old) (target : Field new)
    (change : Map new old) where
  prefixMap : Map target.prefixContext source.prefixContext
  types : Comparison target.type source.type prefixMap
  parameters : target.parameter.thenMap prefixMap = change.thenMap source.parameter
  members : ∀ {d} (site : new.At d),
    types.map.value.apply (target.member.apply site) = source.member.apply (change.apply site)

namespace ComparedFields

variable {old new : Presheaf.{0}} {source : Field old} {target : Field new} {change : Map new old}

def identity (field : Field old) : ComparedFields field field (Map.identityMap old) where
  prefixMap := Map.identityMap field.prefixContext
  types := ⟨FamilyMap.identityFamily field.type.family.projection,
    FamilyMap.identityLift field.type.family.projection, FamilyMap.identity_preserves field.type.kan⟩
  parameters := Map.equal_of_apply_eq (fun _ => rfl)
  members _ := rfl

/-- Transport the declaration correspondence along the actual
projection square of a further pair of scopes. -/
def underMaps (compared : ComparedFields source target change)
    {earlier later : Presheaf.{0}} (sourceMap : Map earlier old) (targetMap : Map later new) (sub : Map later earlier)
    (square : targetMap.thenMap change = sub.thenMap sourceMap) :
    ComparedFields (source.pull sourceMap) (target.pull targetMap) sub where
  prefixMap := compared.prefixMap
  types := compared.types
  parameters := Map.equal_of_apply_eq (fun site =>
    (congrArg (fun f => f.apply (targetMap.apply site)) compared.parameters).trans
      (congrArg source.parameter.apply (congrArg (fun f => f.apply site) square)))
  members site := (compared.members (targetMap.apply site)).trans
    (congrArg source.member.apply (congrArg (fun f => f.apply site) square))

/-- Compare the actual target variable type directly with the
declared source type at its original dependency prefix. -/
def compareToPrefix (compared : ComparedFields source target change) :
    Comparison target.inContext source.type (change.thenMap source.parameter) :=
  let pulled := Comparison.canonical target.type target.parameter
  let composed : Comparison target.inContext source.type (target.parameter.thenMap compared.prefixMap) :=
    ⟨pulled.map.thenFamily compared.types.map, pulled.lift.thenLift compared.types.lift,
      FamilyMap.Preserves.thenFamily pulled.preserves compared.types.preserves⟩
  compared.parameters ▸ composed

private theorem transportedComparison_value {base here : Presheaf.{0}} {A : Small base} {B : Small here}
    {first next : Map here base} (eq : first = next) (comparison : Comparison B A first)
    {d : Nat} (value : B.family.total.At d) :
    (eq ▸ comparison : Comparison B A next).map.value.apply value = comparison.map.value.apply value := by
  subst next
  rfl

theorem compareToPrefix_projects (compared : ComparedFields source target change) {d : Nat} (site : new.At d) :
    compared.compareToPrefix.map.value.apply (target.sectionMap.apply site) =
      source.member.apply (change.apply site) := by
  unfold compareToPrefix
  refine (transportedComparison_value compared.parameters _ (target.sectionMap.apply site)).trans ?_
  change compared.types.map.value.apply
    ((target.type.family.reindexFamilyMap target.parameter).value.apply (target.sectionMap.apply site)) = _
  exact (congrArg compared.types.map.value.apply ((target.type.family.reindexLift target.parameter).lift_value
    site (target.member.apply site) (target.atParameter site))).trans (compared.members site)

end ComparedFields

/-- The target variable selected by a written assignment, together
with the actual comparison of its declaration prefix. -/
structure RetainedVariable (ctx : SubstitutionContext) (index : Fin ctx.n) where
  targetIndex : Fin ctx.m
  written : ctx.written.variable index = .variable targetIndex
  fields : ComparedFields (ctx.source.field index) (ctx.target.field targetIndex) ctx.geometry.map

abbrev RetainedVariables (ctx : SubstitutionContext) := ∀ index : Fin ctx.n, RetainedVariable ctx index

namespace RetainedVariables

def identity (scope : Telescope context count) (declarations : VariableDeclarations scope) :
    RetainedVariables ⟨scope, scope, .identity, Geometry.identity scope, declarations, declarations⟩ :=
  fun index => ⟨index, rfl, ComparedFields.identity (scope.field index)⟩

variable {ctx : SubstitutionContext}

def termBinder (retained : RetainedVariables ctx) {domain : Small ctx.old} {nextDomain : Small ctx.new}
    (head : Derivation ctx.old domain) (nextHead : Derivation ctx.new nextDomain)
    (domains : Comparison nextDomain domain ctx.geometry.map) :
    RetainedVariables (ctx.termBinder head nextHead domains) := by
  intro index
  refine Fin.cases (motive := fun i => RetainedVariable (ctx.termBinder head nextHead domains) i) ?_ (fun earlier => ?_) index
  · exact ⟨(0 : Fin (ctx.m + 1)), rfl, ⟨ctx.geometry.map, domains, Map.equal_of_apply_eq (fun site => (domains.map.over site).symm), fun _ => rfl⟩⟩
  · let previous := retained earlier
    refine ⟨previous.targetIndex.succ, ?_, ?_⟩
    · change (ctx.written.variable earlier).rename LexicalSubstitution.termWeakening = _
      rw [previous.written]
      rfl
    · exact previous.fields.underMaps domain.family.projection nextDomain.family.projection domains.map.value
        (ctx.geometry.underTermComparison_project domains).symm

def dimensionBinder (retained : RetainedVariables ctx) :
    RetainedVariables ctx.dimensionBinder := by
  intro index
  let previous := retained index
  refine ⟨previous.targetIndex, ?_, ?_⟩
  · change (ctx.written.variable index).rename LexicalSubstitution.dimensionWeakening = _
    rw [previous.written]
    rfl
  · exact previous.fields.underMaps (forgetDimension ctx.old) (forgetDimension ctx.new)
      ctx.dimensionBinder.geometry.map (Map.equal_of_apply_eq fun _ => rfl)

def faceBinder (retained : RetainedVariables ctx) (face : Face ctx.old) :
    RetainedVariables (ctx.faceBinder face) := by
  intro index
  let previous := retained index
  exact ⟨previous.targetIndex, previous.written,
    previous.fields.underMaps (forgetFace face) (forgetFace (face.pull ctx.geometry.map))
      (ctx.faceBinder face).geometry.map (Map.equal_of_apply_eq fun _ => rfl)⟩

def writtenFaceBinder (retained : RetainedVariables ctx) (guard : BoundSides.Dimension ctx.source.dimensionCount) :
    RetainedVariables (ctx.writtenFaceBinder guard) := by
  intro index
  let previous := retained index
  let first := (WrittenFace.ofScoped ctx.source guard).interpret.face
  let next := (WrittenFace.ofScoped ctx.target (guard.subst ctx.written.dimension)).interpret.face
  exact ⟨previous.targetIndex, previous.written, previous.fields.underMaps (forgetFace first) (forgetFace next)
    (ctx.writtenFaceBinder guard).geometry.map (Map.equal_of_apply_eq fun _ => rfl)⟩

/-- This supplies the variable clause of lexical replay directly from
retained telescope fields, including after a nonidentity change. -/
def recheck (retained : RetainedVariables ctx) (host : LexicalHost) (index : Fin ctx.n) :
    RecheckedSynthesis host ctx (.variable index) (ctx.sourceDecls.readVariable index) := by
  let selected := retained index
  let reading := ctx.targetDecls.readVariable selected.targetIndex
  have accepted : Synthesizes host ctx.target ctx.targetDecls (ctx.written.variable index) reading :=
    selected.written.symm ▸ .variable ctx.targetDecls selected.targetIndex
  apply variableReplayFromProjection host ctx index reading accepted selected.fields.compareToPrefix
  intro dimension site
  change selected.fields.compareToPrefix.map.value.apply
    ((ctx.targetDecls.readVariable selected.targetIndex).member.member.apply site) =
      (ctx.source.field index).member.apply (ctx.geometry.map.apply site)
  rw [VariableDeclarations.readVariable_member]
  exact selected.fields.compareToPrefix_projects site

end RetainedVariables

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
