import CubicalLexicalSubstitution
import CubicalLexicalDeclarations
import CubicalMixedGeometryReadback

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open BoundSides (CubeSub Dimension)
open DependentPaths (Interval coordinate scopedPosition)
open FormationCompiler (Comparison Derivation)
open MixedSubstitution (Code liftTerm liftDimension liftFace)
open NeutralSpines (DimensionCode)
open ScheduledRussellProducts (Small)

namespace LexicalSubstitution

/-- Actual context geometry for a simultaneous scoped substitution.
Its coordinates agree with the syntax component on every generalized
site. The ordinary replacements can subsequently be checked against
the actual pulled variable sections of this map. -/
structure Geometry {old new : Presheaf.{0}} (source : Telescope old n) (target : Telescope new m)
    (written : LexicalSubstitution n source.dimensionCount m target.dimensionCount) where
  map : Map new old
  code : Code new source map
  coordinate_eq : ∀ index, map.thenMap (source.dimensionProjection index) = scopedPosition target (written.dimension index)

private theorem coordinate_eval_eq {first next : Dimension d} (same : coordinate first = coordinate next)
    (valuation : CCHMGeometry.Literal → Bool) : first.erase.eval valuation = next.erase.eval valuation :=
  congrArg (Quot.lift (fun sub : CubeSub 1 d => (sub 0).erase.eval valuation)
    (fun _ _ equal => equal 0 valuation)) same

theorem coordinate_dimensionSub {context : Presheaf.{0}} (scope : Telescope context count)
    (index : Fin scope.dimensionCount) (site : context.At d) :
    coordinate (scope.dimensionSub site index) = (scope.dimensionProjection index).apply site :=
  DimensionCode.denote_reflect _

theorem position_literal {context : Presheaf.{0}} (scope : Telescope context count)
    (index : Fin scope.dimensionCount) : scopedPosition scope (.literal index true) = scope.dimensionProjection index :=
  Map.equal_of_apply_eq (fun site => coordinate_dimensionSub scope index site)

private theorem position_underDimension {context : Presheaf.{0}} (scope : Telescope context count)
    (expression : Dimension scope.dimensionCount) :
    (forgetDimension context).thenMap (scopedPosition scope expression) =
      scopedPosition (.dimension scope) (expression.subst CubeSub.weaken) := by
  apply Map.equal_of_apply_eq
  intro d site
  change coordinate (expression.subst (scope.dimensionSub site.1)) =
    coordinate ((expression.subst CubeSub.weaken).subst ((Telescope.dimension scope).dimensionSub site))
  erw [Dimension.subst_compose]
  rfl

namespace Geometry

variable {old new : Presheaf.{0}} {source : Telescope old n} {target : Telescope new m}
variable {written : LexicalSubstitution n source.dimensionCount m target.dimensionCount}
variable (geometry : Geometry source target written)

def ofMap (map : Map new old)
    (coordinate_eq : ∀ index, map.thenMap (source.dimensionProjection index) = scopedPosition target (written.dimension index)) :
    Geometry source target written := ⟨map, Code.factor source map, coordinate_eq⟩

theorem dimensionSub_agrees (site : new.At d) :
    CubeEquivalent (source.dimensionSub (geometry.map.apply site)) (written.dimension.thenDo (target.dimensionSub site)) := by
  intro index valuation
  apply coordinate_eval_eq _ valuation
  exact (coordinate_dimensionSub source index (geometry.map.apply site)).trans
    (congrArg (fun position : Map new Interval => position.apply site) (geometry.coordinate_eq index))

theorem position (expression : Dimension source.dimensionCount) :
    geometry.map.thenMap (scopedPosition source expression) = scopedPosition target (expression.subst written.dimension) := by
  apply Map.equal_of_apply_eq
  intro d site
  change coordinate (expression.subst (source.dimensionSub (geometry.map.apply site))) =
    coordinate ((expression.subst written.dimension).subst (target.dimensionSub site))
  rw [Dimension.subst_compose]
  exact Quot.sound ((geometry.dimensionSub_agrees site).before (fun _ : Fin 1 => expression))

/-- Both signed readings produce the same literal canonical code. -/
theorem quote (expression : Dimension source.dimensionCount) (site : new.At d) :
    source.quoteExpression (geometry.map.apply site) expression =
      target.quoteExpression site (expression.subst written.dimension) :=
  congrArg (fun position : Map new Interval => DimensionCode.fromInterval.apply (position.apply site))
    (geometry.position expression)

theorem scopedExterior (guard : Dimension source.dimensionCount) :
    DependentKan.Exterior.scoped target (guard.subst written.dimension) =
      (DependentKan.Exterior.scoped source guard).pull geometry.map := by
  apply ExteriorReadback.same_of_holds
  intro d site
  change (target.quoteExpression site (guard.subst written.dimension)).val.erase.holds [] = true ↔
    (source.quoteExpression (geometry.map.apply site) guard).val.erase.holds [] = true
  rw [geometry.quote guard site]

theorem face (guard : Dimension source.dimensionCount) :
    target.faceOfExpression (guard.subst written.dimension) = (source.faceOfExpression guard).pull geometry.map :=
  congrArg DependentKan.Exterior.face (geometry.scopedExterior guard)

def variableMember (index : Fin n) : Section ((variableType source index).reindex geometry.map) :=
  (variableSection source index).pull geometry.map

def variableForm (declarations : VariableDeclarations source) (index : Fin n) :
    Derivation new ((variableType source index).reindex geometry.map) :=
  .pull (declarations.variableForm index) geometry.map

theorem variableMember_projects (index : Fin n) (site : new.At d) :
    ((variableType source index).family.reindexFamilyMap geometry.map).value.apply
      ((geometry.variableMember index).member.apply site) =
    (variableSection source index).member.apply (geometry.map.apply site) :=
  Section.recover_value (Comparison.canonical (variableType source index) geometry.map)
    ((variableSection source index).along geometry.map) site

/-- The typed substitution program delivers the exact original binder
member at the actual substituted environment. -/
theorem lookup_projects (index : Fin n) (site : new.At d) :
    ((source.field index).type.family.reindexFamilyMap ((source.field index).pull geometry.map).parameter).value.apply
      (geometry.code.compileLookup index site).canonical = (source.field index).member.apply (geometry.map.apply site) := by
  rw [Code.compileLookup_canonical]
  let field := (source.field index).pull geometry.map
  exact (field.type.family.reindexLift field.parameter).lift_value site (field.member.apply site) (field.atParameter site)

/-- The executable lookup agrees with actual pullback of the declared
variable, compared in the binder's original displayed total space. -/
theorem lookup_matches_variableMember (index : Fin n) (site : new.At d) :
    ((source.field index).type.family.reindexFamilyMap ((source.field index).pull geometry.map).parameter).value.apply
      (geometry.code.compileLookup index site).canonical =
    ((source.field index).type.family.reindexFamilyMap (source.field index).parameter).value.apply
      (((variableType source index).family.reindexFamilyMap geometry.map).value.apply
        ((geometry.variableMember index).member.apply site)) := by
  rw [geometry.lookup_projects, geometry.variableMember_projects]
  let field := source.field index
  exact ((field.type.family.reindexLift field.parameter).lift_value (geometry.map.apply site)
    (field.member.apply (geometry.map.apply site)) (field.atParameter (geometry.map.apply site))).symm

/-- Lift through the actual dependent binder selected by target type
formation. The comparison may choose a presentation of the pulled fibre. -/
def underTermComparison {oldType : Small old} {localType : Small new}
    (comparison : Comparison localType oldType geometry.map) :
    Geometry (.term source oldType) (.term target localType) written.termBinder where
  map := comparison.map.value
  code := .term (geometry.code.precompose localType.family.projection) ⟨comparison.map.value, comparison.map.over⟩
  coordinate_eq index := by
    apply Map.equal_of_apply_eq
    intro d site
    change (source.dimensionProjection index).apply (comparison.map.value.apply site).1 =
      (scopedPosition target (written.dimension index)).apply site.1
    rw [show (comparison.map.value.apply site).1 = geometry.map.apply site.1 from comparison.map.over site]
    exact congrArg (fun position : Map new Interval => position.apply site.1) (geometry.coordinate_eq index)

def underTerm (type : Small old) :
    Geometry (.term source type) (.term target (type.reindex geometry.map)) written.termBinder :=
  geometry.underTermComparison (Comparison.canonical type geometry.map)

@[simp] theorem underTermComparison_map {oldType : Small old} {localType : Small new}
    (comparison : Comparison localType oldType geometry.map) :
    (geometry.underTermComparison comparison).map = comparison.map.value := rfl

theorem underTermComparison_project {oldType : Small old} {localType : Small new}
    (comparison : Comparison localType oldType geometry.map) :
    (geometry.underTermComparison comparison).map.thenMap oldType.family.projection =
      localType.family.projection.thenMap geometry.map :=
  Map.equal_of_apply_eq (fun site => comparison.map.over site)

theorem underTerm_map (type : Small old) : (geometry.underTerm type).map = liftTerm geometry.map type := rfl

theorem underTerm_code (type : Small old) : (geometry.underTerm type).code = geometry.code.underTerm type := rfl

/-- The newest variable is observed by the actual comparison of the
two extended families. Older variables retain the prefix projection. -/
theorem underTermComparison_newest {oldType : Small old} {localType : Small new}
    (comparison : Comparison localType oldType geometry.map) (site : localType.family.total.At d) :
    ((Telescope.term source oldType).field 0).member.apply ((geometry.underTermComparison comparison).map.apply site) =
      comparison.map.value.apply site := rfl

theorem underTermComparison_earlier {oldType : Small old} {localType : Small new}
    (comparison : Comparison localType oldType geometry.map) (index : Fin n) (site : localType.family.total.At d) :
    ((Telescope.term source oldType).field index.succ).member.apply
      ((geometry.underTermComparison comparison).map.apply site) =
      (source.field index).member.apply (geometry.map.apply site.1) := by
  exact congrArg (source.field index).member.apply (comparison.map.over site)

def underDimension : Geometry (.dimension source) (.dimension target) written.dimensionBinder where
  map := liftDimension geometry.map
  code := geometry.code.underDimension
  coordinate_eq index := by
    refine Fin.cases ?_ (fun old => ?_) index
    · change (liftDimension geometry.map).thenMap
        ((Telescope.dimension source).dimensionProjection (0 : Fin (source.dimensionCount + 1))) =
        scopedPosition (.dimension target) (.literal (0 : Fin (target.dimensionCount + 1)) true)
      erw [position_literal]
      exact Map.equal_of_apply_eq (fun _ => rfl)
    · change (liftDimension geometry.map).thenMap ((Telescope.dimension source).dimensionProjection old.succ) =
        scopedPosition (.dimension target) ((written.dimension old).subst CubeSub.weaken)
      erw [← position_underDimension]
      apply Map.equal_of_apply_eq
      intro d site
      exact congrArg (fun position : Map new Interval => position.apply site.1) (geometry.coordinate_eq old)

theorem underDimension_map : geometry.underDimension.map = liftDimension geometry.map := rfl

theorem underDimension_code : geometry.underDimension.code = geometry.code.underDimension := rfl

theorem underDimension_fresh {d : Nat} (site : (Russell.UATransport.intervalProduct new).At d) :
    ((Telescope.dimension source).dimensionProjection (0 : Fin (source.dimensionCount + 1))).apply
      (geometry.underDimension.map.apply site) = site.2 :=
  rfl

theorem underDimension_ordinary (index : Fin n) (site : (Russell.UATransport.intervalProduct new).At d) :
    ((Telescope.dimension source).field index).member.apply (geometry.underDimension.map.apply site) =
      (source.field index).member.apply (geometry.map.apply site.1) := rfl

private theorem onSourceFace {sourceFace : Face old} {targetFace : Face new}
    (same : targetFace = sourceFace.pull geometry.map) (site : targetFace.context.At d) :
    sourceFace.holds (geometry.map.apply site.val) :=
  Eq.mp (congrArg (fun guard : Face new => guard.holds site.val) same) site.property

/-- The maps into two specified face contexts are lifted through the
actual pullback comparison, retaining their original face spellings. -/
def underFaceOf (sourceFace : Face old) (targetFace : Face new) (same : targetFace = sourceFace.pull geometry.map) :
    Geometry (.face source sourceFace) (.face target targetFace) written where
  map := MixedSubstitution.insertFace ((forgetFace targetFace).thenMap geometry.map) sourceFace
    (geometry.onSourceFace same)
  code := .face (geometry.code.precompose (forgetFace targetFace)) (geometry.onSourceFace same)
  coordinate_eq index := by
    apply Map.equal_of_apply_eq
    intro d site
    exact congrArg (fun position : Map new Interval => position.apply site.val) (geometry.coordinate_eq index)

theorem underFaceOf_map {sourceFace : Face old} {targetFace : Face new}
    (same : targetFace = sourceFace.pull geometry.map) :
    HEq (geometry.underFaceOf sourceFace targetFace same).map (liftFace geometry.map sourceFace) := by
  subst targetFace
  apply heq_of_eq
  exact Map.equal_of_apply_eq (fun _ => Subtype.ext rfl)

theorem underFaceOf_code {sourceFace : Face old} {targetFace : Face new}
    (same : targetFace = sourceFace.pull geometry.map) :
    HEq (geometry.underFaceOf sourceFace targetFace same).code (geometry.code.underFace sourceFace) := by
  subst targetFace
  rfl

theorem underFaceOf_project {sourceFace : Face old} {targetFace : Face new}
    (same : targetFace = sourceFace.pull geometry.map) :
    (geometry.underFaceOf sourceFace targetFace same).map.thenMap (forgetFace sourceFace) =
      (forgetFace targetFace).thenMap geometry.map :=
  Map.equal_of_apply_eq (fun _ => rfl)

theorem underFaceOf_ordinary {sourceFace : Face old} {targetFace : Face new}
    (same : targetFace = sourceFace.pull geometry.map) (index : Fin n) (site : targetFace.context.At d) :
    ((Telescope.face source sourceFace).field index).member.apply
      ((geometry.underFaceOf sourceFace targetFace same).map.apply site) =
      (source.field index).member.apply (geometry.map.apply site.val) := rfl

def underFace (guard : Dimension source.dimensionCount) :
    Geometry (.face source (source.faceOfExpression guard))
      (.face target (target.faceOfExpression (guard.subst written.dimension))) written :=
  geometry.underFaceOf _ _ (geometry.face guard)

theorem writtenFace (guard : Dimension source.dimensionCount) :
    (WrittenFace.ofScoped target (guard.subst written.dimension)).interpret =
      (WrittenFace.ofScoped source guard).interpret.pull geometry.map := by
  rw [WrittenFace.interpret_scoped, WrittenFace.interpret_scoped]
  exact geometry.scopedExterior guard

/-- A lexical wall lives over the actual interpreted face, even when
the face was written through the canonical code presentation. -/
def underWrittenFace (guard : Dimension source.dimensionCount) :
    Geometry (.face source (WrittenFace.ofScoped source guard).interpret.face)
      (.face target (WrittenFace.ofScoped target (guard.subst written.dimension)).interpret.face) written :=
  geometry.underFaceOf _ _ (congrArg DependentKan.Exterior.face (geometry.writtenFace guard))

def identity {context : Presheaf.{0}} (scope : Telescope context count) :
    Geometry scope scope LexicalSubstitution.identity where
  map := Map.identityMap context
  code := Code.factor scope (Map.identityMap context)
  coordinate_eq index := (Map.equal_of_apply_eq (fun _ => rfl)).trans (position_literal scope index).symm

/-- Writing two successive substitutions keeps their composite actual
map. The typed code for the first map is precomposed by the second. -/
def thenDo {last : Presheaf.{0}} {finalScope : Telescope last p}
    {further : LexicalSubstitution m target.dimensionCount p finalScope.dimensionCount}
    (next : Geometry target finalScope further) : Geometry source finalScope (written.thenDo further) where
  map := next.map.thenMap geometry.map
  code := geometry.code.precompose next.map
  coordinate_eq index := by
    calc
      (next.map.thenMap geometry.map).thenMap (source.dimensionProjection index) =
          next.map.thenMap (geometry.map.thenMap (source.dimensionProjection index)) :=
        Map.equal_of_apply_eq (fun _ => rfl)
      _ = next.map.thenMap (scopedPosition target (written.dimension index)) :=
        congrArg (fun position : Map new Interval => next.map.thenMap position) (geometry.coordinate_eq index)
      _ = scopedPosition finalScope ((written.thenDo further).dimension index) := next.position (written.dimension index)

/-- A checked ordinary argument itself supplies the newest field of
the actual substitution map into the extended context. -/
def singleTerm {context : Presheaf.{0}} (scope : Telescope context count) {type : Small context}
    (argumentCode : LexicalTerm count scope.dimensionCount) (argument : Section type) :
    Geometry (.term scope type) scope (LexicalSubstitution.singleTerm argumentCode) where
  map := argument.member
  code := .term (Code.factor scope (Map.identityMap context)) ⟨argument.member, argument.indexed⟩
  coordinate_eq index := by
    refine (Map.equal_of_apply_eq ?_).trans (position_literal scope index).symm
    intro d site
    exact congrArg (scope.dimensionProjection index).apply (argument.indexed site)

/-- Substitute a signed position into the newest dimension, with all
other coordinates and ordinary fields fixed. -/
def singleDimension {context : Presheaf.{0}} (scope : Telescope context count) (position : Dimension scope.dimensionCount) :
    Geometry (.dimension scope) scope (LexicalSubstitution.singleDimension position) where
  map := DependentPaths.siteMap (scopedPosition scope position)
  code := .dimension (Code.factor scope (Map.identityMap context)) (scopedPosition scope position)
  coordinate_eq index := by
    refine Fin.cases ?_ (fun old => ?_) index
    · exact Map.equal_of_apply_eq (fun _ => rfl)
    · exact (Map.equal_of_apply_eq (fun _ => rfl)).trans (position_literal scope old).symm

/-- With the actual argument compared at its declared dependent type,
the ordinary substitution square commutes as a map of telescopes. -/
theorem singleTerm_map_square {oldType : Small old} {localType : Small new}
    (comparison : Comparison localType oldType geometry.map) (argumentCode : LexicalTerm n source.dimensionCount)
    (argument : Section oldType) (localArgument : Section localType)
    (agrees : Section.Compares comparison argument localArgument) :
    (singleTerm target (argumentCode.subst written) localArgument).map.thenMap (geometry.underTermComparison comparison).map =
      geometry.map.thenMap (singleTerm source argumentCode argument).map :=
  Map.equal_of_apply_eq (fun site => agrees site)

/-- The dimension substitution square uses the actual signed position
of the substituted expression on both sides. -/
theorem singleDimension_map_square (position : Dimension source.dimensionCount) :
    (singleDimension target (position.subst written.dimension)).map.thenMap geometry.underDimension.map =
      geometry.map.thenMap (singleDimension source position).map := by
  apply Map.equal_of_apply_eq
  intro d site
  exact Prod.ext rfl ((congrArg (fun value : Map new Interval => value.apply site) (geometry.position position)).symm)

end Geometry

end LexicalSubstitution

namespace LexicalSubstitutionGeometryExample

open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalEndpoint)
open LexicalSubstitution (Geometry)

private abbrev root := Telescope.empty terminal
private abbrev target := Telescope.dimension root
private abbrev source := Telescope.dimension (.dimension (.term root fibrantNat))

private def three : Section fibrantNat :=
  ⟨⟨fun site => ⟨site, (3 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def negative : Dimension target.dimensionCount := .literal ⟨0, by decide⟩ false

private def ordinary := Geometry.singleTerm root (.name 3) three
private def written : LexicalSubstitution 1 source.dimensionCount 0 target.dimensionCount :=
  (LexicalSubstitution.singleTerm (.name 3 : LexicalTerm 0 0)).dimensionBinder.dimensionBinder.thenDo
    (LexicalSubstitution.singleDimension negative)
private def mixed : Geometry source target written :=
  ordinary.underDimension.underDimension.thenDo (Geometry.singleDimension target negative)
private def guard : Dimension source.dimensionCount := .literal ⟨0, by decide⟩ true
private def restricted := mixed.underWrittenFace guard
private abbrev targetFace := (WrittenFace.ofScoped target (guard.subst written.dimension)).interpret

private def observesFace (side : Bool) : Bool :=
  targetFace.test.exposed (d := 0) ((), intervalEndpoint side)

private def lower : targetFace.face.context.At 0 := ⟨((), intervalEndpoint false), rfl⟩

private def readBound : Nat :=
  let member : fibrantNat.family.total.At 0 :=
    ((Telescope.face source (WrittenFace.ofScoped source guard).interpret.face).field 0).member.apply
      (restricted.map.apply lower)
  member.2

/-- One actual term assignment and a negative dimension assignment
are composed first. Restricting to the written face then admits the
lower target vertex and keeps the former ordinary binder's value. -/
theorem mixed_signed_face_and_binder : observesFace false = true ∧ observesFace true = false ∧ readBound = 3 :=
  ⟨rfl, rfl, rfl⟩

#guard observesFace false && !(observesFace true)
#guard readBound == 3

end LexicalSubstitutionGeometryExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
