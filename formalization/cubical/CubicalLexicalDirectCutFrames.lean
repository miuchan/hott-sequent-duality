import CubicalLexicalDirectCuts
import CubicalLexicalOrdinarySubstitutionComposition
import CubicalFormationComparisonCoherence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open FormationCompiler (Comparison Derivation)
open Lexical (SubstitutionContext substitutionComparisonThen substitutionSectionThen)
open ScheduledRussellProducts (Small)

/-- Successive restrictions have the Cartesian map obtained by
composing their two family projections. -/
def successiveProjection {old middle new : Presheaf.{0}}
    (type : Small old) (outer : Map middle old) (inner : Map new middle) :
    Comparison ((type.reindex outer).reindex inner) type (inner.thenMap outer) :=
  substitutionComparisonThen (Comparison.canonical type outer) (Comparison.canonical (type.reindex outer) inner)

/-- Compare the two literal formation indices above the same
composite map by Cartesian uniqueness over the identity of the final
context. The comparison includes preservation of chosen Kan data. -/
def flattenPullback {old middle new : Presheaf.{0}}
    (type : Small old) (outer : Map middle old) (inner : Map new middle) :
    Comparison ((type.reindex outer).reindex inner) (type.reindex (inner.thenMap outer)) (Map.identityMap new) :=
  (Comparison.canonical type (inner.thenMap outer)).compareAlong (successiveProjection type outer inner)

theorem flattenPullback_projects {old middle new : Presheaf.{0}}
    (type : Small old) (outer : Map middle old) (inner : Map new middle) :
    (flattenPullback type outer inner).map.value.thenMap (type.family.reindexFamilyMap (inner.thenMap outer)).value =
      (successiveProjection type outer inner).map.value :=
  Comparison.compareAlong_totalMap (change := Map.identityMap new)
    (Comparison.canonical type (inner.thenMap outer)) (successiveProjection type outer inner)

theorem flattenPullback_sections {old middle new : Presheaf.{0}}
    {type : Small old} (member : Section type) (outer : Map middle old) (inner : Map new middle) :
    Section.Compares (flattenPullback type outer inner) (member.pull (inner.thenMap outer)) ((member.pull outer).pull inner) :=
  Comparison.compareAlong_sections (change := Map.identityMap new) (Comparison.canonical type (inner.thenMap outer))
    (successiveProjection type outer inner) (source := member) (middleSection := member.pull (inner.thenMap outer))
    (newSection := (member.pull outer).pull inner)
    (Section.recover_compares (Comparison.canonical type (inner.thenMap outer)) member)
    (substitutionSectionThen (before := Comparison.canonical type outer)
      (after := Comparison.canonical (type.reindex outer) inner)
      (Section.recover_compares (Comparison.canonical type outer) member)
      (Section.recover_compares (Comparison.canonical (type.reindex outer) inner) (member.pull outer)))

private theorem convertIdentityComparison {context : Presheaf.{0}} {type moved : Small context}
    (comparison : Comparison moved type (Map.identityMap context)) {first : Section type} {next : Section moved}
    (agrees : Section.Compares comparison first next) :
    convert comparison.identityIso next = first :=
  section_eq_of_member (Map.equal_of_apply_eq fun site =>
    (comparison.identityIso_forward (next.member.apply site)).trans (agrees site))

theorem flattenPullback_member {old middle new : Presheaf.{0}}
    {type : Small old} (member : Section type) (outer : Map middle old) (inner : Map new middle) :
    convert (flattenPullback type outer inner).identityIso ((member.pull outer).pull inner) =
      member.pull (inner.thenMap outer) :=
  convertIdentityComparison (flattenPullback type outer inner) (flattenPullback_sections member outer inner)

private def outerPulls : {context : Presheaf.{0}} → {type : Small context} → Derivation context type → Nat
  | _, _, .pull prior _ => outerPulls prior + 1
  | _, _, _ => 0

theorem nestedCutReading_ne {old middle new : Presheaf.{0}} {type : Small old}
    (form : Derivation old type) (member : Section type) (outer : Map middle old) (inner : Map new middle) :
    (⟨_, (member.pull outer).pull inner, .pull (.pull form outer) inner⟩ : InferredMember new) ≠
      ⟨_, member.pull (inner.thenMap outer), .pull form (inner.thenMap outer)⟩ := by
  intro same
  have count := congrArg (fun read : InferredMember new => outerPulls read.formation) same
  change outerPulls form + 1 + 1 = outerPulls form + 1 at count
  omega

section Frames

variable {first : SubstitutionContext}
variable {last : Presheaf.{0}} (target : Telescope last count) (decls : VariableDeclarations target)
variable {replacement : LexicalSubstitution first.m first.target.dimensionCount count target.dimensionCount}
variable (geometry : LexicalSubstitution.Geometry first.target target replacement)

/-- Actual compilation of successive cuts and of a single composed
cut. Both are cut-free and retain the source rule tree. Each output
reads at its literal formation; the two members compare through the
canonical map between the two pullback families. -/
theorem compileCutFrames {host : Host} {written : CutSource first.source first.sourceDecls}
    {reading : SurfaceReading first.source} (checked : CutSource.Derives host written reading) :
    ∃ staged direct : ParameterSurface target,
      CutSource.compile host (.cut (first.next target decls geometry) (.cut first written)) = some staged ∧
      CutSource.compile host (.cut (first.thenDo target decls geometry) written) = some direct ∧
      staged.CutFreeSyntax ∧ direct.CutFreeSyntax ∧
      staged.ruleTree = reading.term.ruleTree ∧ direct.ruleTree = reading.term.ruleTree ∧
      (∀ receiver,
        staged.infer receiver = some
          ⟨_, (reading.member.pull first.geometry.map).pull geometry.map,
            .pull (.pull reading.formation first.geometry.map) geometry.map⟩ ∧
        direct.infer receiver = some
          ⟨_, reading.member.pull (geometry.map.thenMap first.geometry.map),
            .pull reading.formation (geometry.map.thenMap first.geometry.map)⟩) ∧
      Section.Compares (flattenPullback reading.type first.geometry.map geometry.map)
        (reading.member.pull (geometry.map.thenMap first.geometry.map))
        ((reading.member.pull first.geometry.map).pull geometry.map) := by
  let mid := reading.pull first.target first.geometry.map
  let after := first.next target decls geometry
  have firstRule : CutSource.Derives host (.cut first written) mid := .cut checked
  obtain ⟨staged, compiledStaged, freeStaged, readsStaged, treeStaged⟩ :=
    CutSource.compile_cut_exact (ctx := after) firstRule
  obtain ⟨direct, compiledDirect, freeDirect, readsDirect, treeDirect⟩ :=
    CutSource.compile_cut_exact (ctx := first.thenDo target decls geometry) checked
  refine ⟨staged, direct, compiledStaged, compiledDirect, freeStaged, freeDirect,
    treeStaged.trans (reading.pull_tree first.target first.geometry.map), treeDirect, ?_,
    flattenPullback_sections reading.member first.geometry.map geometry.map⟩
  intro receiver
  refine ⟨(readsStaged receiver).trans (congrArg some ?_), readsDirect receiver⟩
  exact congrArg (fun form => InferredMember.mk _ ((reading.member.pull first.geometry.map).pull geometry.map)
    (.pull form geometry.map)) (reading.term.pull_formation first.target first.geometry.map)

/-- Compose two independently rechecked Direct formation or universe
code expressions, retaining precisely the second checker result. -/
def Rechecked.thenReplay {middleHost finalHost : Host} {kind : Kind}
    {written : Expr kind first.n first.source.dimensionCount} {original : kind.Result first.old}
    (middle : Rechecked middleHost first written original)
    (final : Rechecked finalHost (first.next target decls geometry) (written.subst first.written) middle.result) :
    Rechecked finalHost (first.thenDo target decls geometry) written original := by
  refine ⟨final.result, ?_, substitutionComparisonThen middle.compares final.compares⟩
  change Forms finalHost target decls (written.subst (first.written.thenDo replacement)) final.result
  rw [← Expr.subst_compose]
  exact final.forms

theorem Rechecked.thenReplay_accepts {middleHost finalHost : Host} {kind : Kind}
    {written : Expr kind first.n first.source.dimensionCount} {original : kind.Result first.old}
    (middle : Rechecked middleHost first written original)
    (final : Rechecked finalHost (first.next target decls geometry) (written.subst first.written) middle.result) :
    infer finalHost target decls (written.subst (first.written.thenDo replacement)) = some final.result :=
  (Rechecked.thenReplay target decls geometry middle final).accepts

private def changeComparedTypes {old new : Presheaf.{0}} {change : Map new old}
    {first first' : Small old} {next next' : Small new}
    (before : first = first') (after : next = next') (comparison : Comparison next first change) :
    Comparison next' first' change :=
  cast (congrArg (fun type : Small new => Comparison type first' change) after)
    (cast (congrArg (fun type : Small old => Comparison next type change) before) comparison)

private theorem changeComparedTypes_then {old middle new : Presheaf.{0}}
    {first : Map middle old} {next : Map new middle}
    {a a' : Small old} {b b' : Small middle} {c c' : Small new}
    (sourceEq : a = a') (middleEq : b = b') (lastEq : c = c')
    (before : Comparison b a first) (after : Comparison c b next) :
    changeComparedTypes sourceEq lastEq (substitutionComparisonThen before after) =
      substitutionComparisonThen (changeComparedTypes sourceEq middleEq before)
        (changeComparedTypes middleEq lastEq after) := by
  subst a'
  subst b'
  subst c'
  rfl

/-- Transport through the decoding equalities commutes with composing
comparisons. This includes both the Cartesian lift and Kan data. -/
theorem compareDecoding_then {old middle new : Presheaf.{0}}
    (outer : Map middle old) (inner : Map new middle)
    (source : Reading old) (center : Reading middle) (last : Reading new)
    (before : Comparison center.formed.expected.type source.formed.expected.type outer)
    (after : Comparison last.formed.expected.type center.formed.expected.type inner) :
    compareDecoding (inner.thenMap outer) source last (substitutionComparisonThen before after) =
      substitutionComparisonThen (compareDecoding outer source center before) (compareDecoding inner center last after) :=
  changeComparedTypes_then source.decodes.symm center.decodes.symm last.decodes.symm before after

section Ascription

variable {middleHost finalHost : Host} {bodyCode : first.SourceTerm}

/-- Two independently rechecked type ascriptions give the actual body
of the composed written substitution at its final checked formation. -/
theorem composedTypeAscription_accepts
    {written : Expr .formation first.n first.source.dimensionCount} {original : Lexical.TypeReading first.old}
    (middle : Rechecked middleHost first written original)
    (final : Rechecked finalHost (first.next target decls geometry) (written.subst first.written) middle.result)
    {body : SurfaceAt target final.result.expected.form}
    (checked : Lexical.Checks finalHost.lexical target decls ((bodyCode.subst first.written).subst replacement)
      final.result body) :
    CutSource.eliminate finalHost (.ascribe (decls := decls) (written.subst (first.written.thenDo replacement))
      (bodyCode.subst (first.written.thenDo replacement))) = some (.ofDecorated body.term) := by
  have last := (Rechecked.thenReplay target decls geometry middle final).forms
  rw [← LexicalTerm.subst_compose]
  exact (CutSource.Derives.ascribe last checked).accepts

/-- The same composed rechecking for a code ascription returns its
literal decoded formation at the final independently checked body. -/
theorem composedCodeAscription_accepts
    {written : Expr .code first.n first.source.dimensionCount} {original : Reading first.old}
    (middle : Rechecked middleHost first written original)
    (final : Rechecked finalHost (first.next target decls geometry) (written.subst first.written) middle.result)
    {body : SurfaceAt target final.result.formed.expected.form}
    (checked : Lexical.Checks finalHost.lexical target decls ((bodyCode.subst first.written).subst replacement)
      final.result.formed body) :
    CutSource.eliminate finalHost (.ascribeCode (decls := decls) (written.subst (first.written.thenDo replacement))
      (bodyCode.subst (first.written.thenDo replacement))) =
      some (.ofDecorated (final.result.atDecodedFormation body).term) := by
  have last := (Rechecked.thenReplay target decls geometry middle final).forms
  rw [← LexicalTerm.subst_compose]
  exact (CutSource.Derives.ascribeCode last checked).accepts

end Ascription

namespace SurfaceAt

variable {oldType : Small first.old} {middleType : Small first.new} {finalType : Small last}
variable (oldForm : Derivation first.old oldType) {finalForm : Derivation last finalType}
variable (final : SurfaceAt target finalForm)
variable (before : Comparison middleType oldType first.geometry.map)
variable (after : Comparison finalType middleType geometry.map)

private def stagedComparison :
    Comparison finalType (oldType.reindex first.geometry.map) geometry.map :=
  (Comparison.canonical oldType first.geometry.map).compareAlong (substitutionComparisonThen before after)

/-- Use the final checked operand, with the composite comparison
factored through the first literal pullback, to restore the two
successive formation nodes. -/
def restoreAlongStages : SurfaceReading target :=
  restoreAlong (ctx := first.next target decls geometry) (.pull oldForm first.geometry.map) final
    (stagedComparison target geometry before after)

/-- Restore the same final operand at the literal composed pullback. -/
def restoreAlongComposite : SurfaceReading target :=
  restoreAlong (ctx := first.thenDo target decls geometry) oldForm final (substitutionComparisonThen before after)

/-- Both restorations of the same operand have exactly the same
projected member through the original family. The canonical
comparison identifies those members in the final context. -/
theorem restoreAlongThen_members :
    Section.Compares (flattenPullback oldType first.geometry.map geometry.map)
      (restoreAlongComposite target decls geometry oldForm final before after).member
      (restoreAlongStages target decls geometry oldForm final before after).member := by
  let overOriginal := Comparison.canonical oldType (geometry.map.thenMap first.geometry.map)
  let outer := Comparison.canonical oldType first.geometry.map
  let composite := substitutionComparisonThen before after
  let stage := stagedComparison target geometry before after
  let collapse := flattenPullback oldType first.geometry.map geometry.map
  intro d site
  let member := final.member.member.apply site
  let nested := (restoreAlongStages target decls geometry oldForm final before after).member
  let direct := (restoreAlongComposite target decls geometry oldForm final before after).member
  have projectsNested : (successiveProjection oldType first.geometry.map geometry.map).map.value.apply
      (nested.member.apply site) = composite.map.value.apply member :=
    (congrArg outer.map.value.apply (Fibrant.reindexIso_forward_project stage.map stage.lift stage.preserves member)).trans
      (Comparison.compareAlong_projects (change := geometry.map) outer composite member)
  have projectsDirect : overOriginal.map.value.apply (direct.member.apply site) = composite.map.value.apply member :=
    Fibrant.reindexIso_forward_project composite.map composite.lift composite.preserves member
  apply overOriginal.lift.ext
  · exact ((collapse.map.over (nested.member.apply site)).trans (nested.indexed site)).trans (direct.indexed site).symm
  · exact (Comparison.compareAlong_projects (change := Map.identityMap last) overOriginal
      (successiveProjection oldType first.geometry.map geometry.map) (nested.member.apply site)).trans
      (projectsNested.trans projectsDirect.symm)

theorem restoreAlongThen_ruleTree :
    (restoreAlongStages target decls geometry oldForm final before after).term.ruleTree = final.term.ruleTree ∧
      (restoreAlongComposite target decls geometry oldForm final before after).term.ruleTree = final.term.ruleTree :=
  ⟨rfl, rfl⟩

/-- With direct checking comparisons for the intermediate and final
operands, both readings agree with the independently compiled
successive and composed cuts at their respective actual formations. -/
theorem restoreAlongThen_exact {old : SurfaceAt first.source oldForm}
    {middleForm : Derivation first.new middleType} {middle : SurfaceAt first.target middleForm}
    (firstAgrees : Section.Compares before old.member middle.member)
    (nextAgrees : Section.Compares after middle.member final.member) :
    (restoreAlongStages target decls geometry oldForm final before after).inferredMember =
      ⟨_, (old.member.pull first.geometry.map).pull geometry.map, .pull (.pull oldForm first.geometry.map) geometry.map⟩ ∧
    (restoreAlongComposite target decls geometry oldForm final before after).inferredMember =
      ⟨_, old.member.pull (geometry.map.thenMap first.geometry.map), .pull oldForm (geometry.map.thenMap first.geometry.map)⟩ := by
  have composed : Section.Compares (substitutionComparisonThen before after) old.member final.member :=
    substitutionSectionThen (before := before) (after := after) firstAgrees nextAgrees
  have staged : Section.Compares (stagedComparison target geometry before after) (old.member.pull first.geometry.map)
      final.member :=
    Comparison.compareAlong_sections (change := geometry.map) (Comparison.canonical oldType first.geometry.map)
      (substitutionComparisonThen before after) (source := old.member) (middleSection := old.member.pull first.geometry.map)
      (newSection := final.member) (Section.recover_compares (Comparison.canonical oldType first.geometry.map) old.member)
      composed
  exact ⟨restoreAlong_exact (ctx := first.next target decls geometry) (old.pullChecked first.target first.geometry.map)
    final (stagedComparison target geometry before after) staged,
    restoreAlong_exact (ctx := first.thenDo target decls geometry) old final (substitutionComparisonThen before after) composed⟩

end SurfaceAt

end Frames

namespace CutFrameExample

open BoundSides (Dimension)
open PresheafNat (terminal fibrantNat)
open PathConfluenceObstruction (registry eqIso)
open Russell.UATransport (intervalEndpoint)

private abbrev root := Telescope.empty terminal
private abbrev middleScope := Telescope.dimension root
private abbrev source := Telescope.dimension (.term root fibrantNat)
private def negative : Dimension middleScope.dimensionCount := .literal ⟨0, by decide⟩ false

private def firstWritten : LexicalSubstitution 1 source.dimensionCount 0 middleScope.dimensionCount :=
  ⟨fun _ => .name 7, fun _ => negative⟩

private def firstGeometry : LexicalSubstitution.Geometry source middleScope firstWritten :=
  .ofMap (MixedSubstitution.pairDimension
    ⟨fun site => ⟨site.1, (7 : Nat)⟩, fun _ _ => rfl⟩ (DependentPaths.scopedPosition middleScope negative))
    (fun index => by
      change Fin 1 at index
      have sole : index = 0 := Subsingleton.elim _ _
      subst index
      rfl)

private def first : SubstitutionContext :=
  ⟨source, middleScope, firstWritten, firstGeometry, .default source, .default middleScope⟩

private def second := LexicalSubstitution.Geometry.singleDimension root .top

private abbrev lastDecls := VariableDeclarations.default root

private def declaration {context : Presheaf.{0}} : {count : Nat} → Telescope context count → Option (ExpectedType context)
  | 0, _ => none
  | _ + 1, scope => some ⟨variableType scope 0, (VariableDeclarations.default scope).variableForm 0⟩

private noncomputable def host : Host where
  lexical :=
    { conversions := registry
      typeName scope _ := declaration scope
      termName _ _ := none
      pathHead _ := none
      pathBoundary _ := none
      glueBoundary _ := none
      kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension := fun {_context} {_count} _ {_part} {_base} _ _ => none

private def zero : Fin first.n := ⟨0, by decide⟩

private def written : CutSource first.source first.sourceDecls :=
  .ascribe (.name 0) (.variable zero)

private def variableRead := first.sourceDecls.readVariable zero

private def goal : Lexical.TypeReading first.old :=
  ⟨⟨variableRead.type, first.sourceDecls.variableForm zero⟩, none⟩

private def body : SurfaceAt first.source goal.expected.form :=
  ⟨_, .convert goal.expected.form (eqIso rfl) variableRead.term, rfl⟩

private theorem writtenChecks : CutSource.Derives host written (.ofDecorated body.term) := by
  refine .ascribe (formed := goal) (body := body) (.typeName rfl) ?_
  apply Lexical.Checks.convert (Lexical.Synthesizes.variable first.sourceDecls zero)
  classical
  change (if same : variableRead.type = variableRead.type then some (eqIso same) else none) = some (eqIso rfl)
  rw [dite_eq_left rfl]

/-- The two substitutions first send the open variable to 7 and
reverse the interval, then select the upper vertex of the remaining
interval. Their composite reaches the lower original vertex. -/
theorem signedFrameCoordinate :
    (first.thenDo root lastDecls second).geometry.map.apply (d := 0) () =
      (⟨(), (7 : Nat)⟩, intervalEndpoint false) := by
  refine Prod.ext ?_ ?_
  · rfl
  · change DependentPaths.coordinate (negative.subst (middleScope.dimensionSub ((), intervalEndpoint true))) =
      intervalEndpoint false
    apply Quot.sound
    intro index valuation
    rfl

/-- A genuinely contextual variable is cut twice in the written
compiler. Both exact readbacks choose 7, and the canonical
comparison agrees on their whole dependent sections. -/
theorem signedCutReadbacks :
    let reading := SurfaceReading.ofDecorated body.term
    let stagedMember := (reading.member.pull first.geometry.map).pull second.map
    let directMember := reading.member.pull (second.map.thenMap first.geometry.map)
    ∃ staged direct : ParameterSurface root,
      CutSource.compile host (.cut (first.next root lastDecls second) (.cut first written)) = some staged ∧
      CutSource.compile host (.cut (first.thenDo root lastDecls second) written) = some direct ∧
      staged.CutFreeSyntax ∧ direct.CutFreeSyntax ∧
      (∀ receiver,
        staged.infer receiver = some
          ⟨_, stagedMember, .pull (.pull reading.formation first.geometry.map) second.map⟩ ∧
        direct.infer receiver = some
          ⟨_, directMember, .pull reading.formation (second.map.thenMap first.geometry.map)⟩) ∧
      Section.Compares (flattenPullback reading.type first.geometry.map second.map) directMember stagedMember ∧
      (stagedMember.member.apply (d := 0) ()).2 = (7 : Nat) ∧
      (directMember.member.apply (d := 0) ()).2 = (7 : Nat) := by
  obtain ⟨staged, direct, compiledStaged, compiledDirect, stagedFree, directFree, _, _, exactReading, agree⟩ :=
    compileCutFrames root lastDecls second writtenChecks
  exact ⟨staged, direct, compiledStaged, compiledDirect, stagedFree, directFree, exactReading, agree, rfl, rfl⟩

end CutFrameExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct
