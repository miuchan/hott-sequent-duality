import CubicalSignatureNativeTwoSpellingCech

namespace NatCubical.Glue.Sections.SignatureNativeCompiledBoundaryComparison

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause)
open SignatureNativePrefixCheckedBoundaryCech (FaceCheck patches lexicalBoundary lexical_reads native_observation)
open SignatureNativePrefixSignedCornerCharts (restrictScope restrictSite)
open SignatureNativePrefixResolutionDescent (Guard Cover)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativeLexicalCechDescent (CornerCover)
open SignatureLexicalChartReindex (observeMember member_name_of_observe)
open SignatureNativeTwoSpellingCech (Witness Spelling faceCheck literalCorner)

universe u v w

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {declared : RawTerm} (target : Target entry host site declared) (full : Guard scope.base)

/-- One independently compiled presentation of a fixed written guard. -/
structure Presentation (I : Type v) where
  clauses : I → Clause target motion
  cover : Cover full (fun i => (clauses i).face)
  recheck : ∀ i, FaceCheck (clauses i)
  corners : ∀ i j, CornerCover (patches clauses full cover recheck i) (patches clauses full cover recheck j)

namespace Presentation

variable {target full} {I : Type v} (system : Presentation (motion := motion) target full I)

abbrev patch (i : I) := patches system.clauses full system.cover system.recheck i

abbrev lexical := lexicalBoundary system.clauses full system.cover system.recheck system.corners

abbrev rule := SignatureNativePrefixCheckedBoundaryCech.rule system.clauses full system.cover system.recheck system.corners

end Presentation

variable {target full} {I : Type v} {J : Type w}
  (first : Presentation (motion := motion) target full I) (next : Presentation (motion := motion) target full J)

/-- Compare independently presented systems on their actual mixed
    Čech corners. Each corner carries an original checked common read. -/
abbrev Cross := ∀ i j, CornerCover (first.patch i) (next.patch j)

variable (cross : Cross first next)

include cross in
private theorem selected_observation (i : I) (j : J) {d : Nat} (name : scope.total.At d)
    (left : (first.clauses i).face.Holds (scope.parameters.apply name))
    (right : (next.clauses j).face.Holds (scope.parameters.apply name)) :
    (observeMember (first.clauses i).selected).apply name = (observeMember (next.clauses j).selected).apply name := by
  let a := first.patch i
  let b := next.patch j
  let leftName : a.scope.total.At d := ⟨name, left⟩
  let rightName : b.scope.total.At d := ⟨name, right⟩
  let common : (b.change.pullback a.change).At d := ⟨(leftName, rightName), Subtype.ext rfl⟩
  let witness := cross i j
  obtain ⟨k, reached, exactCorner⟩ := witness.covers common
  let replay := witness.replay k
  have leftReads : replay.left.apply reached = leftName := congrArg (fun point => point.val.1) exactCorner
  have rightReads : replay.right.apply reached = rightName := congrArg (fun point => point.val.2) exactCorner
  have checked := (congrArg (observeMember a.read.member).apply leftReads.symm).trans
    ((replay.observes reached).trans (congrArg (observeMember b.read.member).apply rightReads))
  exact (congrArg (fun map => map.apply leftName) (first.recheck i).original.observed).symm.trans
    (checked.trans (congrArg (fun map => map.apply rightName) (next.recheck j).original.observed))

include cross in
/-- The whole lexical name is independent of the original subdivisions
    once the reached cross-corner rechecks agree. -/
theorem lexical_observation : observeMember first.lexical = observeMember next.lexical := by
  apply Map.equal_of_apply_eq
  intro d point
  obtain ⟨i, left⟩ := (first.cover.visible (scope.parameters.apply point.val)).mp point.property
  obtain ⟨j, right⟩ := (next.cover.visible (scope.parameters.apply point.val)).mp point.property
  exact (lexical_reads first.clauses full first.cover first.recheck first.corners i point.val left).trans
    ((selected_observation first next cross i j point.val left right).trans
      (lexical_reads next.clauses full next.cover next.recheck next.corners j point.val right).symm)

include cross in
theorem lexical_name : first.lexical.term.name = next.lexical.term.name :=
  member_name_of_observe _ _ (lexical_observation first next cross)

include cross in
/-- Both actual native compiled boundaries land at the same declared
    result index, so the strict classifier detects their equality. -/
theorem native_boundary : first.rule.boundary = next.rule.boundary := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  apply (Russell.classifyLift (entry.family X)).ext
  · exact (congrArg (fun map => (map.map X).apply point) first.rule.describes).trans
      (congrArg (fun map => (map.map X).apply point) next.rule.describes).symm
  · have read := (native_observation first.clauses full first.cover first.recheck first.corners X).trans
      ((congrArg ((restrictSite site full).chart X).thenMap (lexical_observation first next cross)).trans
        (native_observation next.clauses full next.cover next.recheck next.corners X).symm)
    exact congrArg (fun map => map.apply point) read

private theorem compareRule
    {left right : Morphism (guardShape site.input site.parameter full) (total entry motion)}
    {leftTyped : left.thenMap (projection entry motion) = (guardInclusion site.input site.parameter full).thenMap target.index}
    {rightTyped : right.thenMap (projection entry motion) = (guardInclusion site.input site.parameter full).thenMap target.index}
    (same : left = right) :
    (⟨scope.base, site.input, site.parameter, full, target.index, left, leftTyped⟩ : Rule entry motion) =
      ⟨scope.base, site.input, site.parameter, full, target.index, right, rightTyped⟩ := by
  cases same
  rfl

include cross in
/-- Exact equality of the two independently compiled guarded rules,
    over the original input, face and result family. -/
theorem rule_eq : first.rule = next.rule := compareRule (native_boundary first next cross)

include cross in
theorem model_category_eq : SignatureNativePrefixGuardedEndpoints.category first.rule =
    SignatureNativePrefixGuardedEndpoints.category next.rule :=
  congrArg SignatureNativePrefixGuardedEndpoints.category (rule_eq first next cross)

section Computed

variable {nativeCode : Map scope.total russellUniverse.{u}} {one another : RawTerm}
  (normalize : ∀ face : Guard scope.base, Witness host scope nativeCode one another face)

/-- Presentations may independently choose a cover and an original
    spelling. The recheck operation supplies all actual corner charts. -/
def computed {A : Type v} (clauses : A → Clause target motion)
    (spelling : ∀ i, Spelling (first := one) (next := another) (clauses i).written)
    (cover : Cover full (fun i => (clauses i).face)) : Presentation (motion := motion) target full A where
  clauses := clauses
  cover := cover
  recheck := fun i => faceCheck normalize (clauses i) (spelling i)
  corners := fun i j => literalCorner normalize clauses spelling i j full cover

variable (leftClauses : I → Clause target motion) (rightClauses : J → Clause target motion)
  (leftSpelling : ∀ i, Spelling (first := one) (next := another) (leftClauses i).written)
  (rightSpelling : ∀ j, Spelling (first := one) (next := another) (rightClauses j).written)
  (leftCover : Cover full (fun i => (leftClauses i).face)) (rightCover : Cover full (fun j => (rightClauses j).face))

private def combined : Sum I J → Clause target motion := Sum.elim leftClauses rightClauses

include leftCover rightCover in

private theorem combined_cover : Cover full (fun tag => (combined leftClauses rightClauses tag).face) where
  visible point := by
    constructor
    · intro active
      obtain ⟨i, found⟩ := (leftCover.visible point).mp active
      exact ⟨.inl i, found⟩
    · rintro ⟨i | j, found⟩
      · exact (leftCover.visible point).mpr ⟨i, found⟩
      · exact (rightCover.visible point).mpr ⟨j, found⟩

/-- The existing literal intersection checker supplies the actual
    cross-presentation covers without assuming equality of either result. -/
def computed_cross : Cross (computed normalize leftClauses leftSpelling leftCover)
    (computed normalize rightClauses rightSpelling rightCover) := fun i j =>
  let combinedSpelling := fun tag => match tag with
    | .inl i => leftSpelling i
    | .inr j => rightSpelling j
  literalCorner normalize (combined leftClauses rightClauses) combinedSpelling (.inl i) (.inr j) full
    (combined_cover leftClauses rightClauses leftCover rightCover)

/-- The same computed normalization makes the actual guarded compiler
    insensitive to different checked spellings and external covers. -/
theorem computed_rule_eq :
    SignatureNativeTwoSpellingCech.compile normalize leftClauses leftSpelling full leftCover =
      SignatureNativeTwoSpellingCech.compile normalize rightClauses rightSpelling full rightCover :=
  rule_eq (computed normalize leftClauses leftSpelling leftCover) (computed normalize rightClauses rightSpelling rightCover)
    (computed_cross normalize leftClauses rightClauses leftSpelling rightSpelling leftCover rightCover)

end Computed
end
end NatCubical.Glue.Sections.SignatureNativeCompiledBoundaryComparison
