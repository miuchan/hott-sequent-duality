import CubicalLexicalDirectDisjointPeaks
import CubicalLexicalDirectRankedConversion
import CubicalLexicalDirectFormationRank

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath ReductionJoin)

/-- Expose the written type and code operands of the actual source
grammar, without changing the cut index, variable assignments, native
formation data, or the ordered wall scopes. -/
def mapAnnotations (change : {kind : Kind} → {n d : Nat} → Expr kind n d → Expr kind n d) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
      {decls : VariableDeclarations scope} → CutSource scope decls → CutSource scope decls
  | _, _, _, _, .ascribe type term => .ascribe (change type) term
  | _, _, _, _, .ascribeCode code term => .ascribeCode (change code) term
  | _, _, _, _, .ascribeBuilt type child => .ascribeBuilt (change type) (mapAnnotations change child)
  | _, _, _, _, .ascribeBuiltCode code child => .ascribeBuiltCode (change code) (mapAnnotations change child)
  | _, _, _, _, .name label => .name label
  | _, _, _, _, .variable index => .variable index
  | _, _, _, _, .cut ctx child => .cut ctx (mapAnnotations change child)
  | _, _, _, _, .lambda head body => .lambda head (mapAnnotations change body)
  | _, _, _, _, .apply fn arg => .apply (mapAnnotations change fn) (mapAnnotations change arg)
  | _, _, _, _, .pair head tail left right => .pair head tail (mapAnnotations change left) (mapAnnotations change right)
  | _, _, _, _, .first child => .first (mapAnnotations change child)
  | _, _, _, _, .second child => .second (mapAnnotations change child)
  | _, _, _, _, .pathAbstract body => .pathAbstract (mapAnnotations change body)
  | _, _, _, _, .pathAt family lower upper body =>
    .pathAt (change family) (mapAnnotations change lower) (mapAnnotations change upper) (mapAnnotations change body)
  | _, _, _, _, .pathApply child position => .pathApply (mapAnnotations change child) position
  | _, _, _, _, .glue formed base part => .glue formed (mapAnnotations change base) (mapAnnotations change part)
  | _, _, _, _, .unglue child => .unglue (mapAnnotations change child)
  | _, _, _, _, .compose family cap guards walls =>
    .compose (change family) (mapAnnotations change cap) guards (fun i => mapAnnotations change (walls i))

def normalizeAnnotations {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
    (written : CutSource scope decls) : CutSource scope decls :=
  mapAnnotations UniverseReduction.normalize written

def annotationWeight : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Nat
  | _, _, _, _, .ascribe type _ => type.weight
  | _, _, _, _, .ascribeCode code _ => code.weight
  | _, _, _, _, .ascribeBuilt type child => type.weight + annotationWeight child
  | _, _, _, _, .ascribeBuiltCode code child => code.weight + annotationWeight child
  | _, _, _, _, .name _ | _, _, _, _, .variable _ => 0
  | _, _, _, _, .cut _ child | _, _, _, _, .lambda _ child | _, _, _, _, .first child | _, _, _, _, .second child
  | _, _, _, _, .pathAbstract child | _, _, _, _, .pathApply child _ | _, _, _, _, .unglue child => annotationWeight child
  | _, _, _, _, .apply left right | _, _, _, _, .pair _ _ left right | _, _, _, _, .glue _ left right =>
    annotationWeight left + annotationWeight right
  | _, _, _, _, .pathAt family lower upper body =>
    family.weight + annotationWeight lower + annotationWeight upper + annotationWeight body
  | _, _, _, _, .compose family cap _ walls => family.weight + annotationWeight cap + wallWeight (fun i => annotationWeight (walls i))

/-- The primitive quotation equations are the actual contextual
universe rules. They act in the written annotation position, without
querying or modifying a host. -/
inductive AnnotationRoot : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → CutSource scope decls → Prop
  | ascribe {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
      {first next : Expr .formation count scope.dimensionCount} (term : LexicalTerm count scope.dimensionCount) :
      UniverseReduction.Step first next → AnnotationRoot (decls := decls) (.ascribe first term) (.ascribe next term)
  | ascribeCode {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
      {first next : Expr .code count scope.dimensionCount} (term : LexicalTerm count scope.dimensionCount) :
      UniverseReduction.Step first next → AnnotationRoot (decls := decls) (.ascribeCode first term) (.ascribeCode next term)
  | ascribeBuilt {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
      {first next : Expr .formation count scope.dimensionCount} (child : CutSource scope decls) :
      UniverseReduction.Step first next → AnnotationRoot (.ascribeBuilt first child) (.ascribeBuilt next child)
  | ascribeBuiltCode {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
      {first next : Expr .code count scope.dimensionCount} (child : CutSource scope decls) :
      UniverseReduction.Step first next → AnnotationRoot (.ascribeBuiltCode first child) (.ascribeBuiltCode next child)
  | pathAt {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
      {first next : Expr .formation count (scope.dimensionCount + 1)}
      (lower upper : CutSource scope decls) (body : CutSource scope.dimension decls.dimensionExtension) :
      UniverseReduction.Step first next → AnnotationRoot (.pathAt first lower upper body) (.pathAt next lower upper body)
  | compose {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
      {first next : Expr .formation count (scope.dimensionCount + 1)}
      (cap : CutSource scope decls) (guards : Fin arity → WrittenFace scope) (walls : ∀ i, WallSource (decls := decls) guards i) :
      UniverseReduction.Step first next → AnnotationRoot (.compose first cap guards walls) (.compose next cap guards walls)

def annotationRules : RootRelation := ⟨AnnotationRoot⟩

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}

abbrev AnnotationSteps (first next : CutSource scope decls) := ContextSteps annotationRules first next

theorem AnnotationRoot.decreases {first next : CutSource scope decls} (step : AnnotationRoot first next) :
    next.annotationWeight < first.annotationWeight := by
  cases step with
  | ascribe _ inner | ascribeCode _ inner | ascribeBuilt _ inner | ascribeBuiltCode _ inner
  | pathAt _ _ _ inner | compose _ _ _ inner =>
    have less := inner.decreases
    simp only [annotationWeight]
    omega

theorem ContextStep.annotation_decreases {first next : CutSource scope decls} (move : ContextStep annotationRules first next) :
    next.annotationWeight < first.annotationWeight := by
  induction move with
  | root chosen => exact (show AnnotationRoot _ _ from chosen).decreases
  | composeWall family cap guards i _ others ih =>
    have tableDecreases := wallWeight_lt_at i ih (fun j different => congrArg annotationWeight (others j different))
    simp only [annotationWeight]
    omega
  | _ => simp only [annotationWeight] <;> omega

theorem annotation_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls => ContextStep annotationRules first next) :=
  Subrelation.wf (fun step => step.annotation_decreases) (measure annotationWeight).wf

private theorem liftAnnotation {kind : Kind} {n d : Nat}
    (form : Expr kind n d) (plug : Expr kind n d → CutSource scope decls)
    (moves : ∀ {first next}, UniverseReduction.Step first next → AnnotationRoot (plug first) (plug next)) :
    AnnotationSteps (plug form) (plug (UniverseReduction.normalize form)) :=
  (UniverseReduction.normalize_reaches form).lift plug (fun inner => .single (.root (moves inner)))

/-- The normalizer performs those same written contractions at every
annotation, including the family and each dependent wall of a Kan
node. The certificate is a finite source reduction sequence. -/
theorem normalizeAnnotations_reaches (written : CutSource scope decls) :
    AnnotationSteps written written.normalizeAnnotations := by
  induction written with
  | ascribe type term => exact liftAnnotation type (fun form => .ascribe form term) (AnnotationRoot.ascribe term)
  | ascribeCode code term => exact liftAnnotation code (fun form => .ascribeCode form term) (AnnotationRoot.ascribeCode term)
  | name label => exact .refl _
  | «variable» index => exact .refl _
  | ascribeBuilt type child ih =>
    exact (ih.lift (CutSource.ascribeBuilt type) (fun step => .single (.ascribeBuilt type step))).trans
      (liftAnnotation type (fun form => .ascribeBuilt form child.normalizeAnnotations) (AnnotationRoot.ascribeBuilt _))
  | ascribeBuiltCode code child ih =>
    exact (ih.lift (CutSource.ascribeBuiltCode code) (fun step => .single (.ascribeBuiltCode code step))).trans
      (liftAnnotation code (fun form => .ascribeBuiltCode form child.normalizeAnnotations) (AnnotationRoot.ascribeBuiltCode _))
  | cut ctx _ ih => exact ih.lift (CutSource.cut ctx) (fun step => .single (.cut ctx step))
  | lambda head _ ih => exact ih.lift (CutSource.lambda head) (fun step => .single (.lambda head step))
  | apply fn arg left right =>
    exact (left.lift (fun term => CutSource.apply term arg) (fun step => .single (.applyFn arg step))).trans
      (right.lift (CutSource.apply fn.normalizeAnnotations) (fun step => .single (.applyArg _ step)))
  | pair head tail lhs rhs left right =>
    exact (left.lift (fun term => CutSource.pair head tail term rhs) (fun step => .single (.pairLeft head tail rhs step))).trans
      (right.lift (CutSource.pair head tail lhs.normalizeAnnotations) (fun step => .single (.pairRight head tail _ step)))
  | first _ ih => exact ih.lift CutSource.first (fun step => .single (.first step))
  | second _ ih => exact ih.lift CutSource.second (fun step => .single (.second step))
  | pathAbstract _ ih => exact ih.lift CutSource.pathAbstract (fun step => .single (.pathAbstract step))
  | pathAt family lo hi body left right line =>
    exact (left.lift (fun term => CutSource.pathAt family term hi body) (fun step => .single (.pathLower family hi body step))).trans
      ((right.lift (fun term => CutSource.pathAt family lo.normalizeAnnotations term body)
        (fun step => .single (.pathUpper family _ body step))).trans
        ((line.lift (CutSource.pathAt family lo.normalizeAnnotations hi.normalizeAnnotations)
          (fun step => .single (.pathBody family _ _ step))).trans
          (liftAnnotation family (fun type => .pathAt type lo.normalizeAnnotations hi.normalizeAnnotations body.normalizeAnnotations)
            (AnnotationRoot.pathAt _ _ _))))
  | pathApply _ position ih =>
    exact ih.lift (fun term => CutSource.pathApply term position) (fun step => .single (.pathApply position step))
  | glue formed base part left right =>
    exact (left.lift (fun term => CutSource.glue formed term part) (fun step => .single (.glueBase formed part step))).trans
      (right.lift (CutSource.glue formed base.normalizeAnnotations) (fun step => .single (.gluePart formed _ step)))
  | unglue _ ih => exact ih.lift CutSource.unglue (fun step => .single (.unglue step))
  | compose family cap guards walls capIH wallIH =>
    exact (capIH.lift (fun term => CutSource.compose family term guards walls)
      (fun step => .single (.composeCap family guards walls step))).trans
      ((ContextSteps.compose_walls (guards := guards) (walls := walls) (family := family) cap.normalizeAnnotations _ wallIH).trans
        (liftAnnotation family (fun type => .compose type cap.normalizeAnnotations guards (fun i => (walls i).normalizeAnnotations))
          (AnnotationRoot.compose _ guards _)))

theorem ContextStep.normalizeAnnotations_eq {first next : CutSource scope decls}
    (move : ContextStep annotationRules first next) : first.normalizeAnnotations = next.normalizeAnnotations := by
  induction move with
  | root chosen =>
    show (normalizeAnnotations _) = (normalizeAnnotations _)
    cases (show AnnotationRoot _ _ from chosen) with
    | ascribe _ inner | ascribeCode _ inner | ascribeBuilt _ inner | ascribeBuiltCode _ inner
    | pathAt _ _ _ inner | compose _ _ _ inner =>
      simp only [normalizeAnnotations, mapAnnotations, inner.normalize_eq]
  | @composeWall _ _ _ _ _ family cap guards before after index _ others ih =>
    have rows : (fun i => normalizeAnnotations (before i)) = (fun i => normalizeAnnotations (after i)) := by
      funext i
      by_cases selected : i = index
      · subst i
        exact ih
      · exact congrArg normalizeAnnotations (others i selected)
    simp only [normalizeAnnotations, mapAnnotations] at rows ⊢
    rw [rows]
  | _ => simp_all only [normalizeAnnotations, mapAnnotations]

theorem normalizeAnnotations_idempotent (written : CutSource scope decls) :
    written.normalizeAnnotations.normalizeAnnotations = written.normalizeAnnotations := by
  induction written <;>
    simp_all [normalizeAnnotations, mapAnnotations, UniverseReduction.normalize_idempotent]

private theorem AnnotationSteps.weight_nonincreasing {first next : CutSource scope decls} (steps : AnnotationSteps first next) :
    next.annotationWeight ≤ first.annotationWeight := by
  induction steps with
  | refl => exact Nat.le_refl _
  | more move _ ih => exact Nat.le_trans ih (Nat.le_of_lt move.annotation_decreases)

theorem normalizeAnnotations_terminal (written : CutSource scope decls) :
    ∀ next, ¬ ContextStep annotationRules written.normalizeAnnotations next := by
  intro next change
  have reaches := normalizeAnnotations_reaches next
  have same := change.normalizeAnnotations_eq
  rw [normalizeAnnotations_idempotent] at same
  have less := change.annotation_decreases
  have stays := reaches.weight_nonincreasing
  rw [← same] at stays
  exact Nat.not_lt_of_ge stays less

theorem annotationConversion_iff {first next : CutSource scope decls} :
    SourceConversion annotationRules first next ↔ first.normalizeAnnotations = next.normalizeAnnotations := by
  constructor
  · intro converted
    induction converted with
    | refl => rfl
    | more move _ ih =>
      exact (move.elim ContextStep.normalizeAnnotations_eq (fun opposite => opposite.normalizeAnnotations_eq.symm)).trans ih
  · intro same
    have firstPath : SourceConversion annotationRules first first.normalizeAnnotations :=
      (normalizeAnnotations_reaches first).lift id (fun edge => .single (.inl edge))
    have nextPath : SourceConversion annotationRules next next.normalizeAnnotations :=
      (normalizeAnnotations_reaches next).lift id (fun edge => .single (.inl edge))
    rw [same] at firstPath
    exact firstPath.trans nextPath.reverse

theorem annotation_confluent {source first next : CutSource scope decls} (left : AnnotationSteps source first)
    (right : AnnotationSteps source next) : ReductionJoin (ContextStep annotationRules) first next := by
  have toFirst : SourceConversion annotationRules source first := left.lift id (fun edge => .single (.inl edge))
  have toNext : SourceConversion annotationRules source next := right.lift id (fun edge => .single (.inl edge))
  have same := annotationConversion_iff.mp (toFirst.reverse.trans toNext)
  exact ⟨first.normalizeAnnotations, normalizeAnnotations_reaches first, by rw [same]; exact normalizeAnnotations_reaches next⟩

private def orderedWallKey : {n : Nat} → (Fin n → SyntaxKey.Tree) → SyntaxKey.Tree
  | 0, _ => .atom 0
  | _ + 1, rows => .fork (rows 0) (orderedWallKey (fun i => rows i.succ))

private theorem orderedWallKey_inj {n : Nat} {left right : Fin n → SyntaxKey.Tree}
    (same : orderedWallKey left = orderedWallKey right) : left = right := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    obtain ⟨first, rest⟩ := SyntaxKey.Tree.fork.inj same
    have tail := ih rest
    exact funext (fun i => Fin.cases first (congrFun tail) i)

/-- The key only records the written annotations. It descends to all
dependent operand positions in the fixed source frame. -/
def annotationTree : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → SyntaxKey.Tree
  | _, _, _, _, .ascribe type _ | _, _, _, _, .ascribeCode type _ =>
    .atom (SyntaxKey.exprNumber type)
  | _, _, _, _, .ascribeBuilt type child | _, _, _, _, .ascribeBuiltCode type child =>
    .fork (.atom (SyntaxKey.exprNumber type)) (annotationTree child)
  | _, _, _, _, .name _ | _, _, _, _, .variable _ => .atom 0
  | _, _, _, _, .cut _ child | _, _, _, _, .lambda _ child | _, _, _, _, .first child | _, _, _, _, .second child
  | _, _, _, _, .pathAbstract child | _, _, _, _, .pathApply child _ | _, _, _, _, .unglue child => annotationTree child
  | _, _, _, _, .apply left right | _, _, _, _, .pair _ _ left right | _, _, _, _, .glue _ left right =>
    .fork (annotationTree left) (annotationTree right)
  | _, _, _, _, .pathAt family lower upper body =>
    .fork (.atom (SyntaxKey.exprNumber family)) (.fork (.fork (annotationTree lower) (annotationTree upper)) (annotationTree body))
  | _, _, _, _, .compose family cap _ walls =>
    .fork (.atom (SyntaxKey.exprNumber family)) (.fork (annotationTree cap) (orderedWallKey (fun i => annotationTree (walls i))))

abbrev AnnotationMap := {kind : Kind} → {n d : Nat} → Expr kind n d → Expr kind n d

theorem mapAnnotations_map (first after : AnnotationMap) (written : CutSource scope decls) :
    mapAnnotations after (mapAnnotations first written) =
      mapAnnotations (fun term => after (first term)) written := by
  induction written <;> simp_all [mapAnnotations]

/-- With the same actual nonannotation data, equal keys recover all
written annotations and therefore the whole source term. -/
theorem mapAnnotations_tree_injective (first next : AnnotationMap) (written : CutSource scope decls)
    (same : annotationTree (mapAnnotations first written) = annotationTree (mapAnnotations next written)) :
    mapAnnotations first written = mapAnnotations next written := by
  induction written with
  | ascribe type term =>
    simp only [mapAnnotations, annotationTree, SyntaxKey.Tree.atom.injEq] at same
    simp only [mapAnnotations, SyntaxKey.exprNumber_inj same]
  | ascribeCode code term =>
    simp only [mapAnnotations, annotationTree, SyntaxKey.Tree.atom.injEq] at same
    simp only [mapAnnotations, SyntaxKey.exprNumber_inj same]
  | ascribeBuilt type _ ih | ascribeBuiltCode type _ ih =>
    simp only [mapAnnotations, annotationTree] at same
    obtain ⟨code, inside⟩ := SyntaxKey.Tree.fork.inj same
    have spelling : first type = next type := SyntaxKey.exprNumber_inj (SyntaxKey.Tree.atom.inj code)
    simp only [mapAnnotations, spelling, ih inside]
  | name _ | «variable» _ => rfl
  | cut _ _ ih | lambda _ _ ih | first _ ih | second _ ih
  | pathAbstract _ ih | pathApply _ _ ih | unglue _ ih =>
    simp only [mapAnnotations, ih same]
  | apply _ _ left right | pair _ _ _ _ left right | glue _ _ _ left right =>
    simp only [mapAnnotations, annotationTree] at same
    obtain ⟨firstEq, nextEq⟩ := SyntaxKey.Tree.fork.inj same
    simp only [mapAnnotations, left firstEq, right nextEq]
  | pathAt family _ _ _ lower upper body =>
    simp only [mapAnnotations, annotationTree] at same
    obtain ⟨key, terms⟩ := SyntaxKey.Tree.fork.inj same
    obtain ⟨ends, line⟩ := SyntaxKey.Tree.fork.inj terms
    obtain ⟨left, right⟩ := SyntaxKey.Tree.fork.inj ends
    have annotation : first family = next family := SyntaxKey.exprNumber_inj (SyntaxKey.Tree.atom.inj key)
    simp only [mapAnnotations, annotation, lower left, upper right, body line]
  | compose family cap guards walls capIH wallIH =>
    simp only [mapAnnotations, annotationTree] at same
    obtain ⟨key, terms⟩ := SyntaxKey.Tree.fork.inj same
    obtain ⟨base, rows⟩ := SyntaxKey.Tree.fork.inj terms
    have annotation : first family = next family := SyntaxKey.exprNumber_inj (SyntaxKey.Tree.atom.inj key)
    have ordered := orderedWallKey_inj rows
    have each : (fun i => mapAnnotations first (walls i)) = fun i => mapAnnotations next (walls i) :=
      funext (fun i => wallIH i (congrFun ordered i))
    simp only [mapAnnotations, annotation, capIH base, each]

/-- Compare two actual written versions built over a shared frame.
Opaque native formations and scoped maps are fixed by the frame,
so the Boolean needs only finite written syntax comparisons. -/
def checkAnnotationVersions (written : CutSource scope decls) (first next : AnnotationMap) : Bool :=
  decide ((annotationTree (normalizeAnnotations (mapAnnotations first written))).number =
    (annotationTree (normalizeAnnotations (mapAnnotations next written))).number)

theorem checkAnnotationVersions_iff (written : CutSource scope decls) (first next : AnnotationMap) :
    checkAnnotationVersions written first next = true ↔
      SourceConversion annotationRules (mapAnnotations first written) (mapAnnotations next written) := by
  rw [annotationConversion_iff]
  unfold checkAnnotationVersions
  rw [decide_eq_true_eq]
  constructor
  · intro same
    have keys := SyntaxKey.Tree.number_inj same
    simp only [normalizeAnnotations, mapAnnotations_map] at keys ⊢
    exact mapAnnotations_tree_injective _ _ written keys
  · exact congrArg (fun read => (annotationTree read).number)

/-- A receiver that accepts canonical written annotations literally
has a quotient-respecting front end for these syntactic equations. -/
def checkNormalizedAnnotations (host : Host) (written : CutSource scope decls) : Option (ParameterSurface scope) :=
  compile host written.normalizeAnnotations

theorem checkNormalizedAnnotations_congruent (host : Host) {first next : CutSource scope decls}
    (converted : SourceConversion annotationRules first next) :
    checkNormalizedAnnotations host first = checkNormalizedAnnotations host next :=
  congrArg (compile host) (annotationConversion_iff.mp converted)

/-- A checked comparison has a common annotation-terminal source
representative with an ordinary derivation. This rule refers only to
the generated reductions and the declarative checker judgment. -/
def CheckedAnnotationComparison (host : Host) (first next : CutSource scope decls) (result : SurfaceReading scope) : Prop :=
  ∃ common, AnnotationSteps first common ∧ AnnotationSteps next common ∧
    (∀ target, ¬ ContextStep annotationRules common target) ∧ Derives host common result

def checkTypedAnnotationVersions (host : Host) (written : CutSource scope decls) (first next : AnnotationMap) :
    Option (SurfaceReading scope) :=
  if checkAnnotationVersions written first next then eliminate host (mapAnnotations first written).normalizeAnnotations
  else none

private theorem AnnotationSteps.canonical_target {first next : CutSource scope decls}
    (path : AnnotationSteps first next) (terminal : ∀ target, ¬ ContextStep annotationRules next target) :
    first.normalizeAnnotations = next := by
  have same : SourceConversion annotationRules first next := path.lift id (fun edge => .single (.inl edge))
  exact (annotationConversion_iff.mp same).trans
    (ReductionPath.eq_of_normal terminal (normalizeAnnotations_reaches next)).symm

/-- The executable comparison reflects its independently presented
common-normal-form judgment, with the exact declarative result.
The ordinary host checker runs on the selected representative. -/
theorem checkTypedAnnotationVersions_iff (host : Host) (written : CutSource scope decls)
    (first next : AnnotationMap) {result : SurfaceReading scope} :
    checkTypedAnnotationVersions host written first next = some result ↔
      CheckedAnnotationComparison host (mapAnnotations first written) (mapAnnotations next written) result := by
  have normalEq :
      checkAnnotationVersions written first next = true ↔
        (mapAnnotations first written).normalizeAnnotations = (mapAnnotations next written).normalizeAnnotations :=
    (checkAnnotationVersions_iff written first next).trans annotationConversion_iff
  constructor
  · intro accepted
    by_cases same : checkAnnotationVersions written first next = true
    · have canonical := normalEq.mp same
      have reads : eliminate host (mapAnnotations first written).normalizeAnnotations = some result := by
        simpa only [checkTypedAnnotationVersions, same, ite_true] using accepted
      exact ⟨_, normalizeAnnotations_reaches _, canonical.symm ▸ normalizeAnnotations_reaches _,
        normalizeAnnotations_terminal _, eliminate_reflects host _ result reads⟩
    · simp [checkTypedAnnotationVersions, same] at accepted
  · rintro ⟨common, left, right, terminal, typed⟩
    have firstNormal := left.canonical_target terminal
    have nextNormal := right.canonical_target terminal
    have compare := normalEq.mpr (firstNormal.trans nextNormal.symm)
    simpa only [checkTypedAnnotationVersions, compare, ite_true, firstNormal] using typed.accepts

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
