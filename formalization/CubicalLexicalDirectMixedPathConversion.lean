import CubicalLexicalDirectAnnotationConversion
import CubicalLexicalDirectPrincipalSelection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open Lexical (SubstitutionContext)
open SimpleFunctions (ReductionPath)
open SyntaxKey (Tree node exprTree termTree dimensionTree)

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- Use the actual checked computed-Path principal rule, alongside
the existing written quotation and decoding contractions. -/
inductive ComputedPathRoot (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | beta {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {body : CutSource scope.dimension decls.dimensionExtension}
      {read : SurfaceReading scope.dimension} (accepted : Derives host body read)
      (position : Dimension scope.dimensionCount) :
      ComputedPathRoot host (.pathApply (.pathAbstract body) position)
        (.cut (SubstitutionContext.singleDimension decls position) body)

theorem ComputedPathRoot.principal {first next : CutSource scope decls}
    (edge : ComputedPathRoot host first next) : PrincipalRoot host first next := by
  cases edge with
  | beta accepted position => exact .path accepted position

def computedPathAnnotationRules (host : Host) : RootRelation :=
  ⟨fun first next => ComputedPathRoot host first next ∨ AnnotationRoot first next⟩

private def writtenCoordinate (ctx : SubstitutionContext) : Tree :=
  if hasCoordinate : 0 < ctx.source.dimensionCount then
    dimensionTree (ctx.written.dimension ⟨0, hasCoordinate⟩)
  else .atom 0

private theorem writtenCoordinate_singleDimension (position : Dimension scope.dimensionCount) :
    writtenCoordinate (SubstitutionContext.singleDimension decls position) = dimensionTree position := by
  unfold writtenCoordinate
  split
  · rfl
  · rename_i contradicted
    exact (contradicted (Nat.zero_lt_succ scope.dimensionCount)).elim

private def appliedPathTree (head : Tree) (position : Tree) : Tree :=
  match head with
  | .fork (.atom 3) body => node 2 [position, body]
  | _ => .atom 0

/-- This observation retains only written data relevant to the spine
fragment. It is defined on the entire source grammar so the necessity
proof covers mixed zigzags with arbitrary intermediate terms. -/
def computedPathAnnotationKey : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} → CutSource scope decls → Tree
  | _, _, _, _, .ascribe written term => node 0 [exprTree (UniverseReduction.normalize written), termTree term]
  | _, _, _, _, .ascribeCode written term => node 1 [exprTree (UniverseReduction.normalize written), termTree term]
  | _, _, _, _, .pathApply child position => appliedPathTree (computedPathAnnotationKey child) (dimensionTree position)
  | _, _, _, _, .pathAbstract body => .fork (.atom 3) (computedPathAnnotationKey body)
  | _, _, _, _, .cut ctx child => node 2 [writtenCoordinate ctx, computedPathAnnotationKey child]
  | _, _, _, _, _ => .atom 0

theorem ContextStep.computedPathAnnotationKey_eq {first next : CutSource scope decls}
    (step : ContextStep (computedPathAnnotationRules host) first next) :
    first.computedPathAnnotationKey = next.computedPathAnnotationKey := by
  induction step
  case root move =>
    rcases move with beta | annotation
    · cases beta with
      | beta accepted position =>
        simp only [computedPathAnnotationKey, appliedPathTree, writtenCoordinate_singleDimension]
        rfl
    · cases annotation <;> simp only [computedPathAnnotationKey, UniverseReduction.Step.normalize_eq ‹UniverseReduction.Step _ _›]
  all_goals first | rfl | simp_all only [computedPathAnnotationKey]

theorem SourceConversion.computedPathAnnotationKey_eq {first next : CutSource scope decls}
    (converted : SourceConversion (computedPathAnnotationRules host) first next) :
    first.computedPathAnnotationKey = next.computedPathAnnotationKey := by
  induction converted with
  | refl => rfl
  | more edge _ ih =>
    exact (edge.elim ContextStep.computedPathAnnotationKey_eq
      (fun backward => backward.computedPathAnnotationKey_eq.symm)).trans ih

/-- The same written context is used by each signed application and
the corresponding explicit one-coordinate cut. -/
inductive ComputedPathSpine : {context : Presheaf.{0}} → {count : Nat} →
    (scope : Telescope context count) → VariableDeclarations scope → Type 1
  | typeLeaf {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (type : Expr .formation count scope.dimensionCount)
      (term : LexicalTerm count scope.dimensionCount) : ComputedPathSpine scope decls
  | codeLeaf {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (code : Expr .code count scope.dimensionCount)
      (term : LexicalTerm count scope.dimensionCount) : ComputedPathSpine scope decls
  | applyPath {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (position : Dimension scope.dimensionCount)
      (body : ComputedPathSpine scope.dimension decls.dimensionExtension) : ComputedPathSpine scope decls
  | cutAt {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (position : Dimension scope.dimensionCount)
      (body : ComputedPathSpine scope.dimension decls.dimensionExtension) : ComputedPathSpine scope decls

namespace ComputedPathSpine

def toSource : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → ComputedPathSpine scope decls → CutSource scope decls
  | _, _, _, _, .typeLeaf type term => .ascribe type term
  | _, _, _, _, .codeLeaf code term => .ascribeCode code term
  | _, _, _, _, .applyPath position body => .pathApply (.pathAbstract body.toSource) position
  | _, _, _, decls, .cutAt position body => .cut (SubstitutionContext.singleDimension decls position) body.toSource

def normal : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → ComputedPathSpine scope decls → ComputedPathSpine scope decls
  | _, _, _, _, .typeLeaf type term => .typeLeaf (UniverseReduction.normalize type) term
  | _, _, _, _, .codeLeaf code term => .codeLeaf (UniverseReduction.normalize code) term
  | _, _, _, _, .applyPath position body => .cutAt position body.normal
  | _, _, _, _, .cutAt position body => .cutAt position body.normal

def normalKey : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → ComputedPathSpine scope decls → Tree
  | _, _, _, _, .typeLeaf type term => node 0 [exprTree (UniverseReduction.normalize type), termTree term]
  | _, _, _, _, .codeLeaf code term => node 1 [exprTree (UniverseReduction.normalize code), termTree term]
  | _, _, _, _, .applyPath position body | _, _, _, _, .cutAt position body => node 2 [dimensionTree position, body.normalKey]

theorem normalKey_source (term : ComputedPathSpine scope decls) :
    term.toSource.computedPathAnnotationKey = term.normalKey := by
  induction term with
  | typeLeaf => rfl
  | codeLeaf => rfl
  | applyPath position body ih =>
    exact congrArg (fun key => node 2 [dimensionTree position, key]) ih
  | cutAt position body ih =>
    simp only [toSource, computedPathAnnotationKey, normalKey, writtenCoordinate_singleDimension]
    exact congrArg (fun key => node 2 [dimensionTree position, key]) ih

theorem normal_eq_of_key {first next : ComputedPathSpine scope decls}
    (same : first.normalKey = next.normalKey) : first.normal = next.normal := by
  induction first <;> cases next <;> simp [normalKey] at same <;> simp [normal]
  all_goals first | exact same | exact ⟨same.1, (by solve_by_elim [same.2])⟩

abbrev Steps (host : Host) (first next : CutSource scope decls) :=
  ContextSteps (computedPathAnnotationRules host) first next

def Terminal (host : Host) (term : CutSource scope decls) : Prop :=
  ∀ next, ¬ ContextStep (computedPathAnnotationRules host) term next

private theorem annotationType_path (written : Expr .formation count scope.dimensionCount)
    (term : LexicalTerm count scope.dimensionCount) :
    Steps host (.ascribe (decls := decls) written term) (.ascribe (UniverseReduction.normalize written) term) :=
  (UniverseReduction.normalize_reaches written).lift (fun type => CutSource.ascribe type term)
    (fun step => .single (.root (.inr (.ascribe term step))))

private theorem annotationCode_path (written : Expr .code count scope.dimensionCount)
    (term : LexicalTerm count scope.dimensionCount) :
    Steps host (.ascribeCode (decls := decls) written term)
      (.ascribeCode (UniverseReduction.normalize written) term) :=
  (UniverseReduction.normalize_reaches written).lift (fun code => CutSource.ascribeCode code term)
    (fun step => .single (.root (.inr (.ascribeCode term step))))

private theorem derives_cut_body {ctx : SubstitutionContext} {body : CutSource ctx.source ctx.sourceDecls}
    {result : SurfaceReading ctx.target} (accepted : Derives host (.cut ctx body) result) :
    ∃ reading, Derives host body reading := by
  have found := accepted.accepts
  rw [eliminate] at found
  obtain ⟨reading, original, _⟩ := Option.map_eq_some_iff.mp found
  exact ⟨reading, eliminate_reflects host body reading original⟩

private theorem terminal_cut {ctx : SubstitutionContext} {body : CutSource ctx.source ctx.sourceDecls}
    (ready : Terminal host body) : Terminal host (.cut ctx body) := by
  intro next step
  rcases step.cut_view with root | ⟨child, moved, _⟩
  · rcases root with beta | annotation
    · cases beta
    · cases annotation
  · exact ready child moved

/-- Normalize the written annotation before using any beta rule which
depends on its typing. The host only has to accept the resulting
normal term. -/
theorem normal_reaches (term : ComputedPathSpine scope decls) {reading : SurfaceReading scope}
    (accepted : Derives host term.normal.toSource reading) :
    Steps host term.toSource term.normal.toSource := by
  induction term with
  | typeLeaf written term => exact annotationType_path written term
  | codeLeaf written term => exact annotationCode_path written term
  | applyPath position body ih =>
    obtain ⟨_, bodyAt⟩ := derives_cut_body accepted
    have inner := ih bodyAt
    exact (inner.lift (fun term => CutSource.pathApply (.pathAbstract term) position)
      (fun step => .single (.pathApply position (.pathAbstract step)))).trans
        (.single (.root (.inl (.beta bodyAt position))))
  | cutAt position body ih =>
    obtain ⟨_, bodyAt⟩ := derives_cut_body accepted
    exact (ih bodyAt).lift (CutSource.cut (SubstitutionContext.singleDimension _ position))
      (fun step => .single (.cut _ step))

theorem normal_terminal (term : ComputedPathSpine scope decls) : Terminal host term.normal.toSource := by
  induction term with
  | typeLeaf written term =>
    intro next step
    cases step with
    | root move =>
      rcases move with beta | annotation
      · cases beta
      · cases annotation with
        | ascribe _ edge => exact (UniverseReduction.normalize_normal written) _ edge
  | codeLeaf written term =>
    intro next step
    cases step with
    | root move =>
      rcases move with beta | annotation
      · cases beta
      · cases annotation with
        | ascribeCode _ edge => exact (UniverseReduction.normalize_normal written) _ edge
  | applyPath position body ih | cutAt position body ih => exact terminal_cut ih

/-- An executable Boolean on written data. For checked inputs its
completeness theorem refers to the finite zig-zag generated by the
two original rule families on the whole written source syntax. -/
def checkConversion (first next : ComputedPathSpine scope decls) : Bool :=
  decide (first.normalKey.number = next.normalKey.number)

theorem checkConversion_necessary {first next : ComputedPathSpine scope decls}
    (converted : SourceConversion (computedPathAnnotationRules host) first.toSource next.toSource) :
    checkConversion first next = true := by
  apply decide_eq_true
  rw [← first.normalKey_source, ← next.normalKey_source, converted.computedPathAnnotationKey_eq]

theorem checkConversion_normal_eq {first next : ComputedPathSpine scope decls}
    (same : checkConversion first next = true) : first.normal = next.normal :=
  normal_eq_of_key (SyntaxKey.Tree.number_inj (of_decide_eq_true same))

theorem checkConversion_iff {first next : ComputedPathSpine scope decls} {reading : SurfaceReading scope}
    (accepted : Derives host first.normal.toSource reading) :
    checkConversion first next = true ↔
      SourceConversion (computedPathAnnotationRules host) first.toSource next.toSource := by
  refine ⟨fun equal => ?_, checkConversion_necessary⟩
  have same := checkConversion_normal_eq equal
  have fromFirst : SourceConversion (computedPathAnnotationRules host) first.toSource first.normal.toSource :=
    (first.normal_reaches accepted).lift id (fun step => .single (.inl step))
  have fromNext : SourceConversion (computedPathAnnotationRules host) next.toSource next.normal.toSource :=
    (next.normal_reaches (same ▸ accepted)).lift id (fun step => .single (.inl step))
  have aligned : SourceConversion (computedPathAnnotationRules host) first.normal.toSource next.toSource := by
    rw [congrArg toSource same]
    exact fromNext.reverse
  exact fromFirst.trans aligned

def Represented (source : CutSource scope decls) : Prop :=
  ∃ term : ComputedPathSpine scope decls, source = term.toSource

private theorem step_represented (term : ComputedPathSpine scope decls) {next : CutSource scope decls}
    (step : ContextStep (computedPathAnnotationRules host) term.toSource next) :
    Represented next := by
  induction term with
  | typeLeaf type raw =>
    cases step with
    | root choice =>
      rcases choice with beta | annotation
      · cases beta
      · cases annotation with
        | ascribe _ edge =>
          rename_i nextType
          exact ⟨.typeLeaf nextType raw, rfl⟩
  | codeLeaf code raw =>
    cases step with
    | root choice =>
      rcases choice with beta | annotation
      · cases beta
      · cases annotation with
        | ascribeCode _ edge =>
          rename_i nextCode
          exact ⟨.codeLeaf nextCode raw, rfl⟩
  | applyPath position body ih =>
    cases step with
    | root choice =>
      rcases choice with beta | annotation
      · cases beta
        exact ⟨.cutAt position body, rfl⟩
      · cases annotation
    | pathApply _ inner =>
      cases inner with
      | root choice =>
        rcases choice with beta | annotation
        · cases beta
        · cases annotation
      | pathAbstract child =>
        obtain ⟨next, rfl⟩ := ih child
        exact ⟨.applyPath position next, rfl⟩
  | cutAt position body ih =>
    rcases step.cut_view with root | ⟨_, child, rfl⟩
    · rcases root with beta | annotation
      · cases beta
      · cases annotation
    · obtain ⟨next, rfl⟩ := ih child
      exact ⟨.cutAt position next, rfl⟩

theorem Steps.represented {first next : CutSource scope decls} (path : Steps host first next)
    (start : Represented first) : Represented next := by
  induction path with
  | refl => exact start
  | more edge _ ih =>
    obtain ⟨term, rfl⟩ := start
    exact ih (step_represented term edge)

private theorem derives_computedPath_body {body : CutSource scope.dimension decls.dimensionExtension}
    {position : Dimension scope.dimensionCount} {reading : SurfaceReading scope}
    (accepted : Derives host (.pathApply (.pathAbstract body) position) reading) :
    ∃ result, Derives host body result := by
  have found := accepted.accepts
  rw [eliminate] at found
  change (eliminate host (.pathAbstract body)).bind (fun path => path.pathApplyScoped position) = some reading at found
  obtain ⟨path, own, _⟩ := Option.bind_eq_some_iff.mp found
  rw [eliminate] at own
  obtain ⟨read, checked, _⟩ := Option.map_eq_some_iff.mp own
  exact ⟨read, eliminate_reflects host body read checked⟩

private theorem eq_normal_of_terminal (term : ComputedPathSpine scope decls) {reading : SurfaceReading scope}
    (terminal : Terminal host term.toSource) (accepted : Derives host term.toSource reading) :
    term = term.normal := by
  induction term with
  | typeLeaf type term =>
    have normal : UniverseReduction.Normal type :=
      fun target edge => terminal (.ascribe target term) (.root (.inr (.ascribe term edge)))
    simp only [ComputedPathSpine.normal, UniverseReduction.normalize_fixed normal]
  | codeLeaf code term =>
    have normal : UniverseReduction.Normal code :=
      fun target edge => terminal (.ascribeCode target term) (.root (.inr (.ascribeCode term edge)))
    simp only [ComputedPathSpine.normal, UniverseReduction.normalize_fixed normal]
  | applyPath position body _ =>
    obtain ⟨_, bodyAt⟩ := derives_computedPath_body accepted
    exact (terminal _ (.root (.inl (.beta bodyAt position)))).elim
  | cutAt position body ih =>
    obtain ⟨_, bodyAt⟩ := derives_cut_body accepted
    have terminalBody : Terminal host body.toSource :=
      fun next step => terminal _ (.cut (SubstitutionContext.singleDimension _ position) step)
    exact congrArg (ComputedPathSpine.cutAt position) (ih terminalBody bodyAt)

/-- The independent typed comparison has a common actual terminal
reduct with an ordinary checking derivation. -/
def CheckedCommonResult (host : Host) (first next : ComputedPathSpine scope decls) (reading : SurfaceReading scope) : Prop :=
  ∃ common, Steps host first.toSource common ∧ Steps host next.toSource common ∧
    Terminal host common ∧ Derives host common reading

def checkTypedConversion (host : Host) (first next : ComputedPathSpine scope decls) : Option (SurfaceReading scope) :=
  if checkConversion first next then eliminate host first.normal.toSource else none

/-- The algorithm compares finite written keys and checks one common
normal term. Earlier presentations may be rejected by the host. -/
theorem checkTypedConversion_iff (host : Host) (first next : ComputedPathSpine scope decls)
    {reading : SurfaceReading scope} :
    checkTypedConversion host first next = some reading ↔ CheckedCommonResult host first next reading := by
  constructor
  · intro checked
    by_cases same : checkConversion first next = true
    · have reads : eliminate host first.normal.toSource = some reading := by
        simpa only [checkTypedConversion, same, ite_true] using checked
      have accepted := eliminate_reflects host first.normal.toSource reading reads
      have alike := checkConversion_normal_eq same
      exact ⟨first.normal.toSource, first.normal_reaches accepted, (congrArg toSource alike).symm ▸
        (next.normal_reaches (congrArg toSource alike ▸ accepted)), first.normal_terminal, accepted⟩
    · simp [checkTypedConversion, same] at checked
  · rintro ⟨common, fromFirst, fromNext, terminal, accepted⟩
    obtain ⟨commonRaw, rfl⟩ := fromFirst.represented ⟨first, rfl⟩
    have convertsFirst : SourceConversion (computedPathAnnotationRules host) first.toSource commonRaw.toSource :=
      fromFirst.lift id (fun step => .single (.inl step))
    have convertsNext : SourceConversion (computedPathAnnotationRules host) next.toSource commonRaw.toSource :=
      fromNext.lift id (fun step => .single (.inl step))
    have same := checkConversion_necessary (convertsFirst.trans convertsNext.reverse)
    have canonical := (checkConversion_normal_eq (checkConversion_necessary convertsFirst)).trans
      (eq_normal_of_terminal commonRaw terminal accepted).symm
    rw [checkTypedConversion, ite_eq_left same, canonical]
    exact accepted.accepts

end ComputedPathSpine

namespace MixedPathExample

open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)
open PathConfluenceObstruction (registry eqIso)
open ComputedPathSpine (CheckedCommonResult checkConversion checkTypedConversion)

private def natForm (context : Presheaf.{0}) : ExpectedType context :=
  let map : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩
  ⟨fibrantNat.reindex map, .pull (.given fibrantNat) map⟩

private def numeral (scope : Telescope context count) : SurfaceReading scope :=
  let value : Section (natForm context).type :=
    ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (natForm context).form value)

private noncomputable def fixtureHost : Host where
  lexical := {
    conversions := registry
    typeName {context} {_} _ label := if label = 0 then some (natForm context) else none
    termName scope label := if label = 7 then some (numeral scope) else none
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private abbrev axis := Telescope.dimension (Telescope.empty terminal)
private def declarations := VariableDeclarations.default axis
private def negative : Dimension axis.dimensionCount := .literal ⟨0, by decide⟩ false
private def positive : Dimension axis.dimensionCount := .literal ⟨0, by decide⟩ true
private def expanded : Expr .formation 0 axis.dimension.dimensionCount := .decode (.quote (.name 0))
private def expandedLeaf : ComputedPathSpine axis.dimension declarations.dimensionExtension :=
  .typeLeaf expanded (.name 7)
private def plainLeaf : ComputedPathSpine axis.dimension declarations.dimensionExtension :=
  .typeLeaf (.name 0) (.name 7)
private def original : ComputedPathSpine axis declarations := .applyPath negative expandedLeaf
private def afterBeta : ComputedPathSpine axis declarations := .cutAt negative expandedLeaf
private def afterAnnotation : ComputedPathSpine axis declarations := .applyPath negative plainLeaf
private def common : ComputedPathSpine axis declarations := .cutAt negative plainLeaf

#guard checkConversion original common
#guard !(checkConversion original (.cutAt positive plainLeaf))

private theorem acceptedLeaf {written : Expr .formation count scope.dimensionCount}
    {formed : Lexical.TypeReading context} (typeAt : Forms fixtureHost scope decls written formed)
    (same : (natForm context).type = formed.expected.type) :
    ∃ reading, Derives fixtureHost (CutSource.ascribe (decls := decls) written (.name 7)) reading := by
  let reading := numeral scope
  let chosen : SurfaceAt scope formed.expected.form :=
    ⟨_, .convert formed.expected.form (eqIso same) reading.term, rfl⟩
  have selected : registry.query reading.formation formed.expected.form = some (eqIso same) := by
    classical
    change (if exactType : (natForm context).type = formed.expected.type then some (eqIso exactType) else none) = _
    rw [dite_eq_left same]
  exact ⟨.ofDecorated chosen.term, .ascribe typeAt (.convert (.name rfl) selected)⟩

private theorem name_forms (scope : Telescope context count) (decls : VariableDeclarations scope) :
    Forms fixtureHost scope decls (.name (kind := .formation) 0) ⟨natForm context, none⟩ :=
  .typeName rfl

private theorem plainAccepted : ∃ reading, Derives fixtureHost plainLeaf.toSource reading :=
  acceptedLeaf (name_forms axis.dimension declarations.dimensionExtension) rfl

private theorem expandedAccepted : ∃ reading, Derives fixtureHost expandedLeaf.toSource reading := by
  have wrapped := Forms.decode (Forms.quote (name_forms axis.dimension declarations.dimensionExtension))
  exact acceptedLeaf wrapped (Reading.fromFormation ⟨natForm _, none⟩).decodes.symm

/-- Both computations independently apply to one checked signed
source. Their common result has the actual negative dimension cut. -/
theorem signed_mixed_diamond :
    ContextStep (computedPathAnnotationRules fixtureHost) original.toSource afterBeta.toSource ∧
    ContextStep (computedPathAnnotationRules fixtureHost) original.toSource afterAnnotation.toSource ∧
    ContextStep (computedPathAnnotationRules fixtureHost) afterBeta.toSource common.toSource ∧
    ContextStep (computedPathAnnotationRules fixtureHost) afterAnnotation.toSource common.toSource := by
  obtain ⟨_, old⟩ := expandedAccepted
  obtain ⟨_, new⟩ := plainAccepted
  have annotation : ContextStep (computedPathAnnotationRules fixtureHost) expandedLeaf.toSource plainLeaf.toSource :=
    .root (.inr (.ascribe (.name 7) (.decodeQuote (.name 0))))
  exact ⟨.root (.inl (.beta old negative)), .pathApply negative (.pathAbstract annotation),
    .cut (SubstitutionContext.singleDimension declarations negative) annotation,
    .root (.inl (.beta new negative))⟩

theorem signed_mixed_check :
    ∃ reading, checkTypedConversion fixtureHost original afterBeta = some reading ∧
      Derives fixtureHost common.toSource reading := by
  obtain ⟨_, bodyAt⟩ := plainAccepted
  have accepted := Derives.cut (ctx := SubstitutionContext.singleDimension declarations negative) bodyAt
  obtain ⟨first, _, third, _⟩ := signed_mixed_diamond
  refine ⟨_, (ComputedPathSpine.checkTypedConversion_iff _ _ _).mpr ?_, accepted⟩
  exact ⟨common.toSource, .more first (.single third), .single third, original.normal_terminal, accepted⟩

end MixedPathExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
