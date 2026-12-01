import CubicalFiniteBoundaryChecks
import CubicalLexicalDirectAnnotatedEquality
import CubicalLexicalContexts

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open BoundSides (Dimension)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open ScheduledRussellProducts (Small)
open CutSource
open NativeJudgement (InnermostCut)
open SimpleFunctions (ReductionPath)

/-- Scoped Church syntax. No constructor contains a semantic
derivation, an interpreted face, a section, or a substitution map. -/
inductive WrittenCut : Nat → Nat → Type
  | name (label : Nat) : WrittenCut terms dimensions
  | variable (index : Fin terms) : WrittenCut terms dimensions
  | ascribe (type : Expr .formation terms dimensions) (body : WrittenCut terms dimensions) :
      WrittenCut terms dimensions
  | ascribeCode (code : Expr .code terms dimensions) (body : WrittenCut terms dimensions) :
      WrittenCut terms dimensions
  | ascribeLexical (type : Expr .formation terms dimensions) (body : LexicalTerm terms dimensions) :
      WrittenCut terms dimensions
  | lambda (domain : Expr .formation terms dimensions) (body : WrittenCut (terms + 1) dimensions) :
      WrittenCut terms dimensions
  | apply (function argument : WrittenCut terms dimensions) : WrittenCut terms dimensions
  | pair (head : Expr .formation terms dimensions) (tail : Expr .formation (terms + 1) dimensions)
      (left right : WrittenCut terms dimensions) : WrittenCut terms dimensions
  | first (body : WrittenCut terms dimensions) : WrittenCut terms dimensions
  | second (body : WrittenCut terms dimensions) : WrittenCut terms dimensions
  | pathAbstract (body : WrittenCut terms (dimensions + 1)) : WrittenCut terms dimensions
  | pathAt (family : Expr .formation terms (dimensions + 1))
      (lower upper : WrittenCut terms dimensions) (body : WrittenCut terms (dimensions + 1)) :
      WrittenCut terms dimensions
  | pathApply (path : WrittenCut terms dimensions) (position : Dimension dimensions) :
      WrittenCut terms dimensions
  | glue (guard : Dimension dimensions) (baseType partType : Expr .formation terms dimensions)
      (forward : LexicalTerm terms dimensions) (extension : Nat)
      (base part : WrittenCut terms dimensions) : WrittenCut terms dimensions
  | unglue (body : WrittenCut terms dimensions) : WrittenCut terms dimensions
  | compose {arity : Nat} (family : Expr .formation terms (dimensions + 1)) (cap : WrittenCut terms dimensions)
      (guards : Fin arity → Dimension dimensions) (walls : Fin arity → WrittenCut terms (dimensions + 1)) :
      WrittenCut terms dimensions
  | termCut (domain : Expr .formation terms dimensions) (argument : LexicalTerm terms dimensions)
      (body : WrittenCut (terms + 1) dimensions) : WrittenCut terms dimensions
  | dimensionCut (position : Dimension dimensions) (body : WrittenCut terms (dimensions + 1)) :
      WrittenCut terms dimensions

namespace WrittenCut

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

private def glueFormation : {family : Small context} → Derivation context family → Option (DependentGlue.Formation context)
  | _, .glue base part extension => some ⟨_, base, part, extension⟩
  | _, _ => none

/-- Rebuild the actual binder and Glue annotations, and compute the
elementary mixed cuts. Each wall is lowered in its own interpreted
face and fresh dimension. Typing of compound terms is performed by
the existing source checker on the result. -/
def lowerAt (host : Host) :
    {n d : Nat} → WrittenCut n d → {context : Presheaf.{0}} → (scope : Telescope context n) →
      (decls : VariableDeclarations scope) → d = scope.dimensionCount → Option (CutSource scope decls)
  | _, _, .name label, _, _, _, _ => some (.name label)
  | _, _, .variable index, _, _, _, _ => some (.variable index)
  | _, _, .ascribe type body, _, scope, decls, dimensions =>
    (lowerAt host body scope decls dimensions).map (CutSource.ascribeBuilt (dimensions ▸ type))
  | _, _, .ascribeCode code body, _, scope, decls, dimensions =>
    (lowerAt host body scope decls dimensions).map (CutSource.ascribeBuiltCode (dimensions ▸ code))
  | _, _, .ascribeLexical type body, _, _, _, dimensions =>
    some (.ascribe (dimensions ▸ type) (dimensions ▸ body))
  | _, _, .lambda domain body, _, scope, decls, dimensions => do
    let formed ← infer (kind := .formation) host scope decls (dimensions ▸ domain)
    let checked ← lowerAt host body (.term scope formed.expected.type) (decls.termExtension formed.expected.form) dimensions
    return .lambda formed.expected.form checked
  | _, _, .apply function argument, _, scope, decls, dimensions => do
    let first ← lowerAt host function scope decls dimensions
    let next ← lowerAt host argument scope decls dimensions
    return .apply first next
  | _, _, .pair head tail left right, _, scope, decls, dimensions => do
    let first ← infer (kind := .formation) host scope decls (dimensions ▸ head)
    let next ← infer (kind := .formation) host (.term scope first.expected.type) (decls.termExtension first.expected.form) (dimensions ▸ tail)
    let lhs ← lowerAt host left scope decls dimensions
    let rhs ← lowerAt host right scope decls dimensions
    return .pair first.expected.form next.expected.form lhs rhs
  | _, _, .first body, _, scope, decls, dimensions =>
    (lowerAt host body scope decls dimensions).map CutSource.first
  | _, _, .second body, _, scope, decls, dimensions =>
    (lowerAt host body scope decls dimensions).map CutSource.second
  | _, _, .pathAbstract body, _, scope, decls, dimensions =>
    (lowerAt host body scope.dimension decls.dimensionExtension (congrArg (· + 1) dimensions)).map CutSource.pathAbstract
  | _, _, .pathAt family lowerEnd upperEnd body, _, scope, decls, dimensions => do
    let a ← lowerAt host lowerEnd scope decls dimensions
    let b ← lowerAt host upperEnd scope decls dimensions
    let line ← lowerAt host body scope.dimension decls.dimensionExtension (congrArg (· + 1) dimensions)
    return .pathAt (congrArg (· + 1) dimensions ▸ family) a b line
  | _, _, .pathApply path position, _, scope, decls, dimensions =>
    (lowerAt host path scope decls dimensions).map (fun value => .pathApply value (dimensions ▸ position))
  | _, _, .glue guard baseType partType forward extension base part, _, scope, decls, dimensions => do
    let read ← infer host scope decls
      (.glue (dimensions ▸ guard) (dimensions ▸ baseType) (dimensions ▸ partType) (dimensions ▸ forward) extension)
    let formed ← glueFormation read.expected.form
    let whole ← lowerAt host base scope decls dimensions
    let piece ← lowerAt host part (.face scope formed.input.face) (decls.faceExtension formed.input.face) dimensions
    return .glue formed whole piece
  | _, _, .unglue body, _, scope, decls, dimensions =>
    (lowerAt host body scope decls dimensions).map CutSource.unglue
  | _, _, .compose family cap guards walls, _, scope, decls, dimensions => do
    let base ← lowerAt host cap scope decls dimensions
    let faces := fun i => WrittenFace.ofScoped scope (dimensions ▸ guards i)
    let checked ← allTable fun i =>
      lowerAt host (walls i) (.dimension (.face scope (faces i).interpret.face))
        ((decls.faceExtension (faces i).interpret.face).dimensionExtension) (congrArg (· + 1) dimensions)
    return .compose (congrArg (· + 1) dimensions ▸ family) base faces checked
  | _, _, .termCut domain argument body, _, scope, decls, dimensions => do
    let formed ← infer (kind := .formation) host scope decls (dimensions ▸ domain)
    let code := (dimensions ▸ argument : LexicalTerm _ scope.dimensionCount)
    let actual ← Lexical.checkWithDeclarations host.lexical scope decls code formed
    let checked ← lowerAt host body (.term scope formed.expected.type) (decls.termExtension formed.expected.form) dimensions
    return .cut (SubstitutionContext.singleTerm decls formed.expected.form code actual.member) checked
  | _, _, .dimensionCut position body, _, scope, decls, dimensions => do
    let checked ← lowerAt host body scope.dimension decls.dimensionExtension (congrArg (· + 1) dimensions)
    return .cut (SubstitutionContext.singleDimension decls (dimensions ▸ position)) checked

def lower (host : Host) (scope : Telescope context count) (decls : VariableDeclarations scope)
    (source : WrittenCut count scope.dimensionCount) : Option (CutSource scope decls) :=
  lowerAt host source scope decls rfl

theorem lower_lambda_exact {domain : Expr .formation count scope.dimensionCount}
    {body : WrittenCut (count + 1) scope.dimensionCount} {formed : Lexical.TypeReading context}
    {term : CutSource (.term scope formed.expected.type) (decls.termExtension formed.expected.form)}
    (head : Forms host scope decls domain formed)
    (opened : lower host (.term scope formed.expected.type) (decls.termExtension formed.expected.form) body = some term) :
    lower host scope decls (.lambda domain body) = some (.lambda formed.expected.form term) := by
  unfold lower at opened ⊢
  simp only [lowerAt, head.accepts, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  exact congrArg (fun value => value.bind (fun term => some (CutSource.lambda formed.expected.form term))) opened

theorem lower_pair_exact {domain : Expr .formation count scope.dimensionCount}
    {codomain : Expr .formation (count + 1) scope.dimensionCount} {left right : WrittenCut count scope.dimensionCount}
    {head : Lexical.TypeReading context} {tail : Lexical.TypeReading head.expected.type.family.total}
    {lhs rhs : CutSource scope decls}
    (headAt : Forms host scope decls domain head)
    (tailAt : Forms host (.term scope head.expected.type) (decls.termExtension head.expected.form) codomain tail)
    (leftAt : lower host scope decls left = some lhs) (rightAt : lower host scope decls right = some rhs) :
    lower host scope decls (.pair domain codomain left right) =
      some (.pair head.expected.form tail.expected.form lhs rhs) := by
  unfold lower at leftAt rightAt ⊢
  simp only [lowerAt, headAt.accepts, tailAt.accepts, leftAt, rightAt, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]

theorem lower_glue_exact {guard : Dimension scope.dimensionCount}
    {baseType partType : Expr .formation count scope.dimensionCount}
    {forward : LexicalTerm count scope.dimensionCount} {extension : Nat}
    {base part : WrittenCut count scope.dimensionCount} {formed : DependentGlue.Formation context}
    {whole : CutSource scope decls} {piece : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
    {reading : Lexical.TypeReading context}
    (typeAt : Forms host scope decls (.glue guard baseType partType forward extension) reading)
    (literal : reading.expected = ⟨formed.type, formed.tree⟩)
    (baseAt : lower host scope decls base = some whole)
    (partAt : lower host (.face scope formed.input.face) (decls.faceExtension formed.input.face) part = some piece) :
    lower host scope decls (.glue guard baseType partType forward extension base part) =
      some (.glue formed whole piece) := by
  have head : glueFormation reading.expected.form = some formed := by
    rw [literal]
    cases formed
    rfl
  unfold lower at baseAt partAt ⊢
  simp only [lowerAt, typeAt.accepts, head, baseAt, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  exact congrArg (fun value => value.bind (fun term => some (CutSource.glue formed whole term))) partAt

theorem lower_compose_exact {arity : Nat} {family : Expr .formation count (scope.dimensionCount + 1)}
    {cap : WrittenCut count scope.dimensionCount} {guards : Fin arity → Dimension scope.dimensionCount}
    {walls : Fin arity → WrittenCut count (scope.dimensionCount + 1)}
    {base : CutSource scope decls}
    {actual : ∀ i, WallSource (decls := decls) (fun j => WrittenFace.ofScoped scope (guards j)) i}
    (capAt : lower host scope decls cap = some base)
    (wallAt : ∀ i, lower host (.dimension (.face scope (WrittenFace.ofScoped scope (guards i)).interpret.face))
      ((decls.faceExtension (WrittenFace.ofScoped scope (guards i)).interpret.face).dimensionExtension) (walls i) =
      some (actual i)) :
    lower host scope decls (.compose family cap guards walls) =
      some (.compose family base (fun i => WrittenFace.ofScoped scope (guards i)) actual) := by
  unfold lower at capAt wallAt ⊢
  simp only [lowerAt, capAt, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  exact congrArg (fun value => value.bind
    (fun terms => some (CutSource.compose family base (fun i => WrittenFace.ofScoped scope (guards i)) terms)))
    (allTable_complete _ actual wallAt)

theorem lower_termCut_exact {domain : Expr .formation count scope.dimensionCount}
    {argument : LexicalTerm count scope.dimensionCount} {body : WrittenCut (count + 1) scope.dimensionCount}
    {formed : Lexical.TypeReading context} {actual : SurfaceAt scope formed.expected.form}
    {term : CutSource (.term scope formed.expected.type) (decls.termExtension formed.expected.form)}
    (typeAt : Forms host scope decls domain formed)
    (argAt : Lexical.checkWithDeclarations host.lexical scope decls argument formed = some actual)
    (bodyAt : lower host (.term scope formed.expected.type) (decls.termExtension formed.expected.form) body = some term) :
    lower host scope decls (.termCut domain argument body) =
      some (.cut (SubstitutionContext.singleTerm decls formed.expected.form argument actual.member) term) := by
  unfold lower at bodyAt ⊢
  simp only [lowerAt, typeAt.accepts, argAt, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  exact congrArg (fun value => value.bind
    (fun child => some (CutSource.cut (SubstitutionContext.singleTerm decls formed.expected.form argument actual.member) child))) bodyAt

/-- The actual source checks and its finite output compiler are
available on written input rather than on a supplied derivation. -/
def check (host : Host) (scope : Telescope context count) (decls : VariableDeclarations scope)
    (source : WrittenCut count scope.dimensionCount) : Option (SurfaceReading scope) :=
  (lower host scope decls source).bind (eliminate host)

def compileWritten (host : Host) (scope : Telescope context count) (decls : VariableDeclarations scope)
    (source : WrittenCut count scope.dimensionCount) : Option (ParameterSurface scope) :=
  (lower host scope decls source).bind (compile host)

theorem check_iff (source : WrittenCut count scope.dimensionCount) (reading : SurfaceReading scope) :
    check host scope decls source = some reading ↔
      ∃ term, lower host scope decls source = some term ∧ Derives host term reading := by
  unfold check
  rw [Option.bind_eq_some_iff]
  exact exists_congr (fun term => and_congr_right (fun _ =>
    ⟨fun accepted => eliminate_reflects host term reading accepted, Derives.accepts⟩))

theorem compileWritten_cutFree {source : WrittenCut count scope.dimensionCount} {reading : SurfaceReading scope}
    (accepted : check host scope decls source = some reading) :
    ∃ output, compileWritten host scope decls source = some output ∧ output.CutFreeSyntax ∧
      ∀ receiver, output.infer receiver = some reading.inferredMember := by
  obtain ⟨term, chosen, derives⟩ := (check_iff _ _).mp accepted
  obtain ⟨output, checked, cutFree, reads, _⟩ := compile_exact derives
  exact ⟨output, by simp [compileWritten, chosen, checked], cutFree, reads⟩

theorem checked_native_cut_eliminates {source : WrittenCut count scope.dimensionCount} {reading : SurfaceReading scope}
    (accepted : check host scope decls source = some reading) :
    ∃ term, lower host scope decls source = some term ∧
      ∃ (trace : NativeTrace.OfReading reading term.explicitCuts) (normal : ParameterDecorated scope reading.member),
        ReductionPath InnermostCut trace.proof normal.read.allowCuts ∧
        (∀ candidate, ¬ InnermostCut normal.read.allowCuts candidate) ∧
        normal.inferredMember = reading.inferredMember := by
  obtain ⟨term, chosen, derived⟩ := (check_iff _ _).mp accepted
  obtain ⟨trace, normal, reaches, terminal, exactReading, _⟩ := derived.directed_native_cutReadback
  exact ⟨term, chosen, trace, normal, reaches, terminal, exactReading⟩

variable {type : Expr .formation count scope.dimensionCount}
variable {first next : CutSource scope decls}

abbrev GeneratorFibreTests (generators : FiniteGenerators context) (family : Small context) :=
  ∀ site : (d : Nat) × context.At d, site ∈ generators.sites → DecidableEq (family.family.fibre site.2)

private def fibreValueAt {family : Small context} (sectionValue : Section family) (site : context.At d) :
    family.family.fibre site :=
  cast (congrArg (fun parameter => family.family.fibre parameter) (sectionValue.indexed site))
    (sectionValue.member.apply site).2

private theorem total_value {family : Small context} (sectionValue : Section family) (site : context.At d) :
    sectionValue.member.apply site = ⟨site, fibreValueAt sectionValue site⟩ :=
  Sigma.ext (sectionValue.indexed site) (cast_heq _ _).symm

private theorem fibreValueAt_eq_iff {family : Small context} (left right : Section family) (site : context.At d) :
    fibreValueAt left site = fibreValueAt right site ↔ left.member.apply site = right.member.apply site := by
  rw [total_value left site, total_value right site]
  exact ⟨congrArg (Sigma.mk site), fun same => eq_of_heq ((Sigma.mk.injEq ..).mp same).2⟩

private def comparePrepared (generators : FiniteGenerators context)
    (checked : PreparedEquality host type first next)
    (comparison : GeneratorFibreTests generators checked.formed.expected.type) : Bool :=
  generators.sites.attach.all fun site =>
    @decide _ (comparison site.val site.property
      (fibreValueAt checked.left.member site.val.2) (fibreValueAt checked.right.member site.val.2))

private theorem comparePrepared_exact (generators : FiniteGenerators context)
    (checked : PreparedEquality host type first next)
    (comparison : GeneratorFibreTests generators checked.formed.expected.type) :
    comparePrepared generators checked comparison = true ↔
      ContextualEquality host (.ascribeBuilt type first) (.ascribeBuilt type next) := by
  rw [checked.contextual_iff]
  simp only [comparePrepared, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro agrees
    apply section_eq_of_member
    exact (generators.maps_eq_iff _ _).mpr fun site listed =>
      (fibreValueAt_eq_iff _ _ _).mp (agrees ⟨site, listed⟩ (List.mem_attach _ _))
  · intro equal site _
    exact congrArg (fun value => fibreValueAt value site.val.2) equal

/-- Compare two written terms at a common written type. Lowering,
typing and conversion all precede the comparisons at generators. -/
def compareWritten (host : Host) (scope : Telescope context count) (decls : VariableDeclarations scope)
    (type : Expr .formation count scope.dimensionCount) (left right : WrittenCut count scope.dimensionCount)
    (generators : FiniteGenerators context)
    (comparison : (expected : Lexical.TypeReading context) → Forms host scope decls type expected →
      GeneratorFibreTests generators expected.expected.type) : Option Bool :=
  match lower host scope decls left, lower host scope decls right with
  | some first, some next =>
    (prepareEquality host type first next).map fun checked =>
      comparePrepared generators checked (comparison checked.formed checked.typeAt)
  | _, _ => none

theorem compareWritten_exact (left right : WrittenCut count scope.dimensionCount)
    (generators : FiniteGenerators context)
    (comparison : (expected : Lexical.TypeReading context) → Forms host scope decls type expected →
      GeneratorFibreTests generators expected.expected.type) :
    compareWritten host scope decls type left right generators comparison = some true ↔
      ∃ source target, lower host scope decls left = some source ∧
        lower host scope decls right = some target ∧
        (∃ reading, Derives host (.ascribeBuilt type source) reading) ∧
        (∃ reading, Derives host (.ascribeBuilt type target) reading) ∧
        ContextualEquality host (.ascribeBuilt type source) (.ascribeBuilt type target) := by
  constructor
  · intro accept
    cases leftAt : lower host scope decls left with
    | none => simp [compareWritten, leftAt] at accept
    | some source =>
      cases rightAt : lower host scope decls right with
      | none => simp [compareWritten, leftAt, rightAt] at accept
      | some target =>
        simp only [compareWritten, leftAt, rightAt] at accept
        obtain ⟨checked, _, compared⟩ := Option.map_eq_some_iff.mp accept
        exact ⟨_, _, rfl, rfl, ⟨_, checked.checkedLeft⟩, ⟨_, checked.checkedRight⟩,
          (comparePrepared_exact generators checked (comparison checked.formed checked.typeAt)).mp compared⟩
  · rintro ⟨source, target, leftAt, rightAt, checkedLeft, checkedRight, equal⟩
    obtain ⟨prepared, ready⟩ := Option.isSome_iff_exists.mp (prepareEquality_isSome_iff.mpr ⟨checkedLeft, checkedRight⟩)
    have compared := (comparePrepared_exact generators prepared (comparison prepared.formed prepared.typeAt)).mpr equal
    simp [compareWritten, leftAt, rightAt, ready, compared]

end WrittenCut

/-- Extend lexical context declarations to the two-sorted direct
formation grammar, keeping the previous compiler's ContextReading. -/
inductive WrittenContext : Nat → Nat → Type
  | empty : WrittenContext 0 0
  | term (before : WrittenContext n d) (form : Expr .formation n d) : WrittenContext (n + 1) d
  | dimension (before : WrittenContext n d) : WrittenContext n (d + 1)
  | face (before : WrittenContext n d) (guard : Dimension d) : WrittenContext n d

namespace WrittenContext

def compileAt (host : Host) (parameters : Presheaf.{0}) :
    {n d : Nat} → WrittenContext n d → Option (ContextReading n d)
  | _, _, .empty => some (ContextReading.empty parameters)
  | _, _, .term before form => do
    let environment ← compileAt host parameters before
    let formed ← infer (kind := .formation) host environment.scope environment.declaration (environment.dimensionCount.symm ▸ form)
    return environment.withTerm formed.expected
  | _, _, .dimension before => (compileAt host parameters before).map ContextReading.withDimension
  | _, _, .face before guard => (compileAt host parameters before).map (fun environment => environment.withFace guard)

def checkIn (host : Host) (parameters : Presheaf.{0}) (declarations : WrittenContext n d) (source : WrittenCut n d) :
    Option ((environment : ContextReading n d) × SurfaceReading environment.scope) := do
  let environment ← compileAt host parameters declarations
  let checked ← WrittenCut.check host environment.scope environment.declaration (environment.dimensionCount.symm ▸ source)
  return ⟨environment, checked⟩

def compileIn (host : Host) (parameters : Presheaf.{0}) (declarations : WrittenContext n d) (source : WrittenCut n d) :
    Option ((environment : ContextReading n d) × ParameterSurface environment.scope) := do
  let environment ← compileAt host parameters declarations
  let emitted ← WrittenCut.compileWritten host environment.scope environment.declaration (environment.dimensionCount.symm ▸ source)
  return ⟨environment, emitted⟩

theorem compileIn_cutFree {host : Host} {parameters : Presheaf.{0}}
    {declarations : WrittenContext n d} {source : WrittenCut n d}
    {environment : ContextReading n d} {reading : SurfaceReading environment.scope}
    (accepted : checkIn host parameters declarations source = some ⟨environment, reading⟩) :
    ∃ output, compileIn host parameters declarations source = some ⟨environment, output⟩ ∧ output.CutFreeSyntax ∧
      ∀ receiver, output.infer receiver = some reading.inferredMember := by
  unfold checkIn at accepted
  change (compileAt host parameters declarations).bind _ = _ at accepted
  obtain ⟨actual, telescope, later⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨found, finishes, reads⟩ := Option.bind_eq_some_iff.mp later
  cases Option.some.inj reads
  obtain ⟨output, compiles, free, exactRead⟩ := WrittenCut.compileWritten_cutFree finishes
  exact ⟨output, by simp [compileIn, telescope, compiles], free, exactRead⟩

end WrittenContext

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct
