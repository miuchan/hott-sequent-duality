import CubicalLexicalDirectFiniteKanSelection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open CutBoundary (GluePremises PathPremises)
open DependentPaths (Ambient endpointSite)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext checkedEndpoints)
open Russell.UATransport (intervalProduct)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- Read both actual pair operands. The right operand is converted at
the fibre selected by the converted left operand. -/
def checkPairPremises (host : Host) {domain : Small context} {family : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation _ family) (lhs rhs : CutSource scope decls) :
    Option (PairPremises host head tail lhs rhs) := do
  let first ← (eliminate host lhs).attach
  let left ← (first.val.coerce host.lexical.conversions head).attach
  let second ← (eliminate host rhs).attach
  let right ← (second.val.coerce host.lexical.conversions (.pull tail left.val.member.member)).attach
  return ⟨first.val, second.val, left.val, right.val, eliminate_reflects host lhs _ first.property, left.property,
    eliminate_reflects host rhs _ second.property, right.property⟩

theorem checkPairPremises_complete {domain : Small context} {family : Small domain.family.total}
    {head : Derivation context domain} {tail : Derivation _ family} {lhs rhs : CutSource scope decls}
    (checked : PairPremises host head tail lhs rhs) :
    checkPairPremises host head tail lhs rhs = some checked := by
  unfold checkPairPremises
  rw [Option.attach_eq_some _ ⟨checked.firstReading, checked.firstAccepted.accepts⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.left, checked.leftSelected⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.secondReading, checked.secondAccepted.accepts⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.right, checked.rightSelected⟩]
  cases checked
  rfl

/-- Re-run the three conversions and the offered boundary test at the
literal declared dependent line. -/
def checkPathPremises (host : LexicalHost) {family : Ambient context} (form : Derivation _ family)
    (lower upper : SurfaceReading scope) (body : SurfaceReading scope.dimension) :
    Option (PathPremises host form lower upper body) := do
  let low ← (lower.coerce host.conversions (.pull form (endpointSite context false))).attach
  let high ← (upper.coerce host.conversions (.pull form (endpointSite context true))).attach
  let line ← (body.coerce host.conversions form).attach
  match (host.pathBoundary family).attach with
  | none => none
  | some test =>
    if fits : test.val.test line.val.member (checkedEndpoints form low.val high.val) = true then
      some ⟨low.val, high.val, line.val, low.property, high.property, line.property, test.val, test.property,
        (test.val.exact _ _).mp fits⟩
    else none

theorem checkPathPremises_complete {host : LexicalHost} {family : Ambient context} {form : Derivation _ family}
    {lower upper : SurfaceReading scope} {body : SurfaceReading scope.dimension}
    (checked : PathPremises host form lower upper body) :
    checkPathPremises host form lower upper body = some checked := by
  have valid := (checked.boundary.exact _ _).mpr checked.fits
  unfold checkPathPremises
  rw [Option.attach_eq_some _ ⟨checked.low, checked.lowChecked⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.high, checked.highChecked⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.line, checked.lineChecked⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.boundary, checked.offered⟩]
  simp only [dite_eq_left valid]

structure CheckedDeclaredPath (host : Host)
    (family : Expr .formation count (scope.dimensionCount + 1)) (lower upper : CutSource scope decls)
    (body : CutSource scope.dimension decls.dimensionExtension) where
  ambient : Lexical.TypeReading (intervalProduct context)
  low : SurfaceReading scope
  high : SurfaceReading scope
  line : SurfaceReading scope.dimension
  familyAt : Forms host scope.dimension decls.dimensionExtension family ambient
  lowAt : Derives host lower low
  highAt : Derives host upper high
  bodyAt : Derives host body line
  boundary : PathPremises host.lexical ambient.expected.form low high line

def checkDeclaredPath (host : Host) (family : Expr .formation count (scope.dimensionCount + 1))
    (lower upper : CutSource scope decls) (body : CutSource scope.dimension decls.dimensionExtension) :
    Option (CheckedDeclaredPath host family lower upper body) := do
  let ambient ← (infer host scope.dimension decls.dimensionExtension family).attach
  let low ← (eliminate host lower).attach
  let high ← (eliminate host upper).attach
  let line ← (eliminate host body).attach
  let boundary ← checkPathPremises host.lexical ambient.val.expected.form low.val high.val line.val
  return ⟨ambient.val, low.val, high.val, line.val, (infer_iff _ _ _ _ _).mp ambient.property,
    eliminate_reflects host lower _ low.property, eliminate_reflects host upper _ high.property,
    eliminate_reflects host body _ line.property, boundary⟩

theorem checkDeclaredPath_complete {family : Expr .formation count (scope.dimensionCount + 1)}
    {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
    (checked : CheckedDeclaredPath host family lower upper body) :
    checkDeclaredPath host family lower upper body = some checked := by
  unfold checkDeclaredPath
  rw [Option.attach_eq_some _ ⟨checked.ambient, checked.familyAt.accepts⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.low, checked.lowAt.accepts⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.high, checked.highAt.accepts⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.line, checked.bodyAt.accepts⟩]
  simp only [Option.bind_some, checkPathPremises_complete checked.boundary]
  cases checked
  rfl

/-- Re-run the checked Glue operand conversions and the actual
compatibility test in its face scope. -/
def checkGluePremises (host : LexicalHost) (formed : DependentGlue.Formation context)
    (base : SurfaceReading scope) (part : SurfaceReading (.face scope formed.input.face)) :
    Option (GluePremises host formed base part) := do
  let whole ← (base.coerce host.conversions formed.base).attach
  let localPart ← (part.coerce host.conversions formed.part).attach
  match (host.glueBoundary formed.input).attach with
  | none => none
  | some test =>
    if fits : test.val.test whole.val.member localPart.val.member = true then
      some ⟨whole.val, localPart.val, whole.property, localPart.property, test.val, test.property,
        (test.val.exact _ _).mp fits⟩
    else none

theorem checkGluePremises_complete {host : LexicalHost} {formed : DependentGlue.Formation context}
    {base : SurfaceReading scope} {part : SurfaceReading (.face scope formed.input.face)}
    (checked : GluePremises host formed base part) : checkGluePremises host formed base part = some checked := by
  have valid := (checked.boundary.exact _ _).mpr checked.fits
  unfold checkGluePremises
  rw [Option.attach_eq_some _ ⟨checked.whole, checked.baseChecked⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.localPart, checked.partChecked⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.boundary, checked.offered⟩]
  simp only [dite_eq_left valid]

structure CheckedGlueHead (host : Host) (formed : DependentGlue.Formation context)
    (base : CutSource scope decls)
    (part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)) where
  whole : SurfaceReading scope
  localPart : SurfaceReading (.face scope formed.input.face)
  baseAt : Derives host base whole
  partAt : Derives host part localPart
  boundary : GluePremises host.lexical formed whole localPart

def checkGlueHead (host : Host) (formed : DependentGlue.Formation context)
    (base : CutSource scope decls)
    (part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)) :
    Option (CheckedGlueHead host formed base part) := do
  let whole ← (eliminate host base).attach
  let localPart ← (eliminate host part).attach
  let boundary ← checkGluePremises host.lexical formed whole.val localPart.val
  return ⟨whole.val, localPart.val, eliminate_reflects host base _ whole.property,
    eliminate_reflects host part _ localPart.property, boundary⟩

theorem checkGlueHead_complete {formed : DependentGlue.Formation context} {base : CutSource scope decls}
    {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
    (checked : CheckedGlueHead host formed base part) : checkGlueHead host formed base part = some checked := by
  unfold checkGlueHead
  rw [Option.attach_eq_some _ ⟨checked.whole, checked.baseAt.accepts⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.localPart, checked.partAt.accepts⟩]
  simp only [Option.bind_some, checkGluePremises_complete checked.boundary]
  cases checked
  rfl

structure ListedAnnotation (host : Host) (decls : VariableDeclarations scope)
    (codes : List (Expr .formation count scope.dimensionCount)) (goal : ExpectedType context) where
  code : Expr .formation count scope.dimensionCount
  listed : code ∈ codes
  checked : AnnotationAt host scope decls code goal

def findAnnotation (tests : KanRootTests host) (decls : VariableDeclarations scope)
    (codes : List (Expr .formation count scope.dimensionCount)) (goal : ExpectedType context) :
    Option (ListedAnnotation host decls codes goal) :=
  codes.attach.findSome? fun code =>
    (tests.checkAnnotation scope decls code.val goal).map (fun checked => ⟨code.val, code.property, checked⟩)

theorem findAnnotation_present (tests : KanRootTests host)
    {codes : List (Expr .formation count scope.dimensionCount)} {code : Expr .formation count scope.dimensionCount}
    {goal : ExpectedType context} (listed : code ∈ codes) (checked : AnnotationAt host scope decls code goal) :
    (findAnnotation tests decls codes goal).isSome = true := by
  cases found : findAnnotation tests decls codes goal with
  | none =>
    unfold findAnnotation at found
    have impossible := List.findSome?_eq_none_iff.mp found ⟨code, listed⟩ (List.mem_attach codes _)
    rw [tests.checkAnnotation_complete checked] at impossible
    cases impossible
  | some accepted => rfl

private def literalView {goal : ExpectedType context} (reading : SurfaceReading scope)
    (same : (⟨reading.type, reading.formation⟩ : ExpectedType context) = goal) :
    {whole : SurfaceAt scope goal.form // reading = .ofDecorated whole.term} := by
  cases reading with
  | mk type member term =>
    cases same
    exact ⟨⟨member, term, rfl⟩, rfl⟩

/-- Check equality with the actual formation before using an identity
query. No new conversion or reading is manufactured here. -/
def checkExactReading (tests : KanRootTests host) (reading : SurfaceReading scope) (goal : ExpectedType context) :
    Option {whole : SurfaceAt scope goal.form // reading = .ofDecorated whole.term} :=
  let displayed : ExpectedType context := ⟨reading.type, reading.formation⟩
  @dite _ (displayed = goal) (tests.matchFormation displayed goal)
    (fun same => some (literalView reading same)) (fun _ => none)

theorem checkExactReading_complete (tests : KanRootTests host) {goal : ExpectedType context}
    (whole : SurfaceAt scope goal.form) :
    checkExactReading tests (.ofDecorated whole.term) goal = some ⟨whole, rfl⟩ := by
  cases goal with
  | mk goalType goalForm =>
    rcases whole with ⟨member, term, formation⟩
    change Section goalType at member
    change term.read.formation = goalForm at formation
    let tested (form : Derivation context goalType) (equal : term.read.formation = form) : Prop :=
      checkExactReading tests (.ofDecorated term) ⟨goalType, form⟩ = some ⟨⟨member, term, equal⟩, rfl⟩
    have canonical : tested term.read.formation rfl := by
      unfold tested checkExactReading
      exact @dite_eq_left _ (tests.matchFormation _ _) rfl _ _ _
    exact @Eq.rec _ term.read.formation tested canonical goalForm formation

abbrev PrincipalReduct (host : Host) (source : CutSource scope decls) :=
  {target : CutSource scope decls // PrincipalRoot host source target}

def selectLambdaRoot (host : Host) {domain : Small context} (head : Derivation context domain)
    (body : CutSource (.term scope domain) (decls.termExtension head)) (arg : CutSource scope decls) :
    Option (PrincipalReduct host (.apply (.lambda head body) arg)) := do
  let bodyRead ← (eliminate host body).attach
  let argRead ← (eliminate host arg).attach
  let used ← (argRead.val.coerce host.lexical.conversions head).attach
  return ⟨.cut (SubstitutionContext.singleTerm decls head (.name 0) used.val.member) body,
    .lambda (eliminate_reflects host body _ bodyRead.property) (eliminate_reflects host arg _ argRead.property)
      used.property (.name 0)⟩

theorem selectLambdaRoot_present {domain : Small context} {head : Derivation context domain}
    {body : CutSource (.term scope domain) (decls.termExtension head)} {arg : CutSource scope decls}
    {bodyRead : SurfaceReading (.term scope domain)} {argRead : SurfaceReading scope} {used : SurfaceAt scope head}
    (bodyAt : Derives host body bodyRead) (argAt : Derives host arg argRead)
    (chosen : argRead.coerce host.lexical.conversions head = some used) :
    (selectLambdaRoot host head body arg).isSome = true := by
  unfold selectLambdaRoot
  rw [Option.attach_eq_some _ ⟨bodyRead, bodyAt.accepts⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨argRead, argAt.accepts⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨used, chosen⟩]
  rfl

def selectComputedPathRoot (host : Host) (body : CutSource scope.dimension decls.dimensionExtension)
    (position : Dimension scope.dimensionCount) :
    Option (PrincipalReduct host (.pathApply (.pathAbstract body) position)) :=
  (eliminate host body).attach.map fun read =>
    ⟨.cut (SubstitutionContext.singleDimension decls position) body,
      .path (eliminate_reflects host body _ read.property) position⟩

theorem selectComputedPathRoot_present {body : CutSource scope.dimension decls.dimensionExtension}
    (position : Dimension scope.dimensionCount) {read : SurfaceReading scope.dimension} (atBody : Derives host body read) :
    (selectComputedPathRoot host body position).isSome = true := by
  unfold selectComputedPathRoot
  rw [Option.attach_eq_some _ ⟨read, atBody.accepts⟩]
  rfl

/-- A declared beta move is always available when a declared endpoint
move is available, since the latter checks the same three operands
and boundary. Thus a beta-first schedule needs no endpoint oracle. -/
def selectDeclaredPathRoot (host : Host) (family : Expr .formation count (scope.dimensionCount + 1))
    (lower upper : CutSource scope decls) (body : CutSource scope.dimension decls.dimensionExtension)
    (position : Dimension scope.dimensionCount) :
    Option (PrincipalReduct host (.pathApply (.pathAt family lower upper body) position)) :=
  (checkDeclaredPath host family lower upper body).map fun checked =>
    ⟨.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body),
      .declaredPath checked.familyAt checked.lowAt checked.highAt checked.bodyAt checked.boundary position⟩

theorem selectDeclaredPathRoot_present {family : Expr .formation count (scope.dimensionCount + 1)}
    {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
    (position : Dimension scope.dimensionCount) (checked : CheckedDeclaredPath host family lower upper body) :
    (selectDeclaredPathRoot host family lower upper body position).isSome = true := by
  unfold selectDeclaredPathRoot
  rw [checkDeclaredPath_complete checked]
  rfl

structure ListedReduct (host : Host) (source operand : CutSource scope decls)
    (codes : List (Expr .formation count scope.dimensionCount)) : Type 1 where
  code : Expr .formation count scope.dimensionCount
  listed : code ∈ codes
  principal : PrincipalRoot host source (.ascribeBuilt code operand)

def selectFirstRoot (tests : KanRootTests host) (codes : List (Expr .formation count scope.dimensionCount))
    {domain : Small context} {family : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation _ family) (lhs rhs : CutSource scope decls) :
    Option (ListedReduct host (.first (.pair head tail lhs rhs)) lhs codes) := do
  let checked ← checkPairPremises host head tail lhs rhs
  let found ← findAnnotation tests decls codes ⟨domain, head⟩
  return ⟨found.code, found.listed, .first checked found.checked.accepts⟩

def selectSecondRoot (tests : KanRootTests host) (codes : List (Expr .formation count scope.dimensionCount))
    {domain : Small context} {family : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation _ family) (lhs rhs : CutSource scope decls) :
    Option (ListedReduct host (.second (.pair head tail lhs rhs)) rhs codes) := do
  let checked ← checkPairPremises host head tail lhs rhs
  let found ← findAnnotation tests decls codes ⟨_, .pull tail checked.left.member.member⟩
  return ⟨found.code, found.listed, .second checked found.checked.accepts⟩

theorem selectFirstRoot_present (tests : KanRootTests host) {domain : Small context} {family : Small domain.family.total}
    {head : Derivation context domain} {tail : Derivation _ family} {lhs rhs : CutSource scope decls}
    {codes : List (Expr .formation count scope.dimensionCount)} {code : Expr .formation count scope.dimensionCount}
    (checked : PairPremises host head tail lhs rhs) (listed : code ∈ codes)
    (annotation : AnnotationAt host scope decls code ⟨domain, head⟩) :
    (selectFirstRoot tests codes head tail lhs rhs).isSome = true := by
  unfold selectFirstRoot
  rw [checkPairPremises_complete checked]
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases found : findAnnotation tests decls codes ⟨domain, head⟩ with
  | none => exact False.elim (by simpa [found] using findAnnotation_present tests listed annotation)
  | some accepted => rfl

theorem selectSecondRoot_present (tests : KanRootTests host) {domain : Small context} {family : Small domain.family.total}
    {head : Derivation context domain} {tail : Derivation _ family} {lhs rhs : CutSource scope decls}
    {codes : List (Expr .formation count scope.dimensionCount)} {code : Expr .formation count scope.dimensionCount}
    (checked : PairPremises host head tail lhs rhs) (listed : code ∈ codes)
    (annotation : AnnotationAt host scope decls code ⟨_, .pull tail checked.left.member.member⟩) :
    (selectSecondRoot tests codes head tail lhs rhs).isSome = true := by
  unfold selectSecondRoot
  rw [checkPairPremises_complete checked]
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases found : findAnnotation tests decls codes ⟨_, .pull tail checked.left.member.member⟩ with
  | none => exact False.elim (by simpa [found] using findAnnotation_present tests listed annotation)
  | some accepted => rfl

section Unglue

variable {formed : DependentGlue.Formation context} {base : CutSource scope decls}
variable {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}

def CheckedGlueHead.identityRoot (checked : CheckedGlueHead host formed base part) (tests : KanRootTests host) :
    Option (PLift (PrincipalRoot host (.unglue (.glue formed base part)) base)) :=
  match checkExactReading tests checked.whole ⟨formed.input.base, formed.base⟩ with
  | none => none
  | some witness =>
    let whole := witness.val
    let form := whole.term.read.formation
    let identity := FibrantIso.identity formed.input.base
    @dite _ (host.lexical.conversions.query form formed.base = some identity)
      (tests.matchOffer form formed.base identity)
      (fun selected => some ⟨.unglueIdentity (witness.property ▸ checked.boundary)
        (witness.property ▸ checked.baseAt) checked.partAt selected⟩)
      (fun _ => none)

theorem CheckedGlueHead.identityRoot_present (tests : KanRootTests host)
    {whole : SurfaceAt scope formed.base} {localPart : SurfaceReading (.face scope formed.input.face)}
    (boundary : GluePremises host.lexical formed (.ofDecorated whole.term) localPart)
    (baseAt : Derives host base (.ofDecorated whole.term)) (partAt : Derives host part localPart)
    (identity : host.lexical.conversions.query whole.term.read.formation formed.base =
      some (FibrantIso.identity formed.input.base)) :
    ((CheckedGlueHead.mk (.ofDecorated whole.term) localPart baseAt partAt boundary).identityRoot tests).isSome = true := by
  unfold CheckedGlueHead.identityRoot
  rw [checkExactReading_complete (goal := ⟨formed.input.base, formed.base⟩) tests whole]
  exact congrArg Option.isSome (@dite_eq_left _ (tests.matchOffer whole.term.read.formation
    formed.base (FibrantIso.identity formed.input.base)) identity _ _ _)

def CheckedGlueHead.annotationRoot (checked : CheckedGlueHead host formed base part) (tests : KanRootTests host)
    (codes : List (Expr .formation count scope.dimensionCount)) :
    Option (ListedReduct host (.unglue (.glue formed base part)) base codes) :=
  (findAnnotation tests decls codes ⟨formed.input.base, formed.base⟩).map fun found =>
    ⟨found.code, found.listed, .unglue checked.boundary found.checked.accepts checked.baseAt checked.partAt⟩

theorem CheckedGlueHead.annotationRoot_present (checked : CheckedGlueHead host formed base part)
    (tests : KanRootTests host)
    {codes : List (Expr .formation count scope.dimensionCount)} {code : Expr .formation count scope.dimensionCount}
    (listed : code ∈ codes) (annotation : AnnotationAt host scope decls code ⟨formed.input.base, formed.base⟩) :
    (checked.annotationRoot tests codes).isSome = true := by
  unfold CheckedGlueHead.annotationRoot
  exact Option.isSome_map.trans (findAnnotation_present tests listed annotation)

end Unglue

/-- A finite written annotation catalogue and the finite Kan profile.
Ordinary beta and computed or declared Path beta need no annotation
catalogue. Dependent projections and the ascribed unglue reduct use
the actual formation tests supplied by the shared host. -/
structure PrincipalSelectionProfile (host : Host) where
  kan : FiniteKanProfile host
  annotations : ∀ {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count),
    List (Expr .formation count scope.dimensionCount)

private def ListedAscription (codes : List (Expr .formation count scope.dimensionCount))
    (body target : CutSource scope decls) : Prop :=
  ∃ code ∈ codes, target = .ascribeBuilt code body

def PrincipalSelectionProfile.admits (profile : PrincipalSelectionProfile host) (source target : CutSource scope decls) : Prop :=
  match source with
  | .apply _ _ | .pathApply _ _ => True
  | .first (.pair _ _ lhs _) => ListedAscription (profile.annotations scope) lhs target
  | .second (.pair _ _ _ rhs) => ListedAscription (profile.annotations scope) rhs target
  | .unglue (.glue _ base _) => target = base ∨ ListedAscription (profile.annotations scope) base target
  | .compose _ _ _ _ => profile.kan.moves source target
  | _ => False

def PrincipalSelectionProfile.root (profile : PrincipalSelectionProfile host) : RootRelation :=
  ⟨fun source target => PrincipalRoot host source target ∧ profile.admits source target⟩

abbrev PrincipalSelectionProfile.Reduct (profile : PrincipalSelectionProfile host) (source : CutSource scope decls) :=
  {target : CutSource scope decls // profile.root.moves source target}

/-- Search every principal head shape. The fallback to declared beta
also covers existence of a declared endpoint step without testing
whether the selected position equals an endpoint. -/
def PrincipalSelectionProfile.next (profile : PrincipalSelectionProfile host) :
    (source : CutSource scope decls) → Option (profile.Reduct source)
  | .apply (.lambda head body) arg =>
    (selectLambdaRoot host head body arg).map fun found => ⟨found.val, found.property, True.intro⟩
  | .pathApply (.pathAbstract body) position =>
    (selectComputedPathRoot host body position).map fun found => ⟨found.val, found.property, True.intro⟩
  | .pathApply (.pathAt family lower upper body) position =>
    (selectDeclaredPathRoot host family lower upper body position).map fun found =>
      ⟨found.val, found.property, True.intro⟩
  | .first (.pair head tail lhs rhs) =>
    (selectFirstRoot profile.kan.tests (profile.annotations scope) head tail lhs rhs).map fun found =>
      ⟨.ascribeBuilt found.code lhs, found.principal, found.code, found.listed, rfl⟩
  | .second (.pair head tail lhs rhs) =>
    (selectSecondRoot profile.kan.tests (profile.annotations scope) head tail lhs rhs).map fun found =>
      ⟨.ascribeBuilt found.code rhs, found.principal, found.code, found.listed, rfl⟩
  | .unglue (.glue formed base part) => do
    let checked ← checkGlueHead host formed base part
    match checked.identityRoot profile.kan.tests with
    | some identity => some ⟨base, identity.down, .inl rfl⟩
    | none =>
      (checked.annotationRoot profile.kan.tests (profile.annotations scope)).map fun found =>
        ⟨.ascribeBuilt found.code base, found.principal, .inr ⟨found.code, found.listed, rfl⟩⟩
  | .compose family cap guards walls =>
    (profile.kan.next (.compose family cap guards walls)).map fun found =>
      ⟨found.val, found.property.2.principal, found.property⟩
  | _ => none

private theorem List.mem_of_listedAscription
    {codes : List (Expr .formation count scope.dimensionCount)} {written : Expr .formation count scope.dimensionCount}
    {body : CutSource scope decls} (allowed : ListedAscription codes body (.ascribeBuilt written body)) :
    written ∈ codes := by
  obtain ⟨other, listed, writtenEq⟩ := allowed
  cases writtenEq
  exact listed

private theorem ascribeBuilt_ne_operand (written : Expr .formation count scope.dimensionCount)
    (body : CutSource scope decls) : CutSource.ascribeBuilt written body ≠ body := by
  intro same
  have weight := congrArg reductionWeight same
  change body.reductionWeight + 1 = body.reductionWeight at weight
  omega

private theorem finiteKan_present (profile : FiniteKanProfile host)
    {source target : CutSource scope decls} (listed : profile.moves source target) :
    (profile.next source).isSome = true := by
  cases found : profile.next source with
  | none => exact (profile.next_exhausted _ found _ listed).elim
  | some move => rfl

theorem PrincipalSelectionProfile.next_present (profile : PrincipalSelectionProfile host)
    {source target : CutSource scope decls} (step : profile.root.moves source target) :
    (profile.next source).isSome = true := by
  obtain ⟨principal, admits⟩ := step
  cases principal with
  | lambda bodyAt argAt chosen _ =>
    rw [PrincipalSelectionProfile.next, Option.isSome_map]
    exact selectLambdaRoot_present bodyAt argAt chosen
  | path bodyAt position =>
    rw [PrincipalSelectionProfile.next, Option.isSome_map]
    exact selectComputedPathRoot_present position bodyAt
  | declaredPath familyAt lowAt highAt bodyAt boundary position =>
    rw [PrincipalSelectionProfile.next, Option.isSome_map]
    exact selectDeclaredPathRoot_present position ⟨_, _, _, _, familyAt, lowAt, highAt, bodyAt, boundary⟩
  | endpoint familyAt lowAt highAt bodyAt boundary position _ _ _ =>
    rw [PrincipalSelectionProfile.next, Option.isSome_map]
    exact selectDeclaredPathRoot_present position ⟨_, _, _, _, familyAt, lowAt, highAt, bodyAt, boundary⟩
  | first chosen formed =>
    rw [PrincipalSelectionProfile.next, Option.isSome_map]
    exact selectFirstRoot_present profile.kan.tests chosen (List.mem_of_listedAscription admits) ⟨_, formed⟩
  | second chosen formed =>
    rw [PrincipalSelectionProfile.next, Option.isSome_map]
    exact selectSecondRoot_present profile.kan.tests chosen (List.mem_of_listedAscription admits) ⟨_, formed⟩
  | unglue boundary formedAt baseAt partAt =>
    rename_i formed _ _ _ written base part
    let checked : CheckedGlueHead host formed base part := ⟨_, _, baseAt, partAt, boundary⟩
    have listed : written ∈ profile.annotations scope := by
      rcases admits with same | listed
      · exact (ascribeBuilt_ne_operand written base same).elim
      · exact List.mem_of_listedAscription listed
    rw [PrincipalSelectionProfile.next, checkGlueHead_complete checked]
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases found : checked.identityRoot profile.kan.tests with
    | none =>
      rw [Option.isSome_map]
      exact checked.annotationRoot_present profile.kan.tests listed ⟨_, formedAt⟩
    | some identity => rfl
  | unglueIdentity boundary baseAt partAt identity =>
    rename_i formed whole localPart part
    let checked : CheckedGlueHead host formed target part := ⟨_, _, baseAt, partAt, boundary⟩
    rw [PrincipalSelectionProfile.next, checkGlueHead_complete checked]
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases found : checked.identityRoot profile.kan.tests with
    | none =>
      have present := CheckedGlueHead.identityRoot_present profile.kan.tests boundary baseAt partAt identity
      change (checked.identityRoot profile.kan.tests).isSome = true at present
      rw [found] at present
      cases present
    | some identity => rfl
  | kanFull =>
    rw [PrincipalSelectionProfile.next, Option.isSome_map]
    exact finiteKan_present profile.kan admits

theorem PrincipalSelectionProfile.next_exhausted (profile : PrincipalSelectionProfile host)
    (source : CutSource scope decls) (absent : profile.next source = none) :
    ∀ target, ¬ profile.root.moves source target := by
  intro _ step
  have present := profile.next_present step
  rw [absent] at present
  cases present

def PrincipalSelectionProfile.selector (profile : PrincipalSelectionProfile host) : RootSelector profile.root where
  next := profile.next
  exhausted := profile.next_exhausted

theorem PrincipalSelectionProfile.decreases (profile : PrincipalSelectionProfile host) : RootDecreasing profile.root :=
  fun move => principalRules_decrease host move.1

theorem PrincipalSelectionProfile.sound (profile : PrincipalSelectionProfile host) : RootSound profile.root host :=
  fun move => move.1.toEquality

def PrincipalSelectionProfile.normalize (profile : PrincipalSelectionProfile host) (written : CutSource scope decls) :
    FinishedReduction profile.root written :=
  normalizeWith profile.selector profile.decreases written

theorem PrincipalSelectionProfile.normalize_observe (profile : PrincipalSelectionProfile host)
    (written : CutSource scope decls) :
    observe host (profile.normalize written).normal = observe host written :=
  ((profile.normalize written).path.toEquality profile.sound).observe_eq.symm

theorem PrincipalSelectionProfile.normalize_compile (profile : PrincipalSelectionProfile host)
    (written : CutSource scope decls) (receiver : Conversions) :
    (compile host (profile.normalize written).normal).bind (ParameterSurface.infer receiver) =
      (compile host written).bind (ParameterSurface.infer receiver) :=
  (normalizeWith_compiler profile.selector profile.decreases profile.sound written receiver).symm

/-- In this fragment, root existence at a visible beta head is decided
by the original checker alone. In particular, a witnessed endpoint
move never requires a second search once the declared beta is enabled. -/
def IsBetaHead : CutSource scope decls → Prop
  | .apply (.lambda _ _) _
  | .pathApply (.pathAbstract _) _
  | .pathApply (.pathAt _ _ _ _) _ => True
  | _ => False

def betaHeadRules (host : Host) : RootRelation :=
  ⟨fun source target => PrincipalRoot host source target ∧ source.IsBetaHead⟩

def selectBetaHeadRoot (host : Host) :
    (source : CutSource scope decls) → Option {target : CutSource scope decls // (betaHeadRules host).moves source target}
  | .apply (.lambda head body) arg =>
    (selectLambdaRoot host head body arg).map fun found => ⟨found.val, found.property, True.intro⟩
  | .pathApply (.pathAbstract body) position =>
    (selectComputedPathRoot host body position).map fun found => ⟨found.val, found.property, True.intro⟩
  | .pathApply (.pathAt family lower upper body) position =>
    (selectDeclaredPathRoot host family lower upper body position).map fun found =>
      ⟨found.val, found.property, True.intro⟩
  | _ => none

theorem selectBetaHeadRoot_present {source target : CutSource scope decls}
    (step : (betaHeadRules host).moves source target) : (selectBetaHeadRoot host source).isSome = true := by
  obtain ⟨principal, atBeta⟩ := step
  cases principal with
  | lambda bodyAt argAt chosen _ =>
    rw [selectBetaHeadRoot, Option.isSome_map]
    exact selectLambdaRoot_present bodyAt argAt chosen
  | path bodyAt position =>
    rw [selectBetaHeadRoot, Option.isSome_map]
    exact selectComputedPathRoot_present position bodyAt
  | declaredPath familyAt lowAt highAt bodyAt boundary position =>
    rw [selectBetaHeadRoot, Option.isSome_map]
    exact selectDeclaredPathRoot_present position ⟨_, _, _, _, familyAt, lowAt, highAt, bodyAt, boundary⟩
  | endpoint familyAt lowAt highAt bodyAt boundary position _ _ _ =>
    rw [selectBetaHeadRoot, Option.isSome_map]
    exact selectDeclaredPathRoot_present position ⟨_, _, _, _, familyAt, lowAt, highAt, bodyAt, boundary⟩
  | _ => cases atBeta

def betaHeadSelector (host : Host) : RootSelector (betaHeadRules host) where
  next := selectBetaHeadRoot host
  exhausted _ absent _ step := by
    have present := selectBetaHeadRoot_present step
    rw [absent] at present
    cases present

def normalizeBetaHeads (host : Host) (written : CutSource scope decls) :
    FinishedReduction (betaHeadRules host) written :=
  normalizeWith (betaHeadSelector host) (fun move => principalRules_decrease host move.1) written

theorem normalizeBetaHeads_compile (host : Host) (written : CutSource scope decls) (receiver : Conversions) :
    (compile host (normalizeBetaHeads host written).normal).bind (ParameterSurface.infer receiver) =
      (compile host written).bind (ParameterSurface.infer receiver) :=
  (normalizeWith_compiler (betaHeadSelector host) (fun move => principalRules_decrease host move.1)
    (fun move => move.1.toEquality) written receiver).symm

section BetaBranchExample

open PresheafNat (terminal fibrantNat)

private abbrev exampleScope := Telescope.empty terminal
private def exampleDecls := VariableDeclarations.default exampleScope

private def seven {localContext : Presheaf.{0}} (localScope : Telescope localContext localCount) :
    SurfaceReading localScope :=
  let ambient := fibrantNat.reindex (⟨fun _ => (), fun _ _ => rfl⟩ : Map localContext terminal)
  let member : Section ambient := ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.given ambient) member)

private def betaHost : Host where
  lexical := {
    conversions := ⟨fun _ _ => none⟩
    typeName _ _ := none
    termName localScope label := if label = 7 then some (seven localScope) else none
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private def betaSample : CutSource exampleScope exampleDecls :=
  .pathApply (.pathAbstract (.name 7)) .bottom

private def betaExpected : CutSource exampleScope exampleDecls :=
  .cut (SubstitutionContext.singleDimension exampleDecls .bottom) (.name 7)

#guard (selectBetaHeadRoot betaHost betaSample).isSome
#guard (normalizeBetaHeads betaHost betaSample).normal.reductionWeight == 2

theorem computedPath_without_registry :
    (normalizeBetaHeads betaHost betaSample).normal = betaExpected ∧
      ∀ receiver, (compile betaHost betaExpected).bind (ParameterSurface.infer receiver) =
        (compile betaHost betaSample).bind (ParameterSurface.infer receiver) := by
  have result : (normalizeBetaHeads betaHost betaSample).normal = betaExpected := by
    unfold normalizeBetaHeads
    refine (congrArg FinishedReduction.normal
      (normalizeWith.eq_def (betaHeadSelector betaHost) (fun move => principalRules_decrease betaHost move.1)
        betaSample)).trans ?_
    exact normalizeWith_fixed (betaHeadSelector betaHost) _
      ((RootSelector.locate_none_iff (betaHeadSelector betaHost) betaExpected).mp rfl)
  exact ⟨result, fun receiver => result ▸ normalizeBetaHeads_compile betaHost betaSample receiver⟩

end BetaBranchExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
