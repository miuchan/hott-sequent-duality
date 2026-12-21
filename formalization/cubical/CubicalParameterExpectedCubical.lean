import CubicalParameterExpectedType
import CubicalParameterDecoratedPathEta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ExpectedType

open DependentPaths (Ambient BoundaryMatches Endpoints endpointSite endpointsOfGenericLine
  endpointsOfGenericLine_recovers formPath genericSite pathType)
open FormationCompiler (Derivation)
open Russell.UATransport (intervalProduct)

variable {context : Presheaf.{0}} {scope : Telescope context count}

/-- A canonical expected Path carries the actual ambient family and
both endpoint sections in their specified fibres. -/
inductive StandardPathHead : ExpectedType context → Type 1
  | formed {ambient : Ambient context} (form : Derivation (intervalProduct context) ambient)
      (ends : Endpoints ambient) : StandardPathHead ⟨pathType ends, formPath form ends⟩

/-- Accept a native Path head when its actual line lies over the
generic interval. In this case the recovered canonical formation is
equal to the supplied native formation, including both endpoints. -/
def StandardPathHead.ofGeneric {ambient : Ambient context} (form : Derivation _ ambient)
    (line : PathLine context ambient.family.projection)
    (generic : ∀ {d} (site : context.At d), line.line site = genericSite context site) :
    StandardPathHead ⟨line.fibrant ambient.kan, .path form line⟩ :=
  let ends := endpointsOfGenericLine line generic
  let same := congrArg (fun shape : PathLine context ambient.family.projection =>
    (⟨shape.fibrant ambient.kan, .path form shape⟩ : ExpectedType context))
    (endpointsOfGenericLine_recovers line generic)
  same ▸ .formed form ends

abbrev PathBodyCheck (scope : Telescope context count) :=
  (ambient : ExpectedType (intervalProduct context)) → Option (SurfaceAt (.dimension scope) ambient.form)

abbrev PathBoundaryTests (context : Presheaf.{0}) :=
  (ambient : Ambient context) → DependentPaths.BoundaryCheck ambient

abbrev OptionalPathBoundaryTests (context : Presheaf.{0}) :=
  (ambient : Ambient context) → Option (DependentPaths.BoundaryCheck ambient)

def introducePath {ambient : Ambient context} (form : Derivation _ ambient) (ends : Endpoints ambient)
    (body : SurfaceAt (.dimension scope) form) (fits : BoundaryMatches body.member ends) :
    SurfaceAt scope (formPath form ends) :=
  ⟨_, .pathAbstractAt (fun side => .given (.pull form (endpointSite context side)) (ends side)) body.term fits,
    by
      change formPath body.term.read.formation ends = formPath form ends
      rw [body.formation]⟩

theorem introducePath_tree {ambient : Ambient context} (form : Derivation _ ambient) (ends : Endpoints ambient)
    (body : SurfaceAt (.dimension scope) form) (fits : BoundaryMatches body.member ends) :
    (introducePath form ends body fits).term.ruleTree =
      .node .pathAt [.node .leaf [], .node .leaf [], body.term.ruleTree] := rfl

def checkPathBoundary {ambient : Ambient context} (form : Derivation _ ambient) (ends : Endpoints ambient)
    (body : SurfaceAt (.dimension scope) form) (boundary : DependentPaths.BoundaryCheck ambient) :
    Option (SurfaceAt scope (formPath form ends)) :=
  if matched : boundary.test body.member ends = true then
    some (introducePath form ends body ((boundary.exact _ _).mp matched))
  else none

/-- A canonical lexical Path supplies this head directly. Check its
body under the bound dimension, then check both declared endpoints. -/
def StandardPathHead.checkOptional {expected : ExpectedType context} (head : StandardPathHead expected)
    (body : PathBodyCheck scope) (tests : OptionalPathBoundaryTests context) : Option (SurfaceAt scope expected.form) :=
  match head with
  | .formed (ambient := ambient) form ends => do
    let checked ← body ⟨ambient, form⟩
    match tests ambient with
    | none => none
    | some boundary => checkPathBoundary form ends checked boundary

def StandardPathHead.check {expected : ExpectedType context} (head : StandardPathHead expected)
    (body : PathBodyCheck scope) (tests : PathBoundaryTests context) : Option (SurfaceAt scope expected.form) :=
  head.checkOptional body (fun ambient => some (tests ambient))

theorem StandardPathHead.checkOptional_formed_exact {ambient : Ambient context} (form : Derivation _ ambient)
    (ends : Endpoints ambient) (body : PathBodyCheck scope) (tests : OptionalPathBoundaryTests context)
    (result : SurfaceAt scope (formPath form ends)) :
    (StandardPathHead.formed form ends).checkOptional body tests = some result ↔
      ∃ checked boundary, body ⟨ambient, form⟩ = some checked ∧ tests ambient = some boundary ∧
        ∃ fits : BoundaryMatches checked.member ends, introducePath form ends checked fits = result := by
  unfold StandardPathHead.checkOptional
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨checked, read, found⟩
    cases selected : tests ambient with
    | none =>
      rw [selected] at found
      cases found
    | some boundary =>
      rw [selected] at found
      change checkPathBoundary form ends checked boundary = some result at found
      unfold checkPathBoundary at found
      by_cases accepted : boundary.test checked.member ends = true
      · rw [dite_eq_left accepted] at found
        exact ⟨checked, boundary, read, rfl, (boundary.exact _ _).mp accepted, Option.some.inj found⟩
      · rw [dite_eq_right accepted] at found
        cases found
  · rintro ⟨checked, boundary, read, selected, fit, rfl⟩
    refine ⟨checked, read, ?_⟩
    rw [selected]
    change checkPathBoundary form ends checked boundary = some (introducePath form ends checked fit)
    unfold checkPathBoundary
    rw [dite_eq_left ((boundary.exact _ _).mpr fit)]

theorem StandardPathHead.check_formed_exact {ambient : Ambient context} (form : Derivation _ ambient)
    (ends : Endpoints ambient) (body : PathBodyCheck scope) (tests : PathBoundaryTests context)
    (result : SurfaceAt scope (formPath form ends)) :
    (StandardPathHead.formed form ends).check body tests = some result ↔
      ∃ checked, body ⟨ambient, form⟩ = some checked ∧
        ∃ fits : BoundaryMatches checked.member ends, introducePath form ends checked fits = result := by
  simpa [StandardPathHead.check] using checkOptional_formed_exact form ends body (fun family => some (tests family)) result

/-- The checker recognizes a canonical visible Path first. If a
recognizer exposes one only after rebuilding, its stored comparison
restores the exact expected formation without a registry query. -/
def checkPathOptional (expected : ExpectedType context)
    (recognize : (goal : ExpectedType context) → Option (StandardPathHead goal))
    (body : PathBodyCheck scope) (tests : OptionalPathBoundaryTests context) : Option (SurfaceAt scope expected.form) :=
  match recognize expected with
  | some head => head.checkOptional body tests
  | none =>
    let rebuilt := expected.rebuilt
    (recognize ⟨rebuilt.type, rebuilt.form⟩).bind fun head =>
      (head.checkOptional body tests).map rebuilt.restore

def checkPath (expected : ExpectedType context)
    (recognize : (goal : ExpectedType context) → Option (StandardPathHead goal))
    (body : PathBodyCheck scope) (tests : PathBoundaryTests context) : Option (SurfaceAt scope expected.form) :=
  expected.checkPathOptional recognize body (fun ambient => some (tests ambient))

theorem checkPathOptional_visible (expected : ExpectedType context)
    (recognize : (goal : ExpectedType context) → Option (StandardPathHead goal))
    (body : PathBodyCheck scope) (tests : OptionalPathBoundaryTests context)
    {head : StandardPathHead expected} (visible : recognize expected = some head) :
    expected.checkPathOptional recognize body tests = head.checkOptional body tests := by
  rw [checkPathOptional, visible]

theorem checkPath_visible (expected : ExpectedType context)
    (recognize : (goal : ExpectedType context) → Option (StandardPathHead goal))
    (body : PathBodyCheck scope) (tests : PathBoundaryTests context)
    {head : StandardPathHead expected} (visible : recognize expected = some head) :
    expected.checkPath recognize body tests = head.check body tests := by
  rw [checkPath, checkPathOptional, visible]
  rfl

theorem checkPathOptional_rebuilt (expected : ExpectedType context)
    (recognize : (goal : ExpectedType context) → Option (StandardPathHead goal))
    (body : PathBodyCheck scope) (tests : OptionalPathBoundaryTests context) (hidden : recognize expected = none)
    {head : StandardPathHead ⟨expected.rebuilt.type, expected.rebuilt.form⟩}
    (visible : recognize ⟨expected.rebuilt.type, expected.rebuilt.form⟩ = some head) :
    expected.checkPathOptional recognize body tests = (head.checkOptional body tests).map expected.rebuilt.restore := by
  rw [checkPathOptional, hidden]
  dsimp only
  rw [visible]
  rfl

theorem checkPath_rebuilt (expected : ExpectedType context)
    (recognize : (goal : ExpectedType context) → Option (StandardPathHead goal))
    (body : PathBodyCheck scope) (tests : PathBoundaryTests context) (hidden : recognize expected = none)
    {head : StandardPathHead ⟨expected.rebuilt.type, expected.rebuilt.form⟩}
    (visible : recognize ⟨expected.rebuilt.type, expected.rebuilt.form⟩ = some head) :
    expected.checkPath recognize body tests = (head.check body tests).map expected.rebuilt.restore :=
  checkPathOptional_rebuilt expected recognize body (fun ambient => some (tests ambient)) hidden visible

inductive GlueHead : ExpectedType context → Type 1
  | formed (formed : DependentGlue.Formation context) : GlueHead ⟨formed.type, formed.tree⟩

def visibleGlue : (goal : ExpectedType context) → Option (GlueHead goal)
  | ⟨_, .glue (input := input) base part extension⟩ => some (.formed ⟨input, base, part, extension⟩)
  | _ => none

abbrev GlueBaseCheck (scope : Telescope context count) :=
  (goal : ExpectedType context) → Option (SurfaceAt scope goal.form)

abbrev GlueFaceCheck (scope : Telescope context count) :=
  (face : Face context) → (goal : ExpectedType face.context) → Option (SurfaceAt (.face scope face) goal.form)

abbrev GlueBoundaryTests (context : Presheaf.{0}) :=
  (input : DisplayedGlueInput.{0} context) → DependentGlue.BoundaryCheck input

abbrev OptionalGlueBoundaryTests (context : Presheaf.{0}) :=
  (input : DisplayedGlueInput.{0} context) → Option (DependentGlue.BoundaryCheck input)

def introduceGlue (formed : DependentGlue.Formation context) (base : SurfaceAt scope formed.base)
    (part : SurfaceAt (.face scope formed.input.face) formed.part)
    (agreement : DependentGlue.Compatible formed.input base.member part.member) : SurfaceAt scope formed.tree :=
  ⟨_, .glue formed base.term part.term agreement, rfl⟩

theorem introduceGlue_tree (formed : DependentGlue.Formation context) (base : SurfaceAt scope formed.base)
    (part : SurfaceAt (.face scope formed.input.face) formed.part)
    (agreement : DependentGlue.Compatible formed.input base.member part.member) :
    (introduceGlue formed base part agreement).term.ruleTree = .node .glue [base.term.ruleTree, part.term.ruleTree] := rfl

def checkGlueBoundary (formed : DependentGlue.Formation context) (base : SurfaceAt scope formed.base)
    (part : SurfaceAt (.face scope formed.input.face) formed.part) (boundary : DependentGlue.BoundaryCheck formed.input) :
    Option (SurfaceAt scope formed.tree) :=
  if matched : boundary.test base.member part.member = true then
    some (introduceGlue formed base part ((boundary.exact _ _).mp matched))
  else none

def GlueHead.checkOptional {expected : ExpectedType context} (head : GlueHead expected) (base : GlueBaseCheck scope)
    (face : GlueFaceCheck scope) (tests : OptionalGlueBoundaryTests context) : Option (SurfaceAt scope expected.form) :=
  match head with
  | .formed glueForm => do
    let whole ← base ⟨glueForm.input.base, glueForm.base⟩
    let part ← face glueForm.input.face ⟨glueForm.input.part, glueForm.part⟩
    match tests glueForm.input with
    | none => none
    | some boundary => checkGlueBoundary glueForm whole part boundary

def GlueHead.check {expected : ExpectedType context} (head : GlueHead expected) (base : GlueBaseCheck scope)
    (face : GlueFaceCheck scope) (tests : GlueBoundaryTests context) : Option (SurfaceAt scope expected.form) :=
  head.checkOptional base face (fun input => some (tests input))

theorem GlueHead.checkOptional_formed_exact (formed : DependentGlue.Formation context) (base : GlueBaseCheck scope)
    (face : GlueFaceCheck scope) (tests : OptionalGlueBoundaryTests context) (result : SurfaceAt scope formed.tree) :
    (GlueHead.formed formed).checkOptional base face tests = some result ↔
      ∃ whole part boundary, base ⟨formed.input.base, formed.base⟩ = some whole ∧
        face formed.input.face ⟨formed.input.part, formed.part⟩ = some part ∧ tests formed.input = some boundary ∧
        ∃ fit : DependentGlue.Compatible formed.input whole.member part.member,
          introduceGlue formed whole part fit = result := by
  unfold GlueHead.checkOptional
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨whole, wholeRead, part, partRead, found⟩
    cases selected : tests formed.input with
    | none =>
      rw [selected] at found
      cases found
    | some boundary =>
      rw [selected] at found
      change checkGlueBoundary formed whole part boundary = some result at found
      unfold checkGlueBoundary at found
      by_cases accepted : boundary.test whole.member part.member = true
      · rw [dite_eq_left accepted] at found
        exact ⟨whole, part, boundary, wholeRead, partRead, rfl, (boundary.exact _ _).mp accepted, Option.some.inj found⟩
      · rw [dite_eq_right accepted] at found
        cases found
  · rintro ⟨whole, part, boundary, wholeRead, partRead, selected, fit, rfl⟩
    refine ⟨whole, wholeRead, part, partRead, ?_⟩
    rw [selected]
    change checkGlueBoundary formed whole part boundary = some (introduceGlue formed whole part fit)
    unfold checkGlueBoundary
    rw [dite_eq_left ((boundary.exact _ _).mpr fit)]

theorem GlueHead.check_formed_exact (formed : DependentGlue.Formation context) (base : GlueBaseCheck scope)
    (face : GlueFaceCheck scope) (tests : GlueBoundaryTests context) (result : SurfaceAt scope formed.tree) :
    (GlueHead.formed formed).check base face tests = some result ↔
      ∃ whole part, base ⟨formed.input.base, formed.base⟩ = some whole ∧
        face formed.input.face ⟨formed.input.part, formed.part⟩ = some part ∧
        ∃ fit : DependentGlue.Compatible formed.input whole.member part.member,
          introduceGlue formed whole part fit = result := by
  simpa [GlueHead.check] using checkOptional_formed_exact formed base face (fun input => some (tests input)) result

/-- The expected Glue formation selects the actual base, whole face
scope, and extension. Only the checked compatibility can assemble it. -/
def checkGlueOptional (expected : ExpectedType context) (base : GlueBaseCheck scope)
    (face : GlueFaceCheck scope) (tests : OptionalGlueBoundaryTests context) : Option (SurfaceAt scope expected.form) :=
  match visibleGlue expected with
  | some head => head.checkOptional base face tests
  | none =>
    let rebuilt := expected.rebuilt
    (visibleGlue ⟨rebuilt.type, rebuilt.form⟩).bind fun head =>
      (head.checkOptional base face tests).map rebuilt.restore

def checkGlue (expected : ExpectedType context) (base : GlueBaseCheck scope)
    (face : GlueFaceCheck scope) (tests : GlueBoundaryTests context) : Option (SurfaceAt scope expected.form) :=
  expected.checkGlueOptional base face (fun input => some (tests input))

theorem checkGlueOptional_formed (formed : DependentGlue.Formation context) (base : GlueBaseCheck scope)
    (face : GlueFaceCheck scope) (tests : OptionalGlueBoundaryTests context) :
    checkGlueOptional ⟨formed.type, formed.tree⟩ base face tests = (GlueHead.formed formed).checkOptional base face tests := by
  cases formed
  rfl

theorem checkGlue_formed (formed : DependentGlue.Formation context) (base : GlueBaseCheck scope)
    (face : GlueFaceCheck scope) (tests : GlueBoundaryTests context) :
    checkGlue ⟨formed.type, formed.tree⟩ base face tests = (GlueHead.formed formed).check base face tests := by
  cases formed
  rfl

theorem checkGlueOptional_rebuilt (expected : ExpectedType context) (base : GlueBaseCheck scope)
    (face : GlueFaceCheck scope) (tests : OptionalGlueBoundaryTests context) (hidden : visibleGlue expected = none)
    {head : GlueHead ⟨expected.rebuilt.type, expected.rebuilt.form⟩}
    (visible : visibleGlue ⟨expected.rebuilt.type, expected.rebuilt.form⟩ = some head) :
    expected.checkGlueOptional base face tests = (head.checkOptional base face tests).map expected.rebuilt.restore := by
  rw [checkGlueOptional, hidden]
  dsimp only
  rw [visible]
  rfl

theorem checkGlue_rebuilt (expected : ExpectedType context) (base : GlueBaseCheck scope)
    (face : GlueFaceCheck scope) (tests : GlueBoundaryTests context) (hidden : visibleGlue expected = none)
    {head : GlueHead ⟨expected.rebuilt.type, expected.rebuilt.form⟩}
    (visible : visibleGlue ⟨expected.rebuilt.type, expected.rebuilt.form⟩ = some head) :
    expected.checkGlue base face tests = (head.check base face tests).map expected.rebuilt.restore :=
  checkGlueOptional_rebuilt expected base face (fun input => some (tests input)) hidden visible

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ExpectedType
