import CubicalLexicalJudgments

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open DependentPaths (Ambient BoundaryMatches Endpoints endpointSite formPath pathType)
open ExpectedType (PiView SigmaView StandardPathHead GlueHead)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}

private theorem pick_exact {Head : ExpectedType context → Type 1} {goal : ExpectedType context}
    (choices : Option (Introduction Head goal))
    (premise : ∀ {source}, Head source → Option (SurfaceAt scope source.form))
    (result : SurfaceAt scope goal.form) :
    choices.bind (fun chosen => (premise chosen.head).map chosen.site.finish) = some result ↔
      ∃ (source : ExpectedType context) (site : IntroductionSite goal source) (head : Head source)
        (actual : SurfaceAt scope source.form),
        choices = some ⟨source, site, head⟩ ∧ premise head = some actual ∧ site.finish actual = result := by
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨source, site, head⟩, selected, actual, checked, same⟩
    exact ⟨source, site, head, actual, selected, checked, same⟩
  · rintro ⟨source, site, head, actual, selected, checked, same⟩
    exact ⟨⟨source, site, head⟩, selected, actual, checked, same⟩

private theorem finish_direct_map {goal : ExpectedType context} (checked : Option (SurfaceAt scope goal.form)) :
    checked.map (IntroductionSite.direct (goal := goal)).finish = checked := by
  cases checked <;> rfl

private theorem lambda_choice (goal : ExpectedType context) (body : ExpectedType.LambdaPremise scope) :
    goal.checkLambda body = (choosePi goal).bind fun chosen =>
      (ExpectedType.checkLambdaAt chosen.head body).map chosen.site.finish := by
  rw [ExpectedType.checkLambda, choosePi]
  cases goal.selectPi with
  | none => rfl
  | some selected =>
    cases selected with
    | direct head => exact (finish_direct_map (ExpectedType.checkLambdaAt head body)).symm
    | rebuilt _ => rfl

private theorem pair_choice (goal : ExpectedType context) (left right : ExpectedType.OrdinaryPremise scope) :
    goal.checkPair left right = (chooseSigma goal).bind fun chosen =>
      (ExpectedType.checkPairAt chosen.head left right).map chosen.site.finish := by
  rw [ExpectedType.checkPair, chooseSigma]
  cases goal.selectSigma with
  | none => rfl
  | some selected =>
    cases selected with
    | direct head => exact (finish_direct_map (ExpectedType.checkPairAt head left right)).symm
    | rebuilt _ => rfl

private theorem path_choice (host : LexicalHost) (goal : TypeReading context)
    (body : ExpectedType.PathBodyCheck scope) :
    (match goal.canonicalPath with
    | some head => head.checkOptional body host.pathBoundary
    | none => goal.expected.checkPathOptional host.pathHead body host.pathBoundary) =
      (choosePath host goal).bind fun chosen => (chosen.head.checkOptional body host.pathBoundary).map chosen.site.finish := by
  unfold choosePath
  cases goal.canonicalPath with
  | some head => exact (finish_direct_map (head.checkOptional body host.pathBoundary)).symm
  | none =>
    change (goal.expected.checkPathOptional host.pathHead body host.pathBoundary) = _
    unfold ExpectedType.checkPathOptional
    cases host.pathHead goal.expected with
    | some head => exact (finish_direct_map (head.checkOptional body host.pathBoundary)).symm
    | none =>
      generalize chosen : host.pathHead ⟨goal.expected.rebuilt.type, goal.expected.rebuilt.form⟩ = picked
      have left : (let rebuilt := goal.expected.rebuilt
          (host.pathHead ⟨rebuilt.type, rebuilt.form⟩).bind fun head =>
            (head.checkOptional body host.pathBoundary).map rebuilt.restore) =
          picked.bind (fun head => (head.checkOptional body host.pathBoundary).map goal.expected.rebuilt.restore) := by
        dsimp only
        rw [chosen]
      change (let rebuilt := goal.expected.rebuilt
        (host.pathHead ⟨rebuilt.type, rebuilt.form⟩).bind fun head =>
          (head.checkOptional body host.pathBoundary).map rebuilt.restore) = _
      rw [left]
      cases picked <;> rfl

private theorem glue_choice (host : LexicalHost) (goal : ExpectedType context)
    (base : ExpectedType.GlueBaseCheck scope) (face : ExpectedType.GlueFaceCheck scope) :
    goal.checkGlueOptional base face host.glueBoundary =
      (chooseGlue goal).bind fun chosen => (chosen.head.checkOptional base face host.glueBoundary).map chosen.site.finish := by
  unfold chooseGlue ExpectedType.checkGlueOptional
  cases goal.visibleGlue with
  | some head => exact (finish_direct_map (head.checkOptional base face host.glueBoundary)).symm
  | none =>
    generalize chosen : ExpectedType.visibleGlue ⟨goal.rebuilt.type, goal.rebuilt.form⟩ = picked
    have left : (let rebuilt := goal.rebuilt
        (ExpectedType.visibleGlue ⟨rebuilt.type, rebuilt.form⟩).bind fun head =>
          (head.checkOptional base face host.glueBoundary).map rebuilt.restore) =
        picked.bind (fun head => (head.checkOptional base face host.glueBoundary).map goal.rebuilt.restore) := by
      dsimp only
      rw [chosen]
    change (let rebuilt := goal.rebuilt
      (ExpectedType.visibleGlue ⟨rebuilt.type, rebuilt.form⟩).bind fun head =>
        (head.checkOptional base face host.glueBoundary).map rebuilt.restore) = _
    rw [left]
    cases picked <;> rfl


/-- Checking a lambda chooses its actual product and checks the body
at the selected codomain under the corresponding declared binder. -/
theorem check_lambda_iff (host : LexicalHost) (scope : Telescope context count)
    (declarations : VariableDeclarations scope) (body : LexicalTerm (count + 1) scope.dimensionCount)
    (goal : TypeReading context) (result : SurfaceAt scope goal.expected.form) :
    checkWithDeclarations host scope declarations (.lambda body) goal = some result ↔
      ∃ (domain : Small context) (range : Small domain.family.total)
        (head : Derivation context domain) (tail : Derivation domain.family.total range)
        (site : IntroductionSite goal.expected ⟨domain.pi range, .pi head tail⟩)
        (inside : SurfaceAt (.term scope domain) tail),
        choosePi goal.expected = some ⟨_, site, .formed head tail⟩ ∧
        checkWithDeclarations host (.term scope domain) (declarations.termExtension head) body
          ⟨⟨_, tail⟩, none⟩ = some inside ∧
        site.finish (ExpectedType.lambdaResult head inside) = result := by
  let premise : ExpectedType.LambdaPremise scope := fun {domain} {_} head tail =>
    checkWithDeclarations host (.term scope domain) (declarations.termExtension head) body ⟨⟨_, tail⟩, none⟩
  rw [checkWithDeclarations.eq_def]
  change goal.expected.checkLambda premise = some result ↔ _
  rw [lambda_choice]
  let atHead : ∀ {source}, PiHead source → Option (SurfaceAt scope source.form) :=
    fun view => ExpectedType.checkLambdaAt view premise
  change ((choosePi goal.expected).bind fun chosen => (atHead chosen.head).map chosen.site.finish) = some result ↔ _
  rw [pick_exact (choosePi goal.expected) atHead result]
  constructor
  · rintro ⟨⟨_, _⟩, site, view, localRead, selected, checked, finish⟩
    cases view with
    | formed head tail =>
      obtain ⟨inside, reported, rfl⟩ := (ExpectedType.checkLambdaAt_exact head tail premise localRead).mp checked
      exact ⟨_, _, head, tail, site, inside, selected, reported, finish⟩
  · rintro ⟨domain, range, head, tail, site, inside, selected, checked, finish⟩
    exact ⟨⟨domain.pi range, .pi head tail⟩, site, .formed head tail, _, selected,
      (ExpectedType.checkLambdaAt_exact head tail premise _).mpr ⟨inside, checked, rfl⟩, finish⟩

/-- The actual first member selects the fibre at which the right
operand is checked. The existential retains both checked operands. -/
theorem check_pair_iff (host : LexicalHost) (scope : Telescope context count)
    (declarations : VariableDeclarations scope) (lhs rhs : LexicalTerm count scope.dimensionCount)
    (goal : TypeReading context) (result : SurfaceAt scope goal.expected.form) :
    checkWithDeclarations host scope declarations (.pair lhs rhs) goal = some result ↔
      ∃ (domain : Small context) (range : Small domain.family.total)
        (head : Derivation context domain) (tail : Derivation domain.family.total range)
        (site : IntroductionSite goal.expected ⟨domain.sigma range, .sigma head tail⟩)
        (first : SurfaceAt scope head) (second : SurfaceAt scope (.pull tail first.member.member)),
        chooseSigma goal.expected = some ⟨_, site, .formed head tail⟩ ∧
        checkWithDeclarations host scope declarations lhs ⟨⟨_, head⟩, none⟩ = some first ∧
        checkWithDeclarations host scope declarations rhs ⟨⟨_, .pull tail first.member.member⟩, none⟩ = some second ∧
        site.finish (ExpectedType.pairResult tail first second) = result := by
  let left : ExpectedType.OrdinaryPremise scope :=
    fun form => checkWithDeclarations host scope declarations lhs ⟨⟨_, form⟩, none⟩
  let right : ExpectedType.OrdinaryPremise scope :=
    fun form => checkWithDeclarations host scope declarations rhs ⟨⟨_, form⟩, none⟩
  rw [checkWithDeclarations.eq_def]
  change goal.expected.checkPair left right = some result ↔ _
  rw [pair_choice]
  let atHead : ∀ {source}, SigmaHead source → Option (SurfaceAt scope source.form) :=
    fun view => ExpectedType.checkPairAt view left right
  change ((chooseSigma goal.expected).bind fun chosen => (atHead chosen.head).map chosen.site.finish) = some result ↔ _
  rw [pick_exact (chooseSigma goal.expected) atHead result]
  constructor
  · rintro ⟨⟨_, _⟩, site, view, localRead, selected, checked, finish⟩
    cases view with
    | formed head tail =>
      obtain ⟨first, readLeft, second, readRight, rfl⟩ :=
        (ExpectedType.checkPairAt_exact head tail left right localRead).mp checked
      exact ⟨_, _, head, tail, site, first, second, selected, readLeft, readRight, finish⟩
  · rintro ⟨domain, range, head, tail, site, first, second, selected, readLeft, readRight, finish⟩
    exact ⟨⟨domain.sigma range, .sigma head tail⟩, site, .formed head tail, _, selected,
      (ExpectedType.checkPairAt_exact head tail left right _).mpr ⟨first, readLeft, second, readRight, rfl⟩, finish⟩

/-- Path abstraction uses the chosen canonical line, a checked body
under its interval binder and a reflected match at both endpoints. -/
theorem check_pathAbstract_iff (host : LexicalHost) (scope : Telescope context count)
    (declarations : VariableDeclarations scope) (body : LexicalTerm count (scope.dimensionCount + 1))
    (goal : TypeReading context) (result : SurfaceAt scope goal.expected.form) :
    checkWithDeclarations host scope declarations (.pathAbstract body) goal = some result ↔
      ∃ (ambient : Ambient context) (form : Derivation _ ambient) (ends : Endpoints ambient)
        (site : IntroductionSite goal.expected ⟨pathType ends, formPath form ends⟩)
        (inside : SurfaceAt (.dimension scope) form) (boundary : DependentPaths.BoundaryCheck ambient),
        choosePath host goal = some ⟨_, site, .formed form ends⟩ ∧
        checkWithDeclarations host (.dimension scope) declarations.dimensionExtension body ⟨⟨_, form⟩, none⟩ =
          some inside ∧ host.pathBoundary ambient = some boundary ∧
        ∃ fits : BoundaryMatches inside.member ends,
          site.finish (ExpectedType.introducePath form ends inside fits) = result := by
  let premise : ExpectedType.PathBodyCheck scope := fun localGoal =>
    checkWithDeclarations host (.dimension scope) declarations.dimensionExtension body ⟨localGoal, none⟩
  rw [checkWithDeclarations.eq_def]
  change (match goal.canonicalPath with
    | some visible => visible.checkOptional premise host.pathBoundary
    | none => goal.expected.checkPathOptional host.pathHead premise host.pathBoundary) = some result ↔ _
  rw [path_choice]
  let atHead : ∀ {source}, StandardPathHead source → Option (SurfaceAt scope source.form) :=
    fun selected => selected.checkOptional premise host.pathBoundary
  change ((choosePath host goal).bind fun chosen => (atHead chosen.head).map chosen.site.finish) = some result ↔ _
  rw [pick_exact (choosePath host goal) atHead result]
  constructor
  · rintro ⟨source, site, view, localRead, selected, checked, finish⟩
    cases view with
    | formed form ends =>
      obtain ⟨inside, boundary, readBody, chosenTest, fits, rfl⟩ :=
        (StandardPathHead.checkOptional_formed_exact form ends premise host.pathBoundary localRead).mp checked
      exact ⟨_, form, ends, site, inside, boundary, selected, readBody, chosenTest, fits, finish⟩
  · rintro ⟨_, form, ends, site, inside, boundary, selected, readBody, chosenTest, fits, finish⟩
    exact ⟨_, site, .formed form ends, _, selected,
      (StandardPathHead.checkOptional_formed_exact form ends premise host.pathBoundary _).mpr
        ⟨inside, boundary, readBody, chosenTest, fits, rfl⟩, finish⟩

/-- Glue checks both actual sites and the selected forward-compatibility
test, then restores the expected formation at the chosen site. -/
theorem check_glue_iff (host : LexicalHost) (scope : Telescope context count)
    (declarations : VariableDeclarations scope) (base part : LexicalTerm count scope.dimensionCount)
    (goal : TypeReading context) (result : SurfaceAt scope goal.expected.form) :
    checkWithDeclarations host scope declarations (.glue base part) goal = some result ↔
      ∃ (formed : DependentGlue.Formation context) (site : IntroductionSite goal.expected ⟨formed.type, formed.tree⟩)
        (whole : SurfaceAt scope formed.base) (localPart : SurfaceAt (.face scope formed.input.face) formed.part)
        (boundary : DependentGlue.BoundaryCheck formed.input),
        chooseGlue goal.expected = some ⟨_, site, .formed formed⟩ ∧
        checkWithDeclarations host scope declarations base ⟨⟨_, formed.base⟩, none⟩ = some whole ∧
        checkWithDeclarations host (.face scope formed.input.face) (declarations.faceExtension formed.input.face)
          part ⟨⟨_, formed.part⟩, none⟩ = some localPart ∧ host.glueBoundary formed.input = some boundary ∧
        ∃ fits : DependentGlue.Compatible formed.input whole.member localPart.member,
          site.finish (ExpectedType.introduceGlue formed whole localPart fits) = result := by
  let basePremise : ExpectedType.GlueBaseCheck scope := fun localGoal =>
    checkWithDeclarations host scope declarations base ⟨localGoal, none⟩
  let facePremise : ExpectedType.GlueFaceCheck scope := fun guard localGoal =>
    checkWithDeclarations host (.face scope guard) (declarations.faceExtension guard) part ⟨localGoal, none⟩
  rw [checkWithDeclarations.eq_def]
  change goal.expected.checkGlueOptional basePremise facePremise host.glueBoundary = some result ↔ _
  rw [glue_choice]
  let atHead : ∀ {source}, GlueHead source → Option (SurfaceAt scope source.form) :=
    fun selected => selected.checkOptional basePremise facePremise host.glueBoundary
  change ((chooseGlue goal.expected).bind fun chosen => (atHead chosen.head).map chosen.site.finish) = some result ↔ _
  rw [pick_exact (chooseGlue goal.expected) atHead result]
  constructor
  · rintro ⟨source, site, view, localRead, selected, checked, finish⟩
    cases view with
    | formed formed =>
      obtain ⟨whole, localPart, boundary, readBase, readPart, chosenTest, fits, rfl⟩ :=
        (GlueHead.checkOptional_formed_exact formed basePremise facePremise host.glueBoundary localRead).mp checked
      exact ⟨formed, site, whole, localPart, boundary, selected, readBase, readPart, chosenTest, fits, finish⟩
  · rintro ⟨formed, site, whole, localPart, boundary, selected, readBase, readPart, chosenTest, fits, finish⟩
    exact ⟨_, site, .formed formed, _, selected,
      (GlueHead.checkOptional_formed_exact formed basePremise facePremise host.glueBoundary _).mpr
        ⟨whole, localPart, boundary, readBase, readPart, chosenTest, fits, rfl⟩, finish⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
