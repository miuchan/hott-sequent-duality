import CubicalLexicalDirectRootRules
import CubicalLexicalDirectDerivedParameters
import CubicalParameterFullWallSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open CutBoundary (FullWall KanOperands KanPremises fullWallTarget upperWallCut upperWallFrame)
open DependentPaths (endpointSite)
open FormationCompiler (Derivation)
open Russell.UATransport (intervalProduct)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope}

/-- Reconstruct all proof-producing premises from the actual finite
operand checks. The only boundary test is the one offered to ordinary
elaboration by the given host. -/
def checkKanPremises (host : LexicalHost) (ambient : Lexical.TypeReading (intervalProduct context))
    (cap : SurfaceReading scope) (operands : KanOperands scope) :
    Option (KanPremises host ambient cap operands) := do
  let lower ← (cap.coerce host.conversions (.pull ambient.expected.form (endpointSite context false))).attach
  let walls ← (allTable (operands.checkAt host.conversions ambient.expected.form)).attach
  match (host.kanBoundary operands.faces ambient.expected.type).attach with
  | none => none
  | some boundary =>
    if fits : boundary.val.test lower.val.member (fun i => (walls.val i).member) = true then
      some ⟨lower.val, walls.val, lower.property, fun i => allTable_get walls.property i,
        boundary.val, boundary.property, (boundary.val.exact _ _).mp fits⟩
    else none

theorem checkKanPremises_complete {host : LexicalHost} {ambient : Lexical.TypeReading (intervalProduct context)}
    {cap : SurfaceReading scope} {operands : KanOperands scope} (checked : KanPremises host ambient cap operands) :
    checkKanPremises host ambient cap operands = some checked := by
  have allChecked := allTable_complete _ checked.walls checked.wallsChecked
  have valid := (checked.boundary.exact _ _).mpr checked.fits
  unfold checkKanPremises
  rw [Option.attach_eq_some _ ⟨checked.lower, checked.capChecked⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.walls, allChecked⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.boundary, checked.offered⟩]
  simp only [dite_eq_left valid]

theorem checkKanPremises_result (host : LexicalHost) (ambient : Lexical.TypeReading (intervalProduct context))
    (cap : SurfaceReading scope) (operands : KanOperands scope) :
    (checkKanPremises host ambient cap operands).map KanPremises.result =
      CutBoundary.compose host ambient cap operands := by
  cases checked : checkKanPremises host ambient cap operands with
  | none =>
    cases found : CutBoundary.compose host ambient cap operands with
    | none => rfl
    | some result =>
      obtain ⟨witness, _⟩ := (CutBoundary.compose_exact _ _ _ _ _).mp found
      rw [checkKanPremises_complete witness] at checked
      cases checked
  | some witness =>
    exact ((CutBoundary.compose_exact _ _ _ _ _).mpr ⟨witness, rfl⟩).symm

variable {arity : Nat} {family : Expr .formation count (scope.dimensionCount + 1)}
variable {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {walls : ∀ i, WallSource (decls := decls) guards i}

/-- A checked written Kan head keeps the readings and the original
actual operand derivations, including the whole indexed walls. -/
structure CheckedKanHead (host : Host) (family : Expr .formation count (scope.dimensionCount + 1))
    (cap : CutSource scope decls) (guards : Fin arity → WrittenFace scope)
    (walls : ∀ i, WallSource (decls := decls) guards i) where
  ambient : Lexical.TypeReading (intervalProduct context)
  lower : SurfaceReading scope
  sides : ∀ i, SurfaceReading (.dimension (.face scope (guards i).interpret.face))
  familyAt : Forms host scope.dimension decls.dimensionExtension family ambient
  capAt : Derives host cap lower
  wallsAt : ∀ i, Derives host (walls i) (sides i)
  boundary : KanPremises host.lexical ambient lower ⟨arity, guards, sides⟩

def checkKanHead (host : Host) (family : Expr .formation count (scope.dimensionCount + 1))
    (cap : CutSource scope decls) (guards : Fin arity → WrittenFace scope)
    (walls : ∀ i, WallSource (decls := decls) guards i) :
    Option (CheckedKanHead host family cap guards walls) := do
  let ambient ← (infer host scope.dimension decls.dimensionExtension family).attach
  let lower ← (eliminate host cap).attach
  let sides ← (allTable (fun i => eliminate host (walls i))).attach
  let boundary ← checkKanPremises host.lexical ambient.val lower.val ⟨arity, guards, sides.val⟩
  return ⟨ambient.val, lower.val, sides.val, (infer_iff _ _ _ _ _).mp ambient.property,
    eliminate_reflects host cap lower.val lower.property,
    fun i => eliminate_reflects host (walls i) (sides.val i) (allTable_get sides.property i), boundary⟩

theorem checkKanHead_complete {host : Host} (head : CheckedKanHead host family cap guards walls) :
    checkKanHead host family cap guards walls = some head := by
  have allChecked := allTable_complete _ head.sides (fun i => (head.wallsAt i).accepts)
  unfold checkKanHead
  rw [Option.attach_eq_some _ ⟨head.ambient, head.familyAt.accepts⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨head.lower, head.capAt.accepts⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨head.sides, allChecked⟩]
  simp only [Option.bind_some, checkKanPremises_complete head.boundary]
  cases head
  rfl

theorem checkKanHead_result (host : Host) (family : Expr .formation count (scope.dimensionCount + 1))
    (cap : CutSource scope decls) (guards : Fin arity → WrittenFace scope)
    (walls : ∀ i, WallSource (decls := decls) guards i) :
    (checkKanHead host family cap guards walls).map (fun head => head.boundary.result) =
      eliminate host (.compose family cap guards walls) := by
  cases checked : checkKanHead host family cap guards walls with
  | none =>
    cases found : eliminate host (.compose family cap guards walls) with
    | none => rfl
    | some result =>
      have derived := eliminate_reflects host (.compose family cap guards walls) result found
      cases derived with
      | compose ambientAt capAt wallAt boundary =>
        have checks := checkKanHead_complete ⟨_, _, _, ambientAt, capAt, wallAt, boundary⟩
        rw [checks] at checked
        cases checked
  | some head => exact (Derives.compose head.familyAt head.capAt head.wallsAt head.boundary).accepts.symm

/-- The finite search tests exactly the two literal native equalities
used by the existing root rule. Hosts may implement them using an
effective catalogue. In particular the isomorphism test compares the
actual offered conversion, not merely the existence of an iso. -/
structure KanRootTests (host : Host) where
  matchFormation : ∀ {localContext : Presheaf.{0}} (actual goal : ExpectedType localContext),
    Decidable (actual = goal)
  matchOffer : ∀ {localContext : Presheaf.{0}} {before after : ScheduledRussellProducts.Small localContext}
    (source : Derivation localContext before) (target : Derivation localContext after)
    (wanted : FibrantIso before after), Decidable (host.lexical.conversions.query source target = some wanted)

structure AnnotationAt (host : Host) (scope : Telescope context count) (decls : VariableDeclarations scope)
    (written : Expr .formation count scope.dimensionCount) (goal : ExpectedType context) where
  metadata : Option (ExpectedType.StandardPathHead goal)
  accepts : Forms host scope decls written ⟨goal, metadata⟩

def KanRootTests.checkAnnotation {host : Host} (tests : KanRootTests host)
    (scope : Telescope context count) (decls : VariableDeclarations scope)
    (written : Expr .formation count scope.dimensionCount) (goal : ExpectedType context) :
    Option (AnnotationAt host scope decls written goal) := do
  let result ← (infer host scope decls written).attach
  letI := tests.matchFormation result.val.expected goal
  if same : result.val.expected = goal then
    let formed := (infer_iff _ _ _ _ _).mp result.property
    let accepted : AnnotationAt host scope decls written result.val.expected :=
      ⟨result.val.canonicalPath, formed⟩
    some (same ▸ accepted)
  else none

theorem KanRootTests.checkAnnotation_complete {host : Host} (tests : KanRootTests host)
    {written : Expr .formation count scope.dimensionCount} {goal : ExpectedType context}
    (found : AnnotationAt host scope decls written goal) :
    tests.checkAnnotation scope decls written goal = some found := by
  unfold KanRootTests.checkAnnotation
  rw [Option.attach_eq_some _ ⟨⟨goal, found.metadata⟩, found.accepts.accepts⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases found
  rfl

structure KanAnnotations (scope : Telescope context count) where
  wall : Expr .formation count (scope.dimensionCount + 1)
  upper : Expr .formation count scope.dimensionCount

variable {host : Host}

private def selectedWallGoal (head : CheckedKanHead host family cap guards walls) (index : Fin arity) :
    ExpectedType (intervalProduct (guards index).interpret.face.context) :=
  ⟨_, .pull head.ambient.expected.form (guards index).interpret.includeInterval⟩

private def selectedUpperGoal (head : CheckedKanHead host family cap guards walls) : ExpectedType context :=
  ⟨_, .pull head.ambient.expected.form (endpointSite context true)⟩

private def selectedCutGoal (head : CheckedKanHead host family cap guards walls) (index : Fin arity)
    (full : FullWall (guards index)) : ExpectedType context :=
  ⟨_, .pull (selectedWallGoal head index).form (upperWallCut decls (guards index) full).geometry.map⟩

/-- Rechecked finite annotation alternatives retain the real scope of
the whole wall and its upper cut. -/
structure KanRootCertificate (head : CheckedKanHead host family cap guards walls)
    (index : Fin arity) (choice : KanAnnotations scope) where
  full : FullWall (guards index)
  wallAt : AnnotationAt host (.dimension (.face scope (guards index).interpret.face))
    (decls.faceExtension (guards index).interpret.face).dimensionExtension choice.wall (selectedWallGoal head index)
  upperAt : AnnotationAt host scope decls choice.upper (selectedUpperGoal head)
  offered : host.lexical.conversions.query (selectedCutGoal head index full).form (selectedUpperGoal head).form =
    some (upperWallFrame decls (guards index) full head.ambient.expected.type).identityIso

def KanRootCertificate.target {head : CheckedKanHead host family cap guards walls}
    {index : Fin arity} {choice : KanAnnotations scope} (found : KanRootCertificate head index choice) :
    CutSource scope decls :=
  fullWallTarget (guards index) found.full (walls index) choice.wall choice.upper

theorem KanRootCertificate.principal {head : CheckedKanHead host family cap guards walls}
    {index : Fin arity} {choice : KanAnnotations scope} (found : KanRootCertificate head index choice) :
    PrincipalRoot host (.compose family cap guards walls) found.target :=
  .kanFull head.familyAt head.capAt head.wallsAt head.boundary index found.full
    found.wallAt.accepts found.upperAt.accepts found.offered

/-- One row and annotation pair are checked without any supplied
fullness proof, operand derivation or principal-reduction witness. -/
def checkKanAlternative (generators : FiniteGenerators context) (tests : KanRootTests host)
    (head : CheckedKanHead host family cap guards walls) (index : Fin arity) (choice : KanAnnotations scope) :
    Option (KanRootCertificate head index choice) :=
  if visible : generators.fullTest (guards index).interpret = true then
    let full : FullWall (guards index) := (generators.fullTest_exact _).mp visible
    do
      let wall ← tests.checkAnnotation (.dimension (.face scope (guards index).interpret.face))
        (decls.faceExtension (guards index).interpret.face).dimensionExtension choice.wall (selectedWallGoal head index)
      let upper ← tests.checkAnnotation scope decls choice.upper (selectedUpperGoal head)
      let expected := (upperWallFrame decls (guards index) full head.ambient.expected.type).identityIso
      let source := (selectedCutGoal head index full).form
      let target := (selectedUpperGoal head).form
      @dite _ (host.lexical.conversions.query source target = some expected)
        (tests.matchOffer source target expected)
        (fun offered => some ⟨full, wall, upper, offered⟩) (fun _ => none)
  else none

theorem checkKanAlternative_complete (generators : FiniteGenerators context) (tests : KanRootTests host)
    {head : CheckedKanHead host family cap guards walls} {index : Fin arity} {choice : KanAnnotations scope}
    (cert : KanRootCertificate head index choice) :
    checkKanAlternative generators tests head index choice = some cert := by
  unfold checkKanAlternative
  rw [dite_eq_left ((generators.fullTest_exact _).mpr cert.full)]
  simp only [Option.bind_eq_bind, tests.checkAnnotation_complete cert.wallAt, Option.bind_some,
    tests.checkAnnotation_complete cert.upperAt]
  exact @dite_eq_left _ (tests.matchOffer (selectedCutGoal head index cert.full).form
    (selectedUpperGoal head).form (upperWallFrame decls (guards index) cert.full head.ambient.expected.type).identityIso)
    cert.offered _ _ _

/-- Try rows in their actual order and, for each row, the supplied
finite list of written annotation pairs. -/
def selectKanRoot (generators : FiniteGenerators context) (tests : KanRootTests host)
    (family : Expr .formation count (scope.dimensionCount + 1)) (cap : CutSource scope decls)
    (guards : Fin arity → WrittenFace scope) (walls : ∀ i, WallSource (decls := decls) guards i)
    (candidates : Fin arity → List (KanAnnotations scope)) :
    Option {target : CutSource scope decls // PrincipalRoot host (.compose family cap guards walls) target} := do
  let head ← checkKanHead host family cap guards walls
  (List.finRange arity).findSome? fun index =>
    (candidates index).findSome? fun choice =>
      (checkKanAlternative generators tests head index choice).map fun found =>
        ⟨found.target, found.principal⟩

/-- With a checked head, failure excludes exactly all admissible choices
in the advertised finite list. Rows outside the list supply no claim. -/
theorem selectKanRoot_none_iff {generators : FiniteGenerators context} {tests : KanRootTests host}
    (head : CheckedKanHead host family cap guards walls) (candidates : Fin arity → List (KanAnnotations scope)) :
    selectKanRoot generators tests family cap guards walls candidates = none ↔
      ∀ index choice, choice ∈ candidates index → ¬ Nonempty (KanRootCertificate head index choice) := by
  unfold selectKanRoot
  simp only [checkKanHead_complete head, Option.bind_eq_bind, Option.bind_some, List.findSome?_eq_none_iff,
    List.mem_finRange, true_implies, Option.map_eq_none_iff]
  constructor
  · intro missing index choice listed ⟨cert⟩
    have no := missing index choice listed
    rw [checkKanAlternative_complete generators tests cert] at no
    cases no
  · intro unavailable index choice listed
    cases found : checkKanAlternative generators tests head index choice with
    | none => rfl
    | some cert => exact False.elim (unavailable index choice listed ⟨cert⟩)

/-- Admissibility keeps the actual row and the particular listed
written pair that witness this finite-policy root. -/
def ListedKanRoot (family : Expr .formation count (scope.dimensionCount + 1)) (cap : CutSource scope decls)
    (guards : Fin arity → WrittenFace scope) (walls : ∀ i, WallSource (decls := decls) guards i)
    (candidates : Fin arity → List (KanAnnotations scope)) (target : CutSource scope decls) : Prop :=
  ∃ (head : CheckedKanHead host family cap guards walls) (index : Fin arity) (choice : KanAnnotations scope),
    choice ∈ candidates index ∧ ∃ cert : KanRootCertificate head index choice, target = cert.target

theorem ListedKanRoot.principal {candidates : Fin arity → List (KanAnnotations scope)} {target : CutSource scope decls}
    (eligible : ListedKanRoot (host := host) family cap guards walls candidates target) :
    PrincipalRoot host (.compose family cap guards walls) target := by
  obtain ⟨_, _, _, _, cert, rfl⟩ := eligible
  exact cert.principal

theorem selectKanRoot_listed {generators : FiniteGenerators context} {tests : KanRootTests host}
    {candidates : Fin arity → List (KanAnnotations scope)}
    {found : {target : CutSource scope decls // PrincipalRoot host (.compose family cap guards walls) target}}
    (picked : selectKanRoot generators tests family cap guards walls candidates = some found) :
    ListedKanRoot (host := host) family cap guards walls candidates found.val := by
  unfold selectKanRoot at picked
  change (checkKanHead host family cap guards walls).bind _ = some found at picked
  obtain ⟨head, _, accepted⟩ := Option.bind_eq_some_iff.mp picked
  obtain ⟨index, _, selected⟩ := List.exists_of_findSome?_eq_some accepted
  obtain ⟨choice, listed, decoded⟩ := List.exists_of_findSome?_eq_some selected
  obtain ⟨cert, _, exactTarget⟩ := Option.map_eq_some_iff.mp decoded
  exact ⟨head, index, choice, listed, cert, congrArg Subtype.val exactTarget.symm⟩

theorem selectKanRoot_exhausted {generators : FiniteGenerators context} {tests : KanRootTests host}
    {candidates : Fin arity → List (KanAnnotations scope)}
    (absent : selectKanRoot generators tests family cap guards walls candidates = none) :
    ∀ target, ¬ ListedKanRoot (host := host) family cap guards walls candidates target := by
  rintro target ⟨head, index, choice, listed, cert, _⟩
  exact (selectKanRoot_none_iff head candidates).mp absent index choice listed ⟨cert⟩

/-- A profile supplies a finite generator table where it applies and
an ordered set of annotation candidates for the actual written site.
The profile's reduction relation includes exactly the certified Kan
roots in those lists. -/
structure FiniteKanProfile (host : Host) where
  tests : KanRootTests host
  generators : ∀ {context : Presheaf.{0}} {count : Nat},
    Telescope context count → Option (FiniteGenerators context)
  candidates : ∀ {context : Presheaf.{0}} {count arity : Nat} (scope : Telescope context count),
    Expr .formation count (scope.dimensionCount + 1) →
    (Fin arity → WrittenFace scope) → Fin arity → List (KanAnnotations scope)

def FiniteKanProfile.moves (profile : FiniteKanProfile host) (first next : CutSource scope decls) : Prop :=
  match first with
  | .compose family cap guards walls =>
    (profile.generators scope).isSome = true ∧
      ListedKanRoot (host := host) family cap guards walls (profile.candidates scope family guards) next
  | _ => False

def FiniteKanProfile.relation (profile : FiniteKanProfile host) : RootRelation := ⟨profile.moves⟩

/-- The existing contextual traversal can now normalize this actual
finite-policy subsystem. No per-term root selection is supplied. -/
def FiniteKanProfile.next (profile : FiniteKanProfile host) :
    (term : CutSource scope decls) → Option {target : CutSource scope decls // profile.moves term target}
  | .compose family cap guards walls =>
    match (profile.generators scope).attach with
    | none => none
    | some generators =>
      (selectKanRoot generators.val profile.tests family cap guards walls
        (profile.candidates scope family guards)).attach.map fun picked =>
          ⟨picked.val.val, ⟨Option.isSome_iff_exists.mpr ⟨generators.val, generators.property⟩,
            selectKanRoot_listed picked.property⟩⟩
  | _ => none

theorem FiniteKanProfile.next_exhausted (profile : FiniteKanProfile host)
    (term : CutSource scope decls) (absent : profile.next term = none) : ∀ target, ¬ profile.moves term target := by
  cases term <;> first | exact fun _ impossible => impossible | skip
  rintro target ⟨available, listed⟩
  simp only [FiniteKanProfile.next] at absent
  obtain ⟨generators, exactGenerators⟩ := Option.isSome_iff_exists.mp available
  rw [Option.attach_eq_some _ ⟨generators, exactGenerators⟩] at absent
  simp only [Option.map_eq_none_iff, Option.attach_eq_none_iff] at absent
  rename_i family cap guards walls
  exact selectKanRoot_exhausted absent target listed

def FiniteKanProfile.selector (profile : FiniteKanProfile host) : RootSelector profile.relation where
  next := profile.next
  exhausted := profile.next_exhausted

theorem FiniteKanProfile.decreases (profile : FiniteKanProfile host) : RootDecreasing profile.relation := by
  intro localContext localCount localScope localDecls first next move
  cases first <;> first | exact False.elim move | skip
  exact principalRules_decrease host move.2.principal

theorem FiniteKanProfile.sound (profile : FiniteKanProfile host) : RootSound profile.relation host := by
  intro localContext localCount localScope localDecls first next move
  cases first <;> first | exact False.elim move | skip
  exact move.2.principal.toEquality

def FiniteKanProfile.normalize (profile : FiniteKanProfile host) (written : CutSource scope decls) :
    FinishedReduction profile.relation written :=
  normalizeWith profile.selector profile.decreases written

theorem FiniteKanProfile.normalize_observe (profile : FiniteKanProfile host) (written : CutSource scope decls) :
    observe host written = observe host (profile.normalize written).normal :=
  ((profile.normalize written).path.toEquality profile.sound).observe_eq

theorem FiniteKanProfile.normalize_compile (profile : FiniteKanProfile host) (written : CutSource scope decls)
    (receiver : Conversions) :
    (compile host written).bind (ParameterSurface.infer receiver) =
      (compile host (profile.normalize written).normal).bind (ParameterSurface.infer receiver) :=
  normalizeWith_compiler profile.selector profile.decreases profile.sound written receiver

section GeometryExample

open PresheafNat (terminal)

private abbrev axis := Telescope.dimension (Telescope.empty terminal)
private def axisGenerators := FiniteGenerators.terminal.interval
private def axisEnds := WrittenFace.ofScoped axis
  (.join (.literal (0 : Fin 1) false) (.literal (0 : Fin 1) true))
private def axisWhole := WrittenFace.ofScoped axis .top

-- The direct syntax preserves the distinction between endpoint coverage
-- and fullness on the open generic cube.
#guard !(axisGenerators.fullTest axisEnds.interpret)
#guard axisGenerators.fullTest axisWhole.interpret

end GeometryExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
