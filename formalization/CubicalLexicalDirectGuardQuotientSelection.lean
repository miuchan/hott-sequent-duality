import CubicalLexicalDirectFiniteKanSelection
import CubicalLexicalDirectSyntaxDecode

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (FullWall fullWallTarget upperWallCut upperWallFrame)
open DependentPaths (endpointSite)

variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}
variable {host : Host}

/-- The whole context may be infinite. The listed finite probes
need only generate a quotient through which this guard factors. -/
structure GuardQuotient (guard : WrittenFace scope) where
  image : Presheaf.{0}
  probes : FiniteGenerators image
  projection : Map context image
  onto : ∀ {d} (site : image.At d), ∃ preimage : context.At d, projection.apply preimage = site
  exterior : DependentKan.Exterior image
  factors : ∀ {d} (site : context.At d), guard.interpret.face.holds site ↔ exterior.face.holds (projection.apply site)

namespace GuardQuotient

variable {guard : WrittenFace scope}

def test (quotient : GuardQuotient guard) : Bool := quotient.probes.fullTest quotient.exterior

theorem test_exact (quotient : GuardQuotient guard) : quotient.test = true ↔ FullWall guard := by
  rw [test, quotient.probes.fullTest_exact quotient.exterior]
  constructor
  · intro full d site
    exact (quotient.factors site).mpr (full (quotient.projection.apply site))
  · intro full d site
    obtain ⟨preimage, maps⟩ := quotient.onto site
    exact maps ▸ (quotient.factors preimage).mp (full preimage)

@[instance_reducible] def decides (quotient : GuardQuotient guard) : Decidable (FullWall guard) :=
  decidable_of_iff (quotient.test = true) quotient.test_exact

/-- The ordinary whole-context tests are a special case. -/
def sameContext (probes : FiniteGenerators context) (guard : WrittenFace scope) : GuardQuotient guard :=
  ⟨context, probes, Map.identityMap context, fun site => ⟨site, rfl⟩, guard.interpret, fun _ => Iff.rfl⟩

/-- Build the witness from the actual pullback of a finite-tested face. -/
def pull {image : Presheaf.{0}} (probes : FiniteGenerators image) (projection : Map context image)
    (onto : ∀ {d} (site : image.At d), ∃ preimage : context.At d, projection.apply preimage = site)
    (exterior : DependentKan.Exterior image) : GuardQuotient (WrittenFace.reflect scope (exterior.pull projection)) :=
  ⟨image, probes, projection, onto, exterior, fun site => by
    rw [WrittenFace.interpret_reflect]
    exact Iff.rfl⟩

end GuardQuotient

section Wall

variable {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
variable {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {walls : ∀ index, WallSource (decls := decls) guards index}

/-- Fullness is decided separately from elaboration. Both annotations
and the actual identity query of the upper wall are still rechecked. -/
def checkKanByGuard (tests : KanRootTests host)
    (head : CheckedKanHead host family cap guards walls) (index : Fin arity) (choice : KanAnnotations scope)
    (decides : Decidable (FullWall (guards index))) : Option (KanRootCertificate head index choice) :=
  letI := decides
  if full : FullWall (guards index) then do
    let wallGoal : ExpectedType _ := ⟨_, .pull head.ambient.expected.form (guards index).interpret.includeInterval⟩
    let upperGoal : ExpectedType context := ⟨_, .pull head.ambient.expected.form (endpointSite context true)⟩
    let wall ← tests.checkAnnotation (.dimension (.face scope (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension choice.wall wallGoal
    let upper ← tests.checkAnnotation scope decls choice.upper upperGoal
    let source := FormationCompiler.Derivation.pull wallGoal.form (upperWallCut decls (guards index) full).geometry.map
    let expected := (upperWallFrame decls (guards index) full head.ambient.expected.type).identityIso
    @dite _ _ (tests.matchOffer source upperGoal.form expected)
      (fun offered => some ⟨full, wall, upper, offered⟩) (fun _ => none)
  else none

theorem checkKanByGuard_complete (tests : KanRootTests host)
    {head : CheckedKanHead host family cap guards walls} {index : Fin arity} {choice : KanAnnotations scope}
    (decides : Decidable (FullWall (guards index))) (existsAt : KanRootCertificate head index choice) :
    checkKanByGuard tests head index choice decides = some existsAt := by
  unfold checkKanByGuard
  rw [@dite_eq_left (FullWall (guards index)) decides existsAt.full]
  have wallAt : tests.checkAnnotation (.dimension (.face scope (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension choice.wall
        ⟨_, .pull head.ambient.expected.form (guards index).interpret.includeInterval⟩ = some existsAt.wallAt :=
    tests.checkAnnotation_complete existsAt.wallAt
  have upperAt : tests.checkAnnotation scope decls choice.upper
        ⟨_, .pull head.ambient.expected.form (endpointSite context true)⟩ = some existsAt.upperAt :=
    tests.checkAnnotation_complete existsAt.upperAt
  simp only [Option.bind_eq_bind, wallAt, upperAt]
  exact @dite_eq_left _ (tests.matchOffer _ _ _) existsAt.offered _ _ _

/-- The new interface agrees literally with the old generator checker
on every finite-generated context. -/
theorem checkKanByGuard_original (generators : FiniteGenerators context) (tests : KanRootTests host)
    (head : CheckedKanHead host family cap guards walls) (index : Fin arity) (choice : KanAnnotations scope) :
    checkKanByGuard tests head index choice ((GuardQuotient.sameContext generators (guards index)).decides) =
      checkKanAlternative generators tests head index choice := by
  cases prior : checkKanAlternative generators tests head index choice with
  | some cert => exact checkKanByGuard_complete tests _ cert
  | none =>
    cases now : checkKanByGuard tests head index choice ((GuardQuotient.sameContext generators (guards index)).decides) with
    | none => rfl
    | some cert =>
      have got := checkKanAlternative_complete generators tests cert
      have impossible : (none : Option (KanRootCertificate head index choice)) = some cert := prior.symm.trans got
      cases impossible

end Wall

/-- Use the existing scope-aware written-code decoder to advertise
all wall and upper spellings below two actual syntax budgets. -/
def boundedKanAnnotations (scope : Telescope context n) (wallLimit upperLimit : Nat) : List (KanAnnotations scope) :=
  let wall := (List.range wallLimit).filterMap (SyntaxKey.decodeExprBodyNumber .formation n (scope.dimensionCount + 1))
  let upper := (List.range upperLimit).filterMap (SyntaxKey.decodeExprBodyNumber .formation n scope.dimensionCount)
  wall.flatMap (fun before => upper.map (fun after => ⟨before, after⟩))

theorem boundedKanAnnotations_complete {choice : KanAnnotations scope} {wallLimit upperLimit : Nat}
    (wall : (SyntaxKey.exprTree choice.wall).number < wallLimit)
    (upper : (SyntaxKey.exprTree choice.upper).number < upperLimit) :
    choice ∈ boundedKanAnnotations scope wallLimit upperLimit := by
  apply List.mem_flatMap.mpr
  refine ⟨choice.wall, List.mem_filterMap.mpr ⟨_, List.mem_range.mpr wall,
    SyntaxKey.decodeExprBodyNumber_encode choice.wall⟩, ?_⟩
  exact List.mem_map.mpr ⟨choice.upper,
    List.mem_filterMap.mpr ⟨_, List.mem_range.mpr upper, SyntaxKey.decodeExprBodyNumber_encode choice.upper⟩,
    by cases choice; rfl⟩

/-- An unavailable test leaves the guard outside the admitted family.
When available, it decides the exact fullness of the actual guard. -/
structure GuardedKanProfile (host : Host) where
  tests : KanRootTests host
  decideWall : ∀ {c : Presheaf.{0}} {k : Nat} {site : Telescope c k} (guard : WrittenFace site),
    Option (Decidable (FullWall guard))
  candidates : ∀ {c : Presheaf.{0}} {k arity : Nat} (site : Telescope c k)
    (_family : Expr .formation k (site.dimensionCount + 1)) (_guards : Fin arity → WrittenFace site),
    Fin arity → List (KanAnnotations site)

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host)

def moves : {c : Presheaf.{0}} → {k : Nat} → {site : Telescope c k} → {vars : VariableDeclarations site} →
    CutSource site vars → CutSource site vars → Prop
  | _, _, site, _, .compose family cap guards walls, target =>
    ∃ (head : CheckedKanHead host family cap guards walls) (index : Fin _) (choice : KanAnnotations site),
      (profile.decideWall (guards index)).isSome = true ∧ choice ∈ profile.candidates site family guards index ∧
      ∃ cert : KanRootCertificate head index choice, target = cert.target
  | _, _, _, _, _, _ => False

def relation : RootRelation := ⟨profile.moves⟩

theorem principal {first next : CutSource scope decls} (selected : profile.moves first next) : PrincipalRoot host first next := by
  cases first <;> try exact selected.elim
  case compose =>
    obtain ⟨_, _, _, _, _, checked, rfl⟩ := selected
    exact checked.principal

private def selectAt {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
    {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope} {walls : ∀ i, WallSource (decls := decls) guards i}
    (head : CheckedKanHead host family cap guards walls) (i : Fin arity) :
    Option {target : CutSource scope decls // profile.moves (.compose family cap guards walls) target} :=
  match (profile.decideWall (guards i)).attach with
  | none => none
  | some decided =>
    (profile.candidates scope family guards i).attach.findSome? fun choice =>
      (checkKanByGuard profile.tests head i choice.val decided.val).map fun found =>
        ⟨found.target, ⟨head, i, choice.val, Option.isSome_iff_exists.mpr ⟨decided.val, decided.property⟩,
          choice.property, found, rfl⟩⟩

def next : (source : CutSource scope decls) → Option {target : CutSource scope decls // profile.moves source target}
  | .compose family cap guards walls =>
    (checkKanHead host family cap guards walls).bind fun head =>
      (List.finRange _).findSome? (profile.selectAt head)
  | _ => none

theorem next_exhausted (first : CutSource scope decls) (missing : profile.next first = none)
    (target : CutSource scope decls) (move : profile.moves first target) : False := by
  cases first <;> try exact move.elim
  case compose =>
    obtain ⟨head, index, choice, supported, listed, found, _⟩ := move
    have search := missing
    simp only [next, checkKanHead_complete head, Option.bind_some] at search
    have skipped := List.findSome?_eq_none_iff.mp search index (List.mem_finRange index)
    obtain ⟨decision, decided⟩ := Option.isSome_iff_exists.mp supported
    simp only [selectAt, Option.attach_eq_some _ ⟨decision, decided⟩] at skipped
    have absent := List.findSome?_eq_none_iff.mp skipped ⟨choice, listed⟩ (List.mem_attach _ _)
    rw [checkKanByGuard_complete profile.tests decision found] at absent
    cases absent

def selector : RootSelector profile.relation where
  next := profile.next
  exhausted := profile.next_exhausted

theorem sound : RootSound profile.relation host := fun move => (profile.principal move).toEquality

theorem decreases : RootDecreasing profile.relation := fun move => principalRules_decrease host (profile.principal move)

def normalize (source : CutSource scope decls) : FinishedReduction profile.relation source :=
  normalizeWith profile.selector profile.decreases source

theorem normalize_observe (source : CutSource scope decls) :
    observe host (profile.normalize source).normal = observe host source :=
  ((profile.normalize source).path.toEquality profile.sound).observe_eq.symm

/-- Exhaustion concerns exactly the supported guards and listed
annotations, even when the entire context cannot be finitely generated. -/
theorem next_none_iff (first : CutSource scope decls) :
    profile.next first = none ↔ ∀ target, ¬ profile.moves first target := by
  constructor
  · exact profile.next_exhausted first
  · intro noStep
    cases found : profile.next first with
    | none => rfl
    | some actual => exact (noStep actual.val actual.property).elim

/-- One actual checked full wall suffices for success when its
guard test is available and its annotations occur in the list. -/
theorem checkedWall_available {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
    {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope} {walls : ∀ i, WallSource (decls := decls) guards i}
    {head : CheckedKanHead host family cap guards walls} {index : Fin arity} {choice : KanAnnotations scope}
    (supported : (profile.decideWall (guards index)).isSome = true)
    (listed : choice ∈ profile.candidates scope family guards index)
    (cert : KanRootCertificate head index choice) :
    (profile.next (.compose family cap guards walls)).isSome = true := by
  cases selected : profile.next (.compose family cap guards walls) with
  | none => exact (profile.next_exhausted _ selected cert.target ⟨head, index, choice, supported, listed, cert, rfl⟩).elim
  | some _ => rfl

def bounded (tests : KanRootTests host) (decideWall : ∀ {c : Presheaf.{0}} {k : Nat} {site : Telescope c k}
    (guard : WrittenFace site), Option (Decidable (FullWall guard))) (wallLimit upperLimit : Nat) : GuardedKanProfile host :=
  ⟨tests, decideWall, fun site _ _ _ => boundedKanAnnotations site wallLimit upperLimit⟩

theorem boundedWall_available (tests : KanRootTests host) {decideWall : ∀ {c : Presheaf.{0}} {k : Nat}
    {site : Telescope c k} (guard : WrittenFace site), Option (Decidable (FullWall guard))}
    {wallLimit upperLimit arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
    {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope} {walls : ∀ i, WallSource (decls := decls) guards i}
    {head : CheckedKanHead host family cap guards walls} {index : Fin arity} {choice : KanAnnotations scope}
    (supported : (decideWall (guards index)).isSome = true)
    (wall : (SyntaxKey.exprTree choice.wall).number < wallLimit)
    (upper : (SyntaxKey.exprTree choice.upper).number < upperLimit)
    (cert : KanRootCertificate head index choice) :
    ((bounded tests decideWall wallLimit upperLimit).next (.compose family cap guards walls)).isSome = true :=
  (bounded tests decideWall wallLimit upperLimit).checkedWall_available supported (boundedKanAnnotations_complete wall upper) cert

/-- The written full-Kan rule is the union of these finite-bounded
admission relations if a test is supplied at every actually full
row. The bound for a rule derivation comes from its two written
annotations; a fixed bound need not cover all alternative spellings. -/
theorem principalWall_iff_someBudget (tests : KanRootTests host)
    (decideWall : ∀ {c : Presheaf.{0}} {k : Nat} {site : Telescope c k}
      (guard : WrittenFace site), Option (Decidable (FullWall guard)))
    {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
    {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope} {walls : ∀ i, WallSource (decls := decls) guards i}
    (supported : ∀ index, FullWall (guards index) → (decideWall (guards index)).isSome = true)
    (target : CutSource scope decls) :
    PrincipalRoot host (.compose family cap guards walls) target ↔
      ∃ wallLimit upperLimit, (bounded tests decideWall wallLimit upperLimit).moves (.compose family cap guards walls) target := by
  constructor
  · intro move
    cases move with
    | @kanFull arity site ds family ambient capRead cap guards walls sides familyAt capAt wallsAt boundary index full
        wallType upperType wallMetadata upperMetadata wallAt upperAt offered =>
      let head : CheckedKanHead host family cap guards walls := ⟨ambient, capRead, sides, familyAt, capAt, wallsAt, boundary⟩
      let choice : KanAnnotations scope := ⟨wallType, upperType⟩
      let cert : KanRootCertificate head index choice := ⟨full, ⟨wallMetadata, wallAt⟩, ⟨upperMetadata, upperAt⟩, offered⟩
      exact ⟨_, _, head, index, choice, supported index full,
        boundedKanAnnotations_complete (Nat.lt_succ_self (SyntaxKey.exprTree wallType).number)
          (Nat.lt_succ_self (SyntaxKey.exprTree upperType).number), cert, rfl⟩
  · rintro ⟨wallLimit, upperLimit, admitted⟩
    exact (bounded tests decideWall wallLimit upperLimit).principal admitted

end GuardedKanProfile

namespace GuardQuotientExample

open BoundSides (Dimension)
open PresheafNat (terminal naturals)
open Russell.UATransport (intervalProduct intervalEndpoint)

private abbrev infinite := intervalProduct naturals
private abbrev axis := intervalProduct terminal
private abbrev input := Telescope.dimension (Telescope.empty naturals)
private abbrev probeScope := Telescope.dimension (Telescope.empty terminal)

private def projectAxis : Map infinite axis := ⟨fun site => ((), site.2), fun _ _ => rfl⟩

private theorem projectAxis_onto {d} (site : axis.At d) : ∃ point : infinite.At d, projectAxis.apply point = site := by
  cases site with
  | mk point coord =>
    cases point
    exact ⟨(0, coord), rfl⟩

private theorem quotedCoordinates_eq {d} (site : infinite.At d) :
    input.dimensionSub site = probeScope.dimensionSub (projectAxis.apply site) := by
  funext index
  change Fin 1 at index
  have zero : index = (0 : Fin 1) := Subsingleton.elim _ _
  subst index
  rfl

/-- Every scoped interval expression in this open Nat context is
tested by the finite axis because it depends on the dimension alone. -/
def onOpenNat (written : Dimension 1) : GuardQuotient (WrittenFace.ofScoped input written) :=
  ⟨axis, FiniteGenerators.terminal.interval, projectAxis, projectAxis_onto,
    DependentKan.Exterior.scoped probeScope written, fun site => by
      have formula : (input.quoteExpression site written).val.erase.holds [] = true ↔
          (probeScope.quoteExpression (projectAxis.apply site) written).val.erase.holds [] = true := by
        simp only [Telescope.quoteExpression, quotedCoordinates_eq]
        exact Iff.rfl
      exact (congrArg (fun ext : DependentKan.Exterior infinite => ext.face.holds site ↔
        (DependentKan.Exterior.scoped probeScope written).face.holds (projectAxis.apply site))
          (WrittenFace.interpret_scoped input written)).mpr formula⟩

private def forgetAxis : Map infinite naturals := ⟨Prod.fst, fun _ _ => rfl⟩

private def sendGenerators (source : FiniteGenerators infinite) : FiniteGenerators naturals where
  sites := source.sites.map (fun site => ⟨site.1, forgetAxis.apply site.2⟩)
  covers numeral := by
    let point : infinite.At _ := (numeral, intervalEndpoint false)
    obtain ⟨generator, listed, probe, returns⟩ := source.covers point
    exact ⟨⟨generator.1, forgetAxis.apply generator.2⟩, List.mem_map.mpr ⟨generator, listed, rfl⟩, probe,
      (forgetAxis.natural generator.2 probe).trans (congrArg forgetAxis.apply returns)⟩

theorem openNat_has_no_finite_generators : ¬ Nonempty (FiniteGenerators infinite) := by
  rintro ⟨probes⟩
  exact FiniteGenerators.no_natural_generators ⟨sendGenerators probes⟩

private def endpoints : Dimension 1 := .join (.literal 0 false) (.literal 0 true)

#guard (onOpenNat .top).test
#guard !(onOpenNat endpoints).test

/-- On infinitely many numeral fibres, a genuine whole guard is
full, while the union of the two endpoint guards still misses the
generic dimension site. The tests run without generators of the
whole context. -/
theorem openNat_guard_examples :
    FullWall (WrittenFace.ofScoped input .top) ∧ ¬ FullWall (WrittenFace.ofScoped input endpoints) ∧
      ¬ Nonempty (FiniteGenerators infinite) := by
  refine ⟨(onOpenNat .top).test_exact.mp (by decide), ?_, openNat_has_no_finite_generators⟩
  intro full
  have accepted := (onOpenNat endpoints).test_exact.mpr full
  have nope : (onOpenNat endpoints).test = false := by decide
  rw [nope] at accepted
  cases accepted

end GuardQuotientExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
