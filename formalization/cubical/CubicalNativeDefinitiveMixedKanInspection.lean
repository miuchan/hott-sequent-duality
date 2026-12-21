import CubicalNativeDefinitiveKanInspection
import CubicalNativeMovedRegistrationTransport
import CubicalNativeSourceRegisteredKanExecution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveMixedKanInspection

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open DependentKan (Exterior)
open DefinitiveKanInspection (Full testsFull testsFull_exact)
open BoundSides (Dimension)
open CutBoundary (FullWall)
open Lexical (SubstitutionContext)
open ExtendedHeadDecision (KanHead)
open NestedKanFull (Chain)
open NativeCutProof (ofReading underSubstitution)
open NativeCutProof.NatNormalization
open NativeJudgement.StepSearch (Inspection)
open Integrated (mixedKanRoots)
open Integrated.Partial (LocalChecks mixedKanHead)
open WrittenNat (Recognizer)

set_option maxHeartbeats 1700000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

/-- Retain the actual ordered table through the outer proof
    conversions and through the actual mixed substitution maps. -/
def faces :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {a : Section A} →
      NativeJudgement mode scope a → Option (List (Exterior c))
  | _, _, _, _, _, .kan walls _ _ _ _ => some (List.ofFn walls)
  | _, _, _, _, _, .convert _ _ body => faces body
  | _, _, _, _, _, .substitute (change := change) _ _ body => (faces body).map (List.map (fun wall => wall.pull change))
  | _, _, _, _, _, _ => none

private theorem faces_cast {first next : Section A} (proof : NativeJudgement mode scope first)
    (same : first = next) : faces (same ▸ proof : NativeJudgement mode scope next) = faces proof := by
  cases same
  rfl

private theorem faces_finish {old : Presheaf.{0}} {B : Small old} {change : Map c old}
    (comparison : Comparison A B change) {original : Section B}
    (form : Derivation old B) (body : NativeJudgement false scope a)
    (fits : Section.Compares comparison original a) :
    faces (NativeJudgement.finish comparison form body fits) = faces body := by
  unfold NativeJudgement.finish
  rw [faces_cast]
  rfl

private theorem faces_allowCuts_aux {mode : Bool} (proof : NativeJudgement mode scope a) :
    ∀ same : mode = false, faces (same ▸ proof : NativeJudgement false scope a).allowCuts = faces proof := by
  induction proof <;> intro same <;> try subst mode
  all_goals try contradiction
  all_goals simp_all only [NativeJudgement.allowCuts, faces]

theorem faces_allowCuts (proof : NativeJudgement false scope a) : faces proof.allowCuts = faces proof :=
  faces_allowCuts_aux proof rfl

private theorem eliminate_faces {mode : Bool} (proof : NativeJudgement mode scope a)
    {walls : List (Exterior c)} (observed : faces proof = some walls) (cutFree : mode = false) :
    ∀ {new : Presheaf.{0}} {m : Nat} (target : Telescope new m) (change : Map new c),
      faces (proof.eliminateAlong target change) = some (walls.map (fun wall => wall.pull change)) := by
  induction proof <;> try contradiction
  case kan original form cap wallTable valid _ _ =>
    intro new m target change
    simp only [faces] at observed
    obtain rfl := Option.some.inj observed
    simp only [NativeJudgement.eliminateAlong, NativeJudgement.pullKan, faces_finish, NativeJudgement.reassembleKan,
      faces, List.map_ofFn]
    rfl
  case convert form iso child ih =>
    intro new m target change
    simp only [NativeJudgement.eliminateAlong, faces_cast, faces]
    exact ih observed target change
  case substitute allowed code child ih =>
    cases (cutFree.symm.trans allowed)

/-- Structural specialization pulls the precise native wall order
    and the original exterior tests along the actual map. -/
theorem faces_eliminateAlong (proof : NativeJudgement false scope a) {walls : List (Exterior c)}
    (observed : faces proof = some walls) {new : Presheaf.{0}} {m : Nat}
    (target : Telescope new m) (change : Map new c) :
    faces (proof.eliminateAlong target change) = some (walls.map (fun wall => wall.pull change)) :=
  eliminate_faces proof observed rfl target change

theorem faces_normalizeCuts (proof : NativeJudgement mode scope a) {walls : List (Exterior c)}
    (observed : faces proof = some walls) : faces proof.normalizeCuts = some walls := by
  induction proof <;> try contradiction
  case kan original form cap wallTable valid _ _ =>
    exact observed
  case convert form iso child ih =>
    exact ih observed
  case substitute same code child ih =>
    unfold faces at observed
    obtain ⟨old, found, pulled⟩ := Option.map_eq_some_iff.mp observed
    subst walls
    exact faces_eliminateAlong child.normalizeCuts (ih found) _ _

private theorem faces_normalReading (proof : NativeCutProof scope) {walls : List (Exterior c)}
    (observed : faces proof.proof = some walls) : faces (ofReading proof.normalReading).proof = some walls := by
  rw [NativeCutProof.ofReading_normalReading]
  change faces proof.proof.normalizeCuts.allowCuts = some walls
  rw [faces_allowCuts]
  exact faces_normalizeCuts proof.proof observed

private def moveExterior : {ctx : SubstitutionContext} → Chain ctx → Exterior ctx.old → Exterior ctx.new
  | _, .single ctx, wall => wall.pull ctx.geometry.map
  | _, .append prior _ _ geometry, wall => (moveExterior prior wall).pull geometry.map

private theorem moveExterior_holds {ctx : SubstitutionContext} (chain : Chain ctx) (wall : Exterior ctx.old)
    {d : Nat} (point : ctx.new.At d) :
    (moveExterior chain wall).face.holds point ↔ wall.face.holds (ctx.geometry.map.apply point) := by
  cases chain with
  | single ctx => rfl
  | append prior target decls geometry =>
    apply moveExterior_holds prior wall (geometry.map.apply point)

private theorem faces_chain {ctx : SubstitutionContext} (chain : Chain ctx)
    (proof : NativeCutProof ctx.source) {walls : List (Exterior ctx.old)}
    (observed : faces proof.proof = some walls) :
    faces (chain.applyNative proof).proof = some (walls.map (moveExterior chain)) := by
  induction chain with
  | single ctx => simp only [Chain.applyNative, NativeCutProof.underSubstitution, faces, observed, Option.map_some, moveExterior]
  | append prior target decls geometry ih =>
    simp only [Chain.applyNative, NativeCutProof.underSubstitution, faces, ih proof observed, Option.map_some, moveExterior]
    exact congrArg some List.map_map

section Source

variable {ctx : SubstitutionContext} {host : Host} {recognizer : Recognizer} {width : Nat}
  {family : Source (.russell .formation) ctx.n (ctx.source.dimensionCount + 1)}
  {cap : Source .synth ctx.n ctx.source.dimensionCount}
  {guards : Fin width → Dimension ctx.source.dimensionCount}
  {walls : Fin width → Source .synth ctx.n (ctx.source.dimensionCount + 1)}
  (head : KanHead host recognizer ctx.sourceDecls family cap guards walls)

private abbrev originalWalls (guards : Fin width → Dimension ctx.source.dimensionCount) : List (Exterior ctx.old) :=
  List.ofFn fun i => (WrittenFace.ofScoped ctx.source (guards i)).interpret

private theorem original_faces : faces (MixedKanFull.original ctx head).proof = some (originalWalls guards) := rfl

private theorem compiled_faces (chain : Chain ctx) :
    faces (NestedKanFull.compiled chain head).proof = some ((originalWalls guards).map (moveExterior chain)) :=
  faces_chain chain _ (original_faces head)

private theorem pushed_faces (chain : Chain ctx) :
    faces (NestedKanFull.pushed chain head).proof = some ((originalWalls guards).map (moveExterior chain)) :=
  faces_normalReading _ (compiled_faces head chain)

private theorem moved_full (chain : Chain ctx) (row : Fin width)
    (chosen : FullWall (MixedKanFull.movedGuard ctx (guards row))) :
    ∃ wall ∈ (originalWalls guards).map (moveExterior chain), Full wall := by
  let wall := (WrittenFace.ofScoped ctx.source (guards row)).interpret
  refine ⟨moveExterior chain wall, List.mem_map_of_mem (f := moveExterior chain) (List.mem_ofFn.mpr ⟨row, rfl⟩), ?_⟩
  intro d point
  apply (moveExterior_holds chain wall point).mpr
  have moved := MixedKanFull.movedGuard_pull ctx (guards row)
  exact Eq.rec (motive := fun exterior _ => exterior.face.holds point) (chosen point) moved

end Source

private theorem single_has_full {first next : NativeCutProof scope} (move : MixedKanFull.Root first next) :
    ∃ table, faces first.proof = some table ∧ ∃ wall ∈ table, Full wall := by
  cases move with
  | compiled ctx head row full =>
    exact ⟨_, compiled_faces head (.single ctx), moved_full (.single ctx) row full⟩
  | pushed ctx head row full =>
    have same : MixedKanFull.pushedCut ctx head = NestedKanFull.pushed (.single ctx) head :=
      (MovedRegistrationTransport.normal_underSubstitution (MixedKanFull.original ctx head) ctx.target ctx.geometry.code).symm
    exact ⟨_, (congrArg (fun proof => faces proof.proof) same).trans (pushed_faces head (.single ctx)),
      moved_full (.single ctx) row full⟩

private theorem nested_has_full {first next : NativeCutProof scope} (move : NestedKanFull.Root first next) :
    ∃ table, faces first.proof = some table ∧ ∃ wall ∈ table, Full wall := by
  cases move with
  | contract chain head row full => exact ⟨_, compiled_faces head chain, moved_full chain row full⟩
  | pushed chain head row full => exact ⟨_, pushed_faces head chain, moved_full chain row full⟩

/-- Both compiled and pushed roots force a native wall table with an
    actual full member, independently of the original source names. -/
theorem requires_table {before after : NativeJudgement true scope a} (move : mixedKanRoots.moves before after) :
    ∃ table, faces before = some table ∧ ∃ wall ∈ table, Full wall :=
  move.elim (single_has_full (first := pack before) (next := pack after))
    (nested_has_full (first := pack before) (next := pack after))

theorem requires_full {before after : NativeJudgement true scope a} {table : List (Exterior c)}
    (observed : faces before = some table) (move : mixedKanRoots.moves before after) :
    ∃ wall ∈ table, Full wall := by
  obtain ⟨actual, seen, full⟩ := requires_table move
  obtain rfl := Option.some.inj (seen.symm.trans observed)
  exact full

def reject (proof : NativeJudgement true scope a) {table : List (Exterior c)}
    (observed : faces proof = some table) (denied : ¬ ∃ wall ∈ table, Full wall) :
    Inspection mixedKanRoots.moves proof :=
  .absent fun _ move => denied (requires_full observed move)

/-- The finite native probes certify lack of a mixed full-wall rule
    without a source registry. A genuinely full wall still requires
    the original source receipt for a positive answer. -/
def inspect (basis : FiniteGenerators c) (proof : NativeJudgement true scope a) :
    Option (Inspection mixedKanRoots.moves proof) :=
  match observed : faces proof with
  | none => some (.absent fun _ move => by
      obtain ⟨_, seen, _⟩ := requires_table move
      rw [observed] at seen
      contradiction)
  | some table =>
    if full : testsFull basis table = true then none
    else some (reject proof observed (fun witness => full ((testsFull_exact basis table).mpr witness)))

theorem inspect_of_noFull (basis : FiniteGenerators c) (proof : NativeJudgement true scope a)
    {table : List (Exterior c)} (observed : faces proof = some table)
    (denied : ¬ ∃ wall ∈ table, Full wall) :
    inspect basis proof = some (reject proof observed denied) := by
  unfold inspect
  split
  · rename_i impossible
    rw [observed] at impossible
    contradiction
  · rename_i actual seen
    obtain rfl := Option.some.inj (seen.symm.trans observed)
    rw [dite_eq_right (fun full => denied ((testsFull_exact basis _).mp full))]

theorem inspect_of_full (basis : FiniteGenerators c) (proof : NativeJudgement true scope a)
    {table : List (Exterior c)} (observed : faces proof = some table)
    (witness : ∃ wall ∈ table, Full wall) : inspect basis proof = none := by
  unfold inspect
  split
  · rename_i impossible
    rw [observed] at impossible
    contradiction
  · rename_i actual seen
    have same := Option.some.inj (seen.symm.trans observed)
    subst actual
    rw [dite_eq_left ((testsFull_exact basis table).mpr witness)]

theorem inspect_available_iff (basis : FiniteGenerators c) (proof : NativeJudgement true scope a)
    {table : List (Exterior c)} (observed : faces proof = some table) :
    (inspect basis proof).isSome = true ↔ ¬ ∃ wall ∈ table, Full wall := by
  constructor
  · intro decided witness
    rw [inspect_of_full basis proof observed witness] at decided
    contradiction
  · intro denied
    rw [inspect_of_noFull basis proof observed denied]
    rfl

/-- The mixed branch can now supply a definitive negative at a
    currently reached stage even if the original key was unavailable. -/
private def atScope (bases : CoveringKan.Bases) (proof : NativeJudgement true scope a) :
    Option (Inspection mixedKanRoots.moves proof) :=
  (bases scope).bind fun basis => inspect basis proof

def withMixedKan (bases : CoveringKan.Bases) (checks : LocalChecks) : LocalChecks :=
  {checks with mixedKan := fun proof eligible =>
    (checks.mixedKan proof eligible).orElse fun _ => atScope bases proof}

theorem withMixedKan_rejects (bases : CoveringKan.Bases) (checks : LocalChecks)
    (proof : NativeJudgement true scope a) (eligible : mixedKanHead proof = true)
    (unanswered : checks.mixedKan proof eligible = none)
    {basis : FiniteGenerators c} (provided : bases scope = some basis)
    {table : List (Exterior c)} (observed : faces proof = some table)
    (denied : ¬ ∃ wall ∈ table, Full wall) :
    (withMixedKan bases checks).mixedKan proof eligible = some (reject proof observed denied) := by
  simp only [withMixedKan, atScope, unanswered, Option.orElse_none, provided, Option.bind_some,
    inspect_of_noFull basis proof observed denied]


section Registered

open GeneratedFormation (Names Resolver)
open GeneratedFormation.SourceRegistration (Compare Registry)
open ResidualReceiptCatalogue (ScopedProof)
open ScopedKanSelection (AtomReader Atoms Hit Head)
open NativeCutProof (PackedRoots)

private theorem selected_pushed {site : ScopedProof} (head : Head site) (basis : FiniteGenerators site.context)
    {chosen : Hit site} (found : head.selectMixed basis = some chosen) :
    NestedKanFull.Root site.proof chosen.target := by
  cases head with
  | raw head => contradiction
  | @pushed ctx host recognizer width family cap guards walls chain checked =>
    change (match MixedKanFull.decide ctx guards (.finite basis) with
      | .full row full => some (⟨NestedKanFull.wallReduct chain checked row full,
          .inr (NestedKanFull.Root.pushed chain checked row full)⟩ : Hit (ScopedProof.ofProof (NestedKanFull.pushed chain checked)))
      | .none _ => none) = some chosen at found
    split at found
    · rename_i row full picked
      obtain rfl := Option.some.inj found
      exact .pushed chain checked row full
    · contradiction

private theorem registry_pushed {names : Names} {atoms : Atoms} (forms : Resolver names) (read : AtomReader atoms)
    (table : ScopedKanSelection.Registry forms read) (site : ScopedProof) {hit : Hit site}
    (found : ScopedKanSelection.findMixed forms read table site = some hit) :
    NestedKanFull.Root site.proof hit.target := by
  obtain ⟨entry, basis, _, _, chosen⟩ := ScopedKanSelection.findMixed_reads forms read table found
  exact selected_pushed entry.head basis chosen

variable {seedProbe : Compare} (seed : Registry seedProbe)
  {kanAtoms : Atoms} (readKan : AtomReader kanAtoms)
  (registry : ScopedKanSelection.Registry seed.resolve readKan)
  {old : Presheaf.{0}} {m : Nat} {prior : Telescope old m} {decls : VariableDeclarations prior}
  {mode : Judgement} {goal : Goal old mode} {written : Written prior decls goal}
  {host : Host} {recognizer : Recognizer}
  (origin : Option (WrittenKanRegistrations.Checked host recognizer written))

/-- A successful rolling mixed lookup always carries the actual
    pushed root, so its reply belongs to the mixed family itself. -/
theorem rolling_pushed (site : ScopedProof) {hit : Hit site}
    (found : SourceRegisteredKanExecution.mixed seed readKan registry origin site = some hit) :
    NestedKanFull.Root site.proof hit.target := by
  obtain ⟨built, _, selected⟩ := Option.bind_eq_some_iff.mp found
  exact registry_pushed built.registry.resolve readKan
    (SourceRegisteredKanExecution.roll seed readKan registry built origin) site selected

private def typedAnswer (proof : NativeJudgement true scope a) (target : NativeCutProof scope)
    (move : NestedKanFull.Root (pack proof) target) :
    {after // mixedKanRoots.moves proof after} := by
  obtain ⟨goal, member, after⟩ := target
  have whole := InferredMember.mk.inj move.reads
  have sameType : A = goal := whole.1
  subst goal
  have sameMember : a = member := eq_of_heq whole.2.1
  subst member
  exact ⟨after, .inr move⟩

def registered (proof : NativeJudgement true scope a) : Option (Inspection mixedKanRoots.moves proof) :=
  (SourceRegisteredKanExecution.mixed seed readKan registry origin (ScopedProof.ofProof (pack proof))).attach.map fun hit =>
    .found (typedAnswer proof hit.val.target (by
      change NestedKanFull.Root (ScopedProof.ofProof (pack proof)).proof hit.val.target
      exact rolling_pushed seed readKan registry origin (ScopedProof.ofProof (pack proof)) hit.property))

theorem registered_available (proof : NativeJudgement true scope a)
    (found : (SourceRegisteredKanExecution.mixed seed readKan registry origin (ScopedProof.ofProof (pack proof))).isSome = true) :
    (registered seed readKan registry origin proof).isSome = true := by
  obtain ⟨hit, read⟩ := Option.isSome_iff_exists.mp found
  have pinned {V : Type 1} {option : Option V} {value : V} (same : option = some value) :
      option.attach = some ⟨value, same⟩ := by
    cases same
    rfl
  unfold registered
  rw [pinned read]
  rfl

/-- Preserve previous responses, then try the actual source receipt or
    a name-independent negative on the native wall table. -/
def withRegistered (bases : CoveringKan.Bases) (checks : LocalChecks) : LocalChecks :=
  { checks with mixedKan := fun proof eligible =>
    (checks.mixedKan proof eligible).orElse (fun _ =>
      (registered seed readKan registry origin proof).orElse (fun _ => atScope bases proof)) }

theorem withRegistered_available (bases : CoveringKan.Bases) (checks : LocalChecks)
    (proof : NativeJudgement true scope a) (eligible : mixedKanHead proof = true)
    (found : (SourceRegisteredKanExecution.mixed seed readKan registry origin (ScopedProof.ofProof (pack proof))).isSome = true) :
    ((withRegistered seed readKan registry origin bases checks).mixedKan proof eligible).isSome = true := by
  obtain ⟨reply, seen⟩ := Option.isSome_iff_exists.mp (registered_available seed readKan registry origin proof found)
  unfold withRegistered
  dsimp only
  cases checks.mixedKan proof eligible <;> simp only [seen, Option.orElse_some, Option.orElse_none, Option.isSome_some]

theorem withRegistered_negative_available (bases : CoveringKan.Bases) (checks : LocalChecks)
    (proof : NativeJudgement true scope a) (eligible : mixedKanHead proof = true)
    {basis : FiniteGenerators c} (provided : bases scope = some basis)
    {table : List (Exterior c)} (observed : faces proof = some table)
    (denied : ¬ ∃ wall ∈ table, Full wall) :
    ((withRegistered seed readKan registry origin bases checks).mixedKan proof eligible).isSome = true := by
  unfold withRegistered
  dsimp only
  cases previous : checks.mixedKan proof eligible with
  | some reply => rfl
  | none =>
    cases named : registered seed readKan registry origin proof with
    | some reply => rfl
    | none => simp only [Option.orElse_none, atScope, provided, Option.bind_some,
        inspect_of_noFull basis proof observed denied, Option.isSome_some]

end Registered

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.DefinitiveMixedKanInspection
