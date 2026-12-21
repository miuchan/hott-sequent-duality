import CubicalSignatureGeneratedDeclarationProgram

namespace NatCubical.Glue.Sections.SignatureGeneratedDeclarationProgram

open SignatureLexicalTypeClosure (Value)
open SignatureGeneratedComputations
open SignatureInferredComputationSemantics (generatedSites)
open SignatureInferredComputationAssembly (BetaSites)
open SignatureDynamicComputationSource (Program)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  (current : SignatureDynamicComputationSource.State C sorts sortEq VarLabel Token)
  {registry : HeadResolution.Registry current.stage.compiled.headers.interleaved}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} current.stage.written.domains current.rows}
  {external : SignatureExternalProducts.Host.{u}}
  {full : FullTarget current.rows (current.stage.written.domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "TypeReader" => SignatureCompleteSignature.fullHost registry environment external full supplier
set_option hygiene false in
local notation "Term" => SignatureCompleteTerms.Raw registry

section DeclaredScope

variable {written : List (SignatureLargeFormations.Raw Term)} {root : Term}
  (initial : SignatureComputationScopes.State.{u} Value) (address : DeclarationAddress written root)

/-- The source driver keeps the telescope checker result and the exact
    address of the checked root passed to the computation compiler. -/
structure LocatedRoot where
  telescope : SignatureDeclarationTelescope.Telescope SignatureCompleteSignature.Locals initial.context
  declared : SignatureCompleteSignature.elaborate TypeReader initial.context initial.locals written = some telescope
  active : SignatureComputationScopes.State.{u} Value
  path : followDeclarations TypeReader initial address = some active
  lexical : SignatureComputationScopes.Reads registry environment external full supplier Adapter active root

private theorem located_unique (first next : LocatedRoot current (environment := environment) (external := external)
    (full := full) (supplier := supplier) initial address) : first = next := by
  rcases first with ⟨firstTelescope, firstChecked, firstState, firstPath, firstLexical⟩
  rcases next with ⟨nextTelescope, nextChecked, nextState, nextPath, nextLexical⟩
  obtain rfl := Option.some.inj (firstChecked.symm.trans nextChecked)
  obtain rfl := Option.some.inj (firstPath.symm.trans nextPath)
  rfl

noncomputable def locateRoot : Option (LocatedRoot current (environment := environment) (external := external)
    (full := full) (supplier := supplier) initial address) :=
  (SignatureCompleteSignature.elaborate TypeReader initial.context initial.locals written).attach.map fun found =>
    let exact := locateNativeRoot current address initial found.property
    ⟨found.val, found.property, Classical.choose exact, (Classical.choose_spec exact).1, (Classical.choose_spec exact).2⟩

theorem locateRoot_iff : (locateRoot current (environment := environment) (external := external)
      (full := full) (supplier := supplier) initial address).isSome ↔
    (SignatureCompleteSignature.elaborate TypeReader initial.context initial.locals written).isSome := by
  rw [locateRoot, Option.isSome_map, Option.isSome_attach]

theorem locateRoot_replay (root : LocatedRoot current (environment := environment) (external := external)
    (full := full) (supplier := supplier) initial address) :
    locateRoot current initial address = some root := by
  unfold locateRoot
  rw [Option.attach_eq_some _ ⟨root.telescope, root.declared⟩]
  exact congrArg some (located_unique current initial address _ root)

end DeclaredScope

section Driver

variable {root : Term} (initial : SignatureComputationScopes.State.{u} Value)
  (rootRead : SignatureComputationScopes.Reads registry environment external full supplier Adapter initial root)

/-- The host supplies classifications and a reader for upper methods.
    The caller specifies the occurrences by their original tree paths. -/
structure Configuration where
  selected : Address root → Prop
  profiles : ∀ place : {address : Address root // selected address},
    SignatureInferredComputationSemantics.Request (external := external) (full := full) supplier sorts
      current.carrier VarLabel (pathState initial rootRead place.val) place.val.1
  domains : ∀ checked : ∀ place, (profiles place).Checked,
    ∀ place : {address : Address root // selected address}, SignatureInferredDomainGuards.Reifies (J := J)
      (SignatureAppendedDomainAssembly.JoinedTable (Token := Token) current.stage
        (withCompanions (generatedSites initial rootRead selected profiles checked)))
      (pathState initial rootRead place.val).context
  methods : ∀ checked : ∀ place, (profiles place).Checked,
    Option (∀ position : BetaSites (generatedSites initial rootRead selected profiles checked),
      UpperMethod current initial rootRead selected profiles checked position)
  operands : ∀ place, (profiles place).ProvidesInputs

variable (source : Configuration current initial rootRead)

/-- The prepared request retains exactly the inference results for its
    source, including the successfully read embedding of each method. -/
structure Prepared where
  profiles : ∀ place, (source.profiles place).Checked
  plans : ∀ place, SignatureInferredDomainGuards.Plan (source.domains profiles place) (profiles place).trace
  methods : ∀ position : BetaSites (generatedSites initial rootRead source.selected source.profiles profiles),
    UpperMethod current initial rootRead source.selected source.profiles profiles position
  methodsRead : source.methods profiles = some methods

noncomputable def Prepared.request (prepared : Prepared current initial rootRead source) :=
  signedRequest current initial rootRead source.selected source.profiles prepared.profiles (source.domains prepared.profiles)
    prepared.plans prepared.methods source.operands

/-- Run the actual profile and domain inference before making a signed
    request in the current checked model. The upper-method reader may reject. -/
noncomputable def prepare : Option (Prepared current initial rootRead source) :=
  match SignatureInferredComputationSemantics.inferSites initial rootRead source.selected source.profiles with
  | none => none
  | some profiles =>
    match inferPlans current initial rootRead source.selected source.profiles profiles (source.domains profiles) with
    | none => none
    | some plans => (source.methods profiles).attach.map fun checkedMethod =>
      ⟨profiles, plans, checkedMethod.val, checkedMethod.property⟩

theorem prepare_replay (prepared : Prepared current initial rootRead source) :
    prepare current initial rootRead source = some prepared := by
  unfold prepare
  rw [profiles_replay current initial rootRead source.selected source.profiles prepared.profiles]
  dsimp only
  rw [inferPlans_replay current initial rootRead source.selected source.profiles prepared.profiles
    (source.domains prepared.profiles) prepared.plans]
  dsimp only
  rw [Option.attach_eq_some _ ⟨prepared.methods, prepared.methodsRead⟩]
  cases prepared
  rfl

theorem prepare_iff : (prepare current initial rootRead source).isSome ↔ Nonempty (Prepared current initial rootRead source) :=
  ⟨fun found => ⟨(prepare current initial rootRead source).get found⟩,
    fun ⟨prepared⟩ => Option.isSome_of_eq_some (prepare_replay current initial rootRead source prepared)⟩

variable (rest : ∀ (prepared : Prepared current initial rootRead source)
    (accepted : (prepared.request).Accepted), Program.{m,u} (current.advance accepted))

noncomputable def program (prepared : Prepared current initial rootRead source) : Program.{m,u} current :=
  .extend prepared.request (rest prepared)

structure Run where
  prepared : Prepared current initial rootRead source
  checked : SignatureDynamicComputationSource.Checked (program current initial rootRead source rest prepared)

/-- Run the actual dynamic source compiler after constructing its
    first request from the independently checked declaration data. -/
noncomputable def run : Option (Run current initial rootRead source rest) :=
  match prepare current initial rootRead source with
  | none => none
  | some prepared => (program current initial rootRead source rest prepared).compile.map fun checked => ⟨prepared, checked⟩

theorem run_replay (actual : Run current initial rootRead source rest) :
    run current initial rootRead source rest = some actual := by
  unfold run
  rw [prepare_replay current initial rootRead source actual.prepared]
  dsimp only
  rw [Program.compile_replay actual.checked]
  cases actual
  rfl

/-- The actual input checks and every local native append are the
    independent conditions on a successful run. -/
theorem run_iff : (run current initial rootRead source rest).isSome ↔
    ∃ prepared : Prepared current initial rootRead source, (program current initial rootRead source rest prepared).Ready := by
  constructor
  · intro found
    let actual := (run current initial rootRead source rest).get found
    exact ⟨actual.prepared, (Program.compile_iff _).mp (Option.isSome_of_eq_some (Program.compile_replay actual.checked))⟩
  · rintro ⟨prepared, ready⟩
    let accepted := (Program.compile_iff _).mpr ready
    exact Option.isSome_of_eq_some (run_replay current initial rootRead source rest
      ⟨prepared, ((program current initial rootRead source rest prepared).compile).get accepted⟩)

end Driver

section EndToEnd

variable {written : List (SignatureLargeFormations.Raw Term)} {root : Term}
  (initial : SignatureComputationScopes.State.{u} Value) (address : DeclarationAddress written root)

set_option hygiene false in
local notation "RootAt" => LocatedRoot current (environment := environment) (external := external)
  (full := full) (supplier := supplier) initial address

variable (source : ∀ found : RootAt, Configuration current found.active found.lexical)
  (rest : ∀ (found : RootAt) (prepared : Prepared current found.active found.lexical (source found))
    (accepted : (prepared.request).Accepted), Program.{m,u} (current.advance accepted))

structure DeclarationRun where
  root : RootAt
  result : Run current root.active root.lexical (source root) (rest root)

/-- Start from written declarations and run all native checks through
    the signed append and its dynamic continuation. -/
noncomputable def runDeclaration : Option (DeclarationRun current initial address source rest) :=
  match locateRoot current (environment := environment) (external := external) (full := full)
      (supplier := supplier) initial address with
  | none => none
  | some located => (run current located.active located.lexical (source located) (rest located)).map (fun result => ⟨located, result⟩)

theorem declaration_replay (actual : DeclarationRun current initial address source rest) :
    runDeclaration current initial address source rest = some actual := by
  unfold runDeclaration
  rw [locateRoot_replay current initial address actual.root]
  dsimp only
  rw [run_replay current actual.root.active actual.root.lexical (source actual.root) (rest actual.root) actual.result]
  cases actual
  rfl

/-- Acceptance binds together the actual telescope, recovered source
    root, inferred profiles and domains, and every visited native step. -/
theorem declaration_iff : (runDeclaration current initial address source rest).isSome ↔
    ∃ (located : RootAt) (prepared : Prepared current located.active located.lexical (source located)),
      (program current located.active located.lexical (source located) (rest located) prepared).Ready := by
  constructor
  · intro found
    let actual := (runDeclaration current initial address source rest).get found
    have accepted := Option.isSome_of_eq_some
      (run_replay current actual.root.active actual.root.lexical (source actual.root) (rest actual.root) actual.result)
    obtain ⟨prepared, ready⟩ := (run_iff current actual.root.active actual.root.lexical
      (source actual.root) (rest actual.root)).mp accepted
    exact ⟨actual.root, prepared, ready⟩
  · rintro ⟨located, prepared, computed⟩
    have ready := (run_iff current located.active located.lexical (source located) (rest located)).mpr ⟨prepared, computed⟩
    exact Option.isSome_of_eq_some (declaration_replay current initial address source rest
      ⟨located, (run current located.active located.lexical (source located) (rest located)).get ready⟩)

theorem terminal_compiled (actual : DeclarationRun current initial address source rest) :
    let terminal := actual.result.checked.terminal
    terminal.stage.Full terminal.rows ∧
    PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction.AdaptiveSequential.check
      terminal.stage.body C sorts sortEq = some terminal.stage.compiled := by
  refine ⟨?_, actual.result.checked.terminal_replays⟩
  have trace := actual.result.checked.trace
  cases trace with
  | extend first remaining => exact remaining.terminal_full (SignatureDynamicComputationSource.State.advance_full current first)

end EndToEnd

end NatCubical.Glue.Sections.SignatureGeneratedDeclarationProgram
