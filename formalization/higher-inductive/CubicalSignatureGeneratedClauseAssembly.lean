import CubicalSignatureGeneratedClauseDomains
import CubicalSignatureGeneratedFaceEquations

namespace NatCubical.Glue.Sections.SignatureGeneratedClauseAssembly

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open LedgerIteration
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsConstructorBoundaryBridge (checkedTypeRecipe)
open SignatureKaposiKovacsDeclarativeTelescope (TypeDerives)
open SignatureKaposiKovacsComputedAtlas (Atlas)
open SignatureCheckedConstructorSources (singletonTable)
open SignatureComputedBranchAddresses (address)
open SignatureLexicalBoundaryLowering (joinedHeader HeadNames)
open SignatureGeneratedClauseDomains (FreshFields freshArguments)
open SignatureGeneratedClauseCells (LocalScope result_profile)
open SignatureIntrinsicBoundaries (Symbolic)
open GeneratedProfiles (CellType)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {host : Host.{u}} {B : Context.{u}} {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {chart : Map B scope.base}

set_option hygiene false in
local notation "Atom" => ULift.{m,0} Nat

variable (atlas : Atlas (VarLabel := VarLabel) sorts recipe chart PEmpty)
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Atom) C sorts sortEq)

set_option hygiene false in
local notation "Fresh" => singletonTable atlas.constructorType.generate
set_option hygiene false in
local notation "Together" => Table.append earlier.table (Fresh)

variable (header : Table.Checked sorts (Fresh))

set_option hygiene false in
local notation "Joined" => joinedHeader earlier (Fresh) header
set_option hygiene false in
local notation "Branch" op:arg => address atlas op
set_option hygiene false in
local notation "Reference" op:arg => (Branch op).reference earlier header
set_option hygiene false in
local notation "Head" op:arg => (Joined).signature.head (Reference op).val
set_option hygiene false in
local notation "Variables" op:arg => ((Joined).inputFit (Reference op).val).bindings
  ((Branch op).names earlier ((Joined).rawReference (Reference op)))

def depth (op : (Fresh).RawOperation) : Nat :=
  (atlas.constructorType.resultAt (atlas.encodeChoice (Branch op).choice)).identityDepth

private theorem depth_le_cube (op : (Fresh).RawOperation) : depth atlas op ≤ (Head op).cube := by
  obtain ⟨_, names, prior, _, read⟩ := result_profile atlas earlier header (Branch op)
  obtain ⟨base, _, grade⟩ := CellType.identity_grade sorts names prior read
  change (Head op).cube = base + depth atlas op at grade
  omega

def codimensionOne (op : (Fresh).RawOperation) : Nat := (Head op).cube - 1

structure SignedAddress where
  op : (Fresh).RawOperation
  layer : Fin (depth atlas op)
  side : Bool

def face (key : SignedAddress atlas) :
    SignatureGeneratedFaceEquations.Face atlas (Branch key.op) (codimensionOne atlas earlier header key.op) :=
  let bounded := depth_le_cube atlas earlier header key.op
  ⟨⟨key.layer.val, by have := key.layer.isLt; unfold codimensionOne; omega⟩, key.layer.isLt, key.side⟩

abbrev CellAddress := {op : (Fresh).RawOperation // 0 < depth atlas op}

def outer (op : CellAddress atlas) (side : Bool) : SignedAddress atlas := ⟨op.val, ⟨0, op.property⟩, side⟩

abbrev IndexAddress (i : J.Obj) (d : Nat) :=
  {key : SignedAddress atlas // 0 < key.layer.val ∧ (Head key.op).sort = i ∧ codimensionOne atlas earlier header key.op = d}

variable (printRoot : Nat → earlier.Label ⊕ PUnit.{m+1})

set_option hygiene false in
local notation "Registry" => (Joined).numericRegistry printRoot (fun n => ULift.up n)
set_option hygiene false in
local notation "Heads" => HeadNames.numeric (Joined) printRoot (fun n => ULift.up n)

/-- Only local source choices are supplied. The generated header determines the argument order,
    the addresses of all written faces, and the shared lexical and symbolic name readers. -/
structure Policy where
  fields : ∀ op, FreshFields atlas.constructorType.generate earlier header (Registry) op
  translate : SignedAddress atlas → RawTerm → Option (SignatureCompleteTerms.Raw (Registry))
  scope : ∀ key : SignedAddress atlas, LocalScope (Joined) (Variables key.op) (Registry)

variable (policy : Policy atlas earlier header printRoot)

abbrev Boundary (key : SignedAddress atlas) :=
  Symbolic (Joined) (Variables key.op) (Head key.op).sort (codimensionOne atlas earlier header key.op - key.layer.val)

def readDomain (op : (Fresh).RawOperation) : Option (Independent.Domains (J := J) (Together) ((Fresh).rawLayout op)) :=
  (freshArguments atlas.constructorType.generate earlier header (Registry) policy.fields op).lower (Heads)

def readBoundary (key : SignedAddress atlas) : Option (Boundary atlas earlier header key) :=
  SignatureGeneratedFaceEquations.read atlas earlier header (Branch key.op) (face atlas earlier header key)
    ((Branch key.op).names earlier) (Heads) (policy.translate key) (policy.scope key)

structure Bodies where
  domains : ∀ op, Independent.Domains (J := J) (Together) ((Fresh).rawLayout op)
  domainsRead : ∀ op, readDomain atlas earlier header printRoot policy op = some (domains op)
  boundaries : ∀ key : SignedAddress atlas, Boundary atlas earlier header key
  boundariesRead : ∀ key, readBoundary atlas earlier header printRoot policy key = some (boundaries key)

def readBodies : Option (Bodies atlas earlier header printRoot policy) :=
  (DeclarativeRaw.Named.Assembly.collect Assembly.classical (readDomain atlas earlier header printRoot policy)).attach.bind
    fun domains =>
      (DeclarativeRaw.Named.Assembly.collect Assembly.classical (readBoundary atlas earlier header printRoot policy)).attach.map
        fun boundaries => ⟨domains.val, DeclarativeRaw.Named.Assembly.collect_exact _ domains.property,
          boundaries.val, DeclarativeRaw.Named.Assembly.collect_exact _ boundaries.property⟩

theorem readBodies_iff : (readBodies atlas earlier header printRoot policy).isSome ↔
    (∀ op, (readDomain atlas earlier header printRoot policy op).isSome) ∧
      ∀ key, (readBoundary atlas earlier header printRoot policy key).isSome := by
  constructor
  · intro found
    let actual := (readBodies atlas earlier header printRoot policy).get found
    exact ⟨fun op => Option.isSome_of_eq_some (actual.domainsRead op),
      fun key => Option.isSome_of_eq_some (actual.boundariesRead key)⟩
  · rintro ⟨domains, boundaries⟩
    let chosenDomain (op : (Fresh).RawOperation) := (readDomain atlas earlier header printRoot policy op).get (domains op)
    let chosenFace (key : SignedAddress atlas) := (readBoundary atlas earlier header printRoot policy key).get (boundaries key)
    unfold readBodies
    rw [Option.attach_eq_some _ ⟨chosenDomain, DeclarativeRaw.Named.Assembly.collect_of_exact _ Assembly.classical_complete _
      (fun op => (Option.some_get (domains op)).symm)⟩, Option.bind_some]
    rw [Option.attach_eq_some _ ⟨chosenFace, DeclarativeRaw.Named.Assembly.collect_of_exact _ Assembly.classical_complete _
      (fun key => (Option.some_get (boundaries key)).symm)⟩]
    rfl

variable (body : Bodies atlas earlier header printRoot policy)

def equation (key : SignedAddress atlas) :
    Independent.Equation (J := J) (Together) (Head key.op).sort (codimensionOne atlas earlier header key.op) :=
  SignatureGeneratedFaceEquations.equation atlas earlier header (Branch key.op) (face atlas earlier header key)
    ((Branch key.op).names earlier) (body.boundaries key)

def cell (op : CellAddress atlas) : Independent.Cell (J := J) (Together) :=
  ⟨(Branch op.val).subject earlier, codimensionOne atlas earlier header op.val, (Branch op.val).names earlier,
    fun _ side => (body.boundaries (outer atlas op side)).term⟩

def indexed {i : J.Obj} {d : Nat} (key : IndexAddress atlas earlier header i d) :
    Independent.Equation (J := J) (Together) i d :=
  let sort := congrArg (fun k => Independent.Equation (J := J) (Together) k
    (codimensionOne atlas earlier header key.val.op)) key.property.2.1
  let degree := congrArg (Independent.Equation (J := J) (Together) i) key.property.2.2
  cast (sort.trans degree) (equation atlas earlier header printRoot policy body key.val)

def request : AdaptiveSequential.Request earlier where
  Root := PUnit
  Label := PUnit
  table := Fresh
  headers := header
  addition := {
    arguments := body.domains
    IndexLaw := IndexAddress atlas earlier header
    index := indexed atlas earlier header printRoot policy body
    Identity := CellAddress atlas
    identity := cell atlas earlier header printRoot policy body }

/-- The actual adaptive admission checks the generated dependent fields and every written face. -/
def install : Option (AdaptiveSequential.Step earlier) :=
  (readBodies atlas earlier header printRoot policy).bind fun body =>
    let source := request atlas earlier header printRoot policy body
    source.admit.map fun evidence => ⟨source, evidence⟩

theorem install_iff : (install atlas earlier header printRoot policy).isSome ↔
    ∃ body : Bodies atlas earlier header printRoot policy,
      readBodies atlas earlier header printRoot policy = some body ∧
      Nonempty (request atlas earlier header printRoot policy body).Evidence := by
  unfold install
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨step, found⟩
    obtain ⟨body, picked, checks⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨evidence, _, _⟩ := Option.map_eq_some_iff.mp checks
    exact ⟨body, picked, ⟨evidence⟩⟩
  · rintro ⟨body, picked, ⟨evidence⟩⟩
    rw [picked, Option.bind_some]
    dsimp only
    rw [(request atlas earlier header printRoot policy body).admit_replay evidence]
    exact ⟨_, rfl⟩

end

section Typed

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {host : Host.{u}} {B : Context.{u}} {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  (typed : TypeDerives host scope written formed) {chart : Map B scope.base}
  (classifier : SignatureKaposiKovacsComputedAtlas.Policy (VarLabel := VarLabel) sorts (checkedTypeRecipe typed) chart PEmpty)
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := ULift.{m,0} Nat) C sorts sortEq)

set_option hygiene false in
local notation "AtlasAt" => Atlas (VarLabel := VarLabel) sorts (checkedTypeRecipe typed) chart PEmpty
set_option hygiene false in
local notation "HeaderAt" atlas:arg => Table.Checked sorts (singletonTable (atlas : AtlasAt).constructorType.generate)

variable (printRoot : Nat → earlier.Label ⊕ PUnit.{m+1})
  (configure : ∀ (atlas : AtlasAt) (header : HeaderAt atlas), Policy atlas earlier header printRoot)

noncomputable section

/-- Run the computed type classifier, the actual generated header, the local source checks, and
    adaptive guard admission in order at the same accepted prefix. -/
def installFromType : Option (AdaptiveSequential.Step earlier) :=
  (SignatureKaposiKovacsComputedAtlas.check classifier).bind fun atlas =>
    (Table.check sorts (singletonTable atlas.constructorType.generate) Assembly.classical).bind fun header =>
      install atlas earlier header printRoot (configure atlas header)

theorem installFromType_exact (step : AdaptiveSequential.Step earlier) :
    installFromType typed classifier earlier printRoot configure = some step ↔
      ∃ atlas : AtlasAt, SignatureKaposiKovacsComputedAtlas.check classifier = some atlas ∧
        ∃ header : HeaderAt atlas,
          Table.check sorts (singletonTable atlas.constructorType.generate) Assembly.classical = some header ∧
          install atlas earlier header printRoot (configure atlas header) = some step := by
  unfold installFromType
  simp only [Option.bind_eq_some_iff]

variable (accepted : (installFromType typed classifier earlier printRoot configure).isSome)

set_option hygiene false in
local notation "Selected" => (installFromType typed classifier earlier printRoot configure).get accepted

def installedChain : AdaptiveSequential.Chain earlier (Selected).next := .snoc .nil (Selected)

/-- The free model of the generated and admitted declaration has the original seed universal property. -/
theorem installed_initial {X Y : Diagram.{m,m,m} J} (seed : earlier.Rows X)
    (target : (Selected).next.Rows Y) (full : (Selected).next.Full target) (separated : RowImage.Separated target)
    (given : RowImage.Strict seed ((installedChain typed classifier earlier printRoot configure accepted).reduct target)) :
    let chain := installedChain typed classifier earlier printRoot configure accepted
    ∃ extension : RowImage.Strict (chain.freeStrictRows seed) target,
      (chain.strictSeed seed).thenMap (chain.restrictStrict extension) = given ∧
      ∀ other : RowImage.Strict (chain.freeStrictRows seed) target,
        (chain.strictSeed seed).thenMap (chain.restrictStrict other) = given → other = extension :=
  (installedChain typed classifier earlier printRoot configure accepted).free_strict_initial seed target full separated given

end
end Typed

end NatCubical.Glue.Sections.SignatureGeneratedClauseAssembly
