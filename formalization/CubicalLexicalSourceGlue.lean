import CubicalLexicalGlueFormation
import CubicalLexicalJudgmentAdequacy
import CubicalParameterPathConfluenceObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalGlueSource

open BoundSides (Dimension)
open ScheduledRussellProducts (Small)
open Lexical (TypeReading)

/-- The written forward function and partial type live on the scoped
face. The extension name requests evidence for the actual checked map. -/
structure Written (terms dimensions : Nat) where
  guard : Dimension dimensions
  base : LexicalType terms dimensions
  part : LexicalType terms dimensions
  forward : LexicalTerm terms dimensions
  extension : Nat

variable {context : Presheaf.{0}} {count : Nat}

/-- Evaluate an ordinary nondependent function at the actual generic
argument of its displayed domain, then project out the pulled codomain. -/
def forwardMap {part base : Small context}
    (function : Section (part.pi (base.reindex part.family.projection))) :
    FamilyMap part.family.projection base.family.projection (Map.identityMap context) where
  value := (openBody function).member.thenMap (base.family.reindexFamilyMap part.family.projection).value
  over value := ((base.family.reindexFamilyMap part.family.projection).over ((openBody function).member.apply value)).trans
    (congrArg part.family.projection.apply ((openBody function).indexed value))

/-- Present a native forward family map as an ordinary function section.
Evaluating it at the generic argument returns the original map. -/
def forwardFunction {part base : Small context}
    (forward : FamilyMap part.family.projection base.family.projection (Map.identityMap context)) :
    Section (part.pi (base.reindex part.family.projection)) :=
  lambda (Section.recover (FormationCompiler.Comparison.canonical base part.family.projection) ⟨forward.value, forward.over⟩)

theorem forwardMap_forwardFunction {part base : Small context}
    (forward : FamilyMap part.family.projection base.family.projection (Map.identityMap context)) :
    forwardMap (forwardFunction forward) = forward := by
  let comparison := FormationCompiler.Comparison.canonical base part.family.projection
  let body := Section.recover comparison ⟨forward.value, forward.over⟩
  apply FamilyMap.equal_of_value_eq
  intro d value
  change comparison.map.value.apply ((openBody (lambda body)).member.apply value) = forward.value.apply value
  exact (congrArg (fun member => comparison.map.value.apply (member.apply value)) (pi_beta_open body)).trans
    (Section.recover_value comparison ⟨forward.value, forward.over⟩ value)

def forwardType (part base : ExpectedType context) : ExpectedType context :=
  ⟨_, .pi part.form (.pull base.form part.type.family.projection)⟩

def restrictedBase (exterior : DependentKan.Exterior context) (base : ExpectedType context) :
    ExpectedType exterior.face.context :=
  ⟨_, .pull base.form (forgetFace exterior.face)⟩

def forwardGoal (exterior : DependentKan.Exterior context) (base : ExpectedType context)
    (part : ExpectedType exterior.face.context) : TypeReading exterior.face.context :=
  ⟨forwardType part (restrictedBase exterior base), none⟩

/-- A supplier can certify the homotopy fibres of the actual checked
forward map at a given face. The ordinary checker supplies this map. -/
structure Host where
  lexical : LexicalHost
  extension : ∀ {context : Presheaf.{0}} {count : Nat} (_scope : Telescope context count)
    {part base : Small context} (forward : FamilyMap part.family.projection base.family.projection (Map.identityMap context)),
    Nat → Option (Data.FibreExtension (data := Data.fullFibreData forward) (cof := Cofibrations.original))

abbrev exterior (scope : Telescope context count) (guard : Dimension scope.dimensionCount) :=
  DependentKan.Exterior.scoped scope guard

/-- Keep the actual formed children and the checked function, so that
the native Glue extension refers to that exact forward map. -/
structure Reading (scope : Telescope context count) (guard : Dimension scope.dimensionCount) where
  base : TypeReading context
  part : TypeReading (exterior scope guard).face.context
  forward : SurfaceAt (.face scope (exterior scope guard).face)
    (forwardGoal (exterior scope guard) base.expected part.expected).expected.form
  extension : Data.FibreExtension (data := Data.fullFibreData (forwardMap forward.member)) (cof := Cofibrations.original)

namespace Reading

variable {scope : Telescope context count} {guard : Dimension scope.dimensionCount}

def data (read : Reading scope guard) : LexicalGlueType context :=
  ⟨exterior scope guard, read.base.expected, read.part.expected, ⟨forwardMap read.forward.member, read.extension⟩⟩

def formation (read : Reading scope guard) : DependentGlue.Formation context := read.data.formation

def asType (read : Reading scope guard) : TypeReading context := ⟨read.data.expected, none⟩

theorem native_formation (read : Reading scope guard) :
    read.asType.expected.form = .glue (input := read.data.displayed) read.base.expected.form
      read.part.expected.form read.data.extension := rfl

theorem selected (read : Reading scope guard) :
    Lexical.chooseGlue read.asType.expected = some ⟨_, .direct, .formed read.formation⟩ := rfl

theorem exact_face (read : Reading scope guard) : read.formation.input.face = (exterior scope guard).face := rfl

theorem exact_forward (read : Reading scope guard) {d : Nat} (value : read.part.expected.type.family.total.At d) :
    read.formation.input.forward.apply value =
      ((read.base.expected.type.family.reindexFamilyMap (forgetFace (exterior scope guard).face)).value.apply
        ((forwardMap read.forward.member).value.apply value)) := rfl

end Reading

/-- Check the base, then the part and forward term on the actual face.
The extension lookup occurs only once the forward map has been read. -/
def synthesize (host : Host) (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (written : Written count scope.dimensionCount) : Option (Reading scope written.guard) := do
  let base ← Lexical.inferTypeWithDeclarations host.lexical scope declarations written.base
  let guard := exterior scope written.guard
  let localScope := Telescope.face scope guard.face
  let localDeclarations := declarations.faceExtension guard.face
  let part ← Lexical.inferTypeWithDeclarations host.lexical localScope localDeclarations written.part
  let forward ← Lexical.checkWithDeclarations host.lexical localScope localDeclarations written.forward
    (forwardGoal guard base.expected part.expected)
  (host.extension localScope (forwardMap forward.member) written.extension).map
    (fun extension => ⟨base, part, forward, extension⟩)

/-- A written Glue type is formed by the independent lexical premises
in their actual scopes and the typed extension of the checked map. -/
inductive Forms (host : Host) (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (written : Written count scope.dimensionCount) : Reading scope written.guard → Prop
  | glue {base : TypeReading context} {part : TypeReading (exterior scope written.guard).face.context}
      {forward : SurfaceAt (.face scope (exterior scope written.guard).face)
        (forwardGoal (exterior scope written.guard) base.expected part.expected).expected.form}
      {extension : Data.FibreExtension (data := Data.fullFibreData (forwardMap forward.member)) (cof := Cofibrations.original)}
      (formedBase : Lexical.Forms host.lexical scope declarations written.base base)
      (formedPart : Lexical.Forms host.lexical (.face scope (exterior scope written.guard).face)
        (declarations.faceExtension (exterior scope written.guard).face) written.part part)
      (checkedForward : Lexical.Checks host.lexical (.face scope (exterior scope written.guard).face)
        (declarations.faceExtension (exterior scope written.guard).face) written.forward
        (forwardGoal (exterior scope written.guard) base.expected part.expected) forward)
      (chosen : host.extension (.face scope (exterior scope written.guard).face) (forwardMap forward.member)
        written.extension = some extension) :
      Forms host scope declarations written ⟨base, part, forward, extension⟩

private theorem synthesize_exact (host : Host) (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (written : Written count scope.dimensionCount) (read : Reading scope written.guard) :
    let guard := exterior scope written.guard
    let localScope := Telescope.face scope guard.face
    let localDeclarations := declarations.faceExtension guard.face
    synthesize host scope declarations written = some read ↔
      ∃ base, Lexical.inferTypeWithDeclarations host.lexical scope declarations written.base = some base ∧
        ∃ part, Lexical.inferTypeWithDeclarations host.lexical localScope localDeclarations written.part = some part ∧
          ∃ forward, Lexical.checkWithDeclarations host.lexical localScope localDeclarations written.forward
              (forwardGoal guard base.expected part.expected) = some forward ∧
            ∃ extension, host.extension localScope (forwardMap forward.member) written.extension = some extension ∧
              (⟨base, part, forward, extension⟩ : Reading scope written.guard) = read := by
  unfold synthesize
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff]

/-- Acceptance reflects the source formation judgment with the entire
actual reading, including all three children and the chosen extension. -/
theorem synthesize_iff (host : Host) (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (written : Written count scope.dimensionCount) (read : Reading scope written.guard) :
    synthesize host scope declarations written = some read ↔ Forms host scope declarations written read := by
  constructor
  · intro accepted
    obtain ⟨base, baseAt, part, partAt, forward, forwardAt, extension, offered, rfl⟩ :=
      (synthesize_exact host scope declarations written read).mp accepted
    exact .glue ((Lexical.inferType_iff host.lexical _ _ _ _).mp baseAt)
      ((Lexical.inferType_iff host.lexical _ _ _ _).mp partAt) ((Lexical.check_iff host.lexical _ _ _ _ _).mp forwardAt) offered
  · intro source
    cases source with
    | glue base part forward extension =>
      exact (synthesize_exact host scope declarations written _).mpr
        ⟨_, (Lexical.inferType_iff host.lexical _ _ _ _).mpr base,
          _, (Lexical.inferType_iff host.lexical _ _ _ _).mpr part,
          _, (Lexical.check_iff host.lexical _ _ _ _ _).mpr forward, _, extension, rfl⟩

namespace Example

open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct intervalEndpoint)
open PathConfluenceObstruction (registry eqIso)

private abbrev parameter := intervalProduct terminal
private abbrev scope := Telescope.dimension (Telescope.empty terminal)
private def negative : Dimension scope.dimensionCount := .literal ⟨0, by decide⟩ false
private abbrev guard := exterior scope negative
private abbrev faceContext := guard.face.context
private abbrev faceScope := Telescope.face scope guard.face
private def declarations := VariableDeclarations.default scope

private def natIn (context : Presheaf.{0}) : ExpectedType context :=
  let map : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩
  ⟨fibrantNat.reindex map, .pull (.given fibrantNat) map⟩

private def base := natIn parameter
private def part := restrictedBase guard base
private def expected := forwardGoal guard base part
private def identityMap := FamilyMap.identityFamily part.type.family.projection
private def function := forwardFunction identityMap

private def forwardName (scope : Telescope faceContext count) : SurfaceReading scope :=
  .ofDecorated (.given expected.expected.form function)

private noncomputable def types {context : Presheaf.{0}} {count : Nat} (_scope : Telescope context count)
    (label : Nat) : Option (ExpectedType context) := by
  classical
  exact if label = 0 then some (natIn context)
    else if equality : context = faceContext then
      if label = 1 then some (equality.symm ▸ part) else none
    else none

private noncomputable def terms {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    (label : Nat) : Option (SurfaceReading scope) := by
  classical
  by_cases equality : context = faceContext
  · subst context
    exact if label = 7 then some (forwardName scope) else none
  · exact none

private noncomputable def lexical : LexicalHost where
  conversions := registry
  typeName := types
  termName := terms
  pathHead _ := none
  pathBoundary _ := none
  glueBoundary _ := none
  kanBoundary _ _ := none

private noncomputable def supply {context : Presheaf.{0}} {part base : Small context}
    (forward : FamilyMap part.family.projection base.family.projection (Map.identityMap context)) (label : Nat) :
    Option (Data.FibreExtension (data := Data.fullFibreData forward) (cof := Cofibrations.original)) := by
  classical
  by_cases equal : part = base
  · subst base
    exact if named : forward = FamilyMap.identityFamily part.family.projection then
      if label = 0 then some (named.symm ▸ (FibrantIso.identity part).asRelativeEquivalence.fibreExtension) else none
    else none
  · exact none

private theorem supplyIdentity {context : Presheaf.{0}} {type : Small context}
    (forward : FamilyMap type.family.projection type.family.projection (Map.identityMap context))
    (same : forward = FamilyMap.identityFamily type.family.projection) :
    supply forward 0 = some (same.symm ▸ (FibrantIso.identity type).asRelativeEquivalence.fibreExtension) := by
  subst forward
  simp [supply]

private noncomputable def host : Host where
  lexical := lexical
  extension {_} {_} _ {_} {_} forward label := supply forward label
private def written : Written 0 scope.dimensionCount := ⟨negative, .name 0, .name 1, .name 7, 0⟩

private def checkedForward : SurfaceAt faceScope expected.expected.form :=
  ⟨_, .convert expected.expected.form (eqIso rfl) (forwardName faceScope).term, rfl⟩

private theorem actual_map : forwardMap checkedForward.member = identityMap :=
  forwardMap_forwardFunction identityMap

private def chosen : Data.FibreExtension (data := Data.fullFibreData (forwardMap checkedForward.member))
    (cof := Cofibrations.original) :=
  actual_map.symm ▸ (FibrantIso.identity part.type).asRelativeEquivalence.fibreExtension

private def read : Reading scope written.guard := ⟨⟨base, none⟩, ⟨part, none⟩, checkedForward, chosen⟩

private theorem formed : Forms host scope declarations written read := by
  have baseAt : Lexical.Forms lexical scope declarations (.name 0) ⟨base, none⟩ := .name rfl
  have partAt : Lexical.Forms lexical faceScope (declarations.faceExtension guard.face) (.name 1) ⟨part, none⟩ := by
    apply Lexical.Forms.name
    change types faceScope 1 = some part
    simp [types]
  have actual : Lexical.Synthesizes lexical faceScope (declarations.faceExtension guard.face) (.name 7) (forwardName faceScope) := by
    apply Lexical.Synthesizes.name
    change terms faceScope 7 = some (forwardName faceScope)
    simp [terms]
  have query : registry.query (forwardName faceScope).formation expected.expected.form = some (eqIso rfl) := by
    classical
    change (if same : expected.expected.type = expected.expected.type then some (eqIso same) else none) = _
    rw [dite_eq_left rfl]
    rfl
  have forwardAt : Lexical.Checks lexical faceScope (declarations.faceExtension guard.face) (.name 7) expected checkedForward :=
    .convert actual query
  have certificate : supply (forwardMap checkedForward.member) 0 = some chosen :=
    supplyIdentity _ actual_map
  exact .glue baseAt partAt forwardAt certificate

/-- A proper-face Glue formation is actually accepted from its written
children. The two vertices expose distinct face-test results, and the
selected native head uses the checked forward term and its extension. -/
theorem proper_face_glue_forms :
    synthesize host scope declarations written = some read ∧
    read.formation.input.test.exposed (d := 0) ((), intervalEndpoint false) = true ∧
    read.formation.input.test.exposed (d := 0) ((), intervalEndpoint true) = false ∧
    Lexical.chooseGlue read.asType.expected = some ⟨_, .direct, .formed read.formation⟩ :=
  ⟨(synthesize_iff host scope declarations written read).mpr formed, rfl, rfl, read.selected⟩

/-- With the same checked lexical inputs, removing the fibre extension
rejects the written Glue formation. -/
theorem missing_extension_rejected :
    let noCertificate : Host := { host with extension := fun {_} {_} _ {_} {_} _ _ => none }
    synthesize noCertificate scope declarations written = none := by
  intro noCertificate
  cases accepted : synthesize noCertificate scope declarations written with
  | none => rfl
  | some result =>
    have checked := (synthesize_iff noCertificate scope declarations written result).mp accepted
    cases checked with
    | glue _ _ _ offered => cases offered

end Example

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalGlueSource
