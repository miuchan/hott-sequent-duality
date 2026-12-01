import CubicalLexicalElaboration
import CubicalLexicalDeclarations

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open BoundSides (Dimension)
open FormationCompiler (Derivation)
open Russell.UATransport (intervalProduct)

/-- Lexical contexts count ordinary and dimension binders independently.
A face restricts the preceding context without consuming either index. -/
inductive LexicalContext : Nat → Nat → Type
  | empty : LexicalContext 0 0
  | term (earlier : LexicalContext terms dimensions) (type : LexicalType terms dimensions) :
      LexicalContext (terms + 1) dimensions
  | dimension (earlier : LexicalContext terms dimensions) : LexicalContext terms (dimensions + 1)
  | face (earlier : LexicalContext terms dimensions) (guard : Dimension dimensions) : LexicalContext terms dimensions

/-- Retain the declared formation of each term variable at its actual
prefix. Geometry changes the variable's parameter map but leaves its
prefix type and declared formation intact. -/
structure ContextReading (terms dimensions : Nat) where
  context : Presheaf.{0}
  scope : Telescope context terms
  dimensionCount : scope.dimensionCount = dimensions
  declaration : VariableDeclarations scope

namespace ContextReading

def empty (parameters : Presheaf.{0}) : ContextReading 0 0 :=
  ⟨parameters, .empty parameters, rfl, VariableDeclarations.default _⟩

def withTerm (before : ContextReading terms dimensions) (type : ExpectedType before.context) :
    ContextReading (terms + 1) dimensions :=
  ⟨type.type.family.total, .term before.scope type.type, before.dimensionCount,
    before.declaration.termExtension type.form⟩

def withDimension (before : ContextReading terms dimensions) : ContextReading terms (dimensions + 1) :=
  ⟨intervalProduct before.context, .dimension before.scope, congrArg (· + 1) before.dimensionCount,
    before.declaration.dimensionExtension⟩

def scopedGuard (before : ContextReading terms dimensions) (guard : Dimension dimensions) :
    Dimension before.scope.dimensionCount :=
  before.dimensionCount.symm ▸ guard

def guardFace (before : ContextReading terms dimensions) (guard : Dimension dimensions) : Face before.context :=
  before.scope.faceOfExpression (before.scopedGuard guard)

def withFace (before : ContextReading terms dimensions) (guard : Dimension dimensions) :
    ContextReading terms dimensions :=
  ⟨(before.guardFace guard).context, .face before.scope (before.guardFace guard), before.dimensionCount,
    before.declaration.faceExtension (before.guardFace guard)⟩

def readType (host : LexicalHost) (before : ContextReading terms dimensions) (type : LexicalType terms dimensions) :
    Option (Lexical.TypeReading before.context) :=
  Lexical.inferTypeWithDeclarations host before.scope before.declaration (before.dimensionCount.symm ▸ type)

def synthesize (host : LexicalHost) (reading : ContextReading terms dimensions) (term : LexicalTerm terms dimensions) :
    Option (SurfaceReading reading.scope) :=
  Lexical.synthesizeWithDeclarations host reading.scope reading.declaration (reading.dimensionCount.symm ▸ term)

def check (host : LexicalHost) (reading : ContextReading terms dimensions) (term : LexicalTerm terms dimensions)
    (expected : Lexical.TypeReading reading.context) : Option (SurfaceAt reading.scope expected.expected.form) :=
  Lexical.checkWithDeclarations host reading.scope reading.declaration (reading.dimensionCount.symm ▸ term) expected

def readVariable (reading : ContextReading terms dimensions) (index : Fin terms) : SurfaceReading reading.scope :=
  reading.declaration.readVariable index

private theorem variable_transport {before after : Nat} (same : before = after) (index : Fin terms) :
    (same ▸ (LexicalTerm.variable index : LexicalTerm terms before)) = LexicalTerm.variable index := by
  subst after
  rfl

theorem synthesize_variable (host : LexicalHost) (reading : ContextReading terms dimensions) (index : Fin terms) :
    reading.synthesize host (.variable index) = some (reading.readVariable index) := by
  unfold synthesize readVariable
  rw [variable_transport, Lexical.synthesizeWithDeclarations]

theorem withTerm_variableForm_zero (before : ContextReading terms dimensions) (type : ExpectedType before.context) :
    (before.withTerm type).declaration.variableForm 0 = .pull type.form type.type.family.projection := rfl

/-- The guard is interpreted as the actual full formula at the current
site. This compares all subsequent signed restrictions as extents. -/
theorem withFace_presentation (before : ContextReading terms dimensions) (guard : Dimension dimensions)
    (site : before.context.At d) :
    Extent.atParameter (before.guardFace guard) site =
      Extent.formula (before.scope.quoteExpression site (before.scopedGuard guard)).val :=
  before.scope.faceOfExpression_presentation site (before.scopedGuard guard)

end ContextReading

namespace LexicalContext

/-- Read outermost binders first. A type declaration is checked in
precisely the telescope compiled from its prefix. -/
def compileAt (host : LexicalHost) (parameters : Presheaf.{0}) :
    {terms dimensions : Nat} → LexicalContext terms dimensions → Option (ContextReading terms dimensions)
  | _, _, .empty => some (ContextReading.empty parameters)
  | _, _, .term earlier type => do
    let before ← compileAt host parameters earlier
    let domain ← before.readType host type
    return before.withTerm domain.expected
  | _, _, .dimension earlier => (compileAt host parameters earlier).map ContextReading.withDimension
  | _, _, .face earlier guard => (compileAt host parameters earlier).map fun before => before.withFace guard

def compile (host : LexicalHost) (code : LexicalContext terms dimensions) : Option (ContextReading terms dimensions) :=
  code.compileAt host PresheafNat.terminal

@[simp] theorem compileAt_empty (host : LexicalHost) (parameters : Presheaf.{0}) :
    LexicalContext.empty.compileAt host parameters = some (ContextReading.empty parameters) := rfl

theorem compileAt_term_iff (host : LexicalHost) (parameters : Presheaf.{0})
    (earlier : LexicalContext terms dimensions) (type : LexicalType terms dimensions)
    (result : ContextReading (terms + 1) dimensions) :
    (LexicalContext.term earlier type).compileAt host parameters = some result ↔
      ∃ before, earlier.compileAt host parameters = some before ∧
        ∃ domain, before.readType host type = some domain ∧ before.withTerm domain.expected = result := by
  simp only [compileAt, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq]

theorem compileAt_term_none_iff (host : LexicalHost) (parameters : Presheaf.{0})
    (earlier : LexicalContext terms dimensions) (type : LexicalType terms dimensions) :
    (LexicalContext.term earlier type).compileAt host parameters = none ↔
      earlier.compileAt host parameters = none ∨
        ∃ before, earlier.compileAt host parameters = some before ∧ before.readType host type = none := by
  cases accepted : earlier.compileAt host parameters with
  | none => simp [compileAt, accepted]
  | some before =>
    cases chosen : before.readType host type <;> simp [compileAt, accepted, chosen]

theorem compileAt_dimension_iff (host : LexicalHost) (parameters : Presheaf.{0})
    (earlier : LexicalContext terms dimensions) (result : ContextReading terms (dimensions + 1)) :
    (LexicalContext.dimension earlier).compileAt host parameters = some result ↔
      ∃ before, earlier.compileAt host parameters = some before ∧ before.withDimension = result :=
  Option.map_eq_some_iff

theorem compileAt_face_iff (host : LexicalHost) (parameters : Presheaf.{0})
    (earlier : LexicalContext terms dimensions) (guard : Dimension dimensions) (result : ContextReading terms dimensions) :
    (LexicalContext.face earlier guard).compileAt host parameters = some result ↔
      ∃ before, earlier.compileAt host parameters = some before ∧ before.withFace guard = result :=
  Option.map_eq_some_iff

theorem compileAt_dimension_none_iff (host : LexicalHost) (parameters : Presheaf.{0})
    (earlier : LexicalContext terms dimensions) :
    (LexicalContext.dimension earlier).compileAt host parameters = none ↔ earlier.compileAt host parameters = none :=
  Option.map_eq_none_iff

theorem compileAt_face_none_iff (host : LexicalHost) (parameters : Presheaf.{0})
    (earlier : LexicalContext terms dimensions) (guard : Dimension dimensions) :
    (LexicalContext.face earlier guard).compileAt host parameters = none ↔ earlier.compileAt host parameters = none :=
  Option.map_eq_none_iff

end LexicalContext

namespace LexicalContextExample

open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalEndpoint)

private def terminalMap (context : Presheaf.{0}) : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩

private def natType (context : Presheaf.{0}) : ExpectedType context :=
  ⟨fibrantNat.reindex (terminalMap context), .pull (.given fibrantNat) (terminalMap context)⟩

private def host : LexicalHost where
  conversions := ⟨fun _ _ => none⟩
  typeName := fun {context} {_} _ label => if label == 0 then some (natType context) else none
  termName _ _ := none
  pathHead _ := none
  pathBoundary _ := none
  glueBoundary _ := none
  kanBoundary _ _ := none

private def negative : Dimension 1 := .literal 0 false

private def mixed (bound : LexicalType 0 0) : LexicalContext 1 1 :=
  .face (.dimension (.term .empty bound)) negative

private def openNat : ContextReading 1 1 := ((ContextReading.empty terminal).withTerm (natType terminal)).withDimension
private def guardedNat : ContextReading 1 1 := openNat.withFace negative

private def atSide (side : Bool) : openNat.context.At 0 := (⟨(), (7 : Nat)⟩, intervalEndpoint side)

private def isGuarded (side : Bool) : Bool :=
  (openNat.scope.faceOfExpression_test (openNat.scopedGuard negative)).exposed (d := 0)
    (atSide side)

theorem mixed_context_compiles : (mixed (.name 0)).compile host = some guardedNat := by
  have chosen : (ContextReading.empty terminal).readType host (.name 0) = some ⟨natType terminal, none⟩ := by
    change Lexical.inferTypeWithDeclarations host (.empty terminal) (VariableDeclarations.default _) (.name 0) = _
    rw [Lexical.inferTypeWithDeclarations.eq_1]
    rfl
  simp [mixed, LexicalContext.compile, LexicalContext.compileAt, chosen, guardedNat, openNat]

theorem unknown_binder_rejected : (mixed (.name 1)).compile host = none := by
  have rejected : (ContextReading.empty terminal).readType host (.name 1) = none := by
    change Lexical.inferTypeWithDeclarations host (.empty terminal) (VariableDeclarations.default _) (.name 1) = _
    rw [Lexical.inferTypeWithDeclarations.eq_1]
    rfl
  simp [mixed, LexicalContext.compile, LexicalContext.compileAt, rejected]

theorem signed_guard_selects_only_lower_vertex : isGuarded false = true ∧ isGuarded true = false := ⟨rfl, rfl⟩

private def atLower : guardedNat.context.At 0 := ⟨atSide false, rfl⟩

theorem reads_actual_ordinary_variable :
    guardedNat.synthesize host (.variable 0) = some (guardedNat.readVariable 0) ∧
      ((guardedNat.readVariable 0).member.member.apply atLower).2 = (7 : Nat) :=
  ⟨guardedNat.synthesize_variable host 0, rfl⟩

private def findsProductVariable (reading : ContextReading 1 1) : Bool := (reading.readVariable 0).productHead.isSome

private def functionType : ExpectedType terminal :=
  let domain := natType terminal
  let fibre := natType domain.type.family.total
  ⟨domain.type.pi fibre.type, .pi domain.form fibre.form⟩

private def guardedFunction : ContextReading 1 1 :=
  (((ContextReading.empty terminal).withTerm functionType).withDimension).withFace negative

theorem product_binder_keeps_head :
    (mixed (.pi (.name 0) (.name 0))).compile host = some guardedFunction ∧ findsProductVariable guardedFunction = true := by
  have chosen : (ContextReading.empty terminal).readType host (.pi (.name 0) (.name 0)) = some ⟨functionType, none⟩ := by
    change Lexical.inferTypeWithDeclarations host (.empty terminal) (VariableDeclarations.default _)
      (.pi (.name 0) (.name 0)) = _
    rw [Lexical.inferTypeWithDeclarations.eq_2, Lexical.inferTypeWithDeclarations.eq_1]
    simp only [host, Nat.reduceBEq, ite_true, Option.bind_eq_bind, Option.bind_some, pure]
    erw [Lexical.inferTypeWithDeclarations.eq_1]
    rfl
  refine ⟨?_, rfl⟩
  simp [mixed, LexicalContext.compile, LexicalContext.compileAt, chosen, guardedFunction]

#guard ((mixed (.name 0)).compile host).isSome
#guard !((mixed (.name 1)).compile host).isSome
#guard isGuarded false && !(isGuarded true)
#guard (((mixed (.pi (.name 0) (.name 0))).compile host).map findsProductVariable).getD false

end LexicalContextExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
