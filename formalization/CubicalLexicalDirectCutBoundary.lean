import CubicalLexicalDirectUniverse
import CubicalLexicalComputationSoundness

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutBoundary

open FormationCompiler (Derivation)
open DependentPaths (Ambient Endpoints BoundaryMatches endpointSite formPath abstractAt)
open Russell.UATransport (intervalProduct)
open Lexical (TypeReading WallReadings checkKanBoundary checkedEndpoints)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}

def pathResult {ambient : Ambient context} (form : Derivation _ ambient)
    (low : SurfaceAt scope (.pull form (endpointSite context false)))
    (high : SurfaceAt scope (.pull form (endpointSite context true)))
    (body : SurfaceAt (.dimension scope) form) (fits : BoundaryMatches body.member (checkedEndpoints form low high)) :
    SurfaceReading scope :=
  let endpoints : ∀ side, ParameterDecorated scope ((checkedEndpoints form low high) side)
    | false => low.term
    | true => high.term
  .ofDecorated (.pathAbstractAt endpoints body.term fits)

theorem pathResult_reading {ambient : Ambient context} (form : Derivation _ ambient)
    (low : SurfaceAt scope (.pull form (endpointSite context false)))
    (high : SurfaceAt scope (.pull form (endpointSite context true)))
    (body : SurfaceAt (.dimension scope) form) (fits : BoundaryMatches body.member (checkedEndpoints form low high)) :
    (pathResult form low high body fits).inferredMember =
      ⟨_, abstractAt body.member (checkedEndpoints form low high) fits, formPath form (checkedEndpoints form low high)⟩ := by
  change InferredMember.mk _ (abstractAt body.member (checkedEndpoints form low high) fits)
    (formPath body.term.read.formation (checkedEndpoints form low high)) = _
  rw [body.formation]

theorem pathResult_tree {ambient : Ambient context} (form : Derivation _ ambient)
    (low : SurfaceAt scope (.pull form (endpointSite context false)))
    (high : SurfaceAt scope (.pull form (endpointSite context true)))
    (body : SurfaceAt (.dimension scope) form) (fits : BoundaryMatches body.member (checkedEndpoints form low high)) :
    (pathResult form low high body fits).term.ruleTree =
      .node .pathAt [low.term.ruleTree, high.term.ruleTree, body.term.ruleTree] := rfl

/-- The checked endpoints are actual operands. Their sections define
both declared fibres of the result, and their proof trees are kept. -/
def path (host : LexicalHost) {ambient : Ambient context} (form : Derivation _ ambient)
    (lower upper : SurfaceReading scope) (body : SurfaceReading (.dimension scope)) : Option (SurfaceReading scope) := do
  let low ← lower.coerce host.conversions (.pull form (endpointSite context false))
  let high ← upper.coerce host.conversions (.pull form (endpointSite context true))
  let line ← body.coerce host.conversions form
  match host.pathBoundary ambient with
  | none => none
  | some boundary =>
    if accepted : boundary.test line.member (checkedEndpoints form low high) = true then
      some (pathResult form low high line ((boundary.exact _ _).mp accepted))
    else none

structure PathPremises (host : LexicalHost) {ambient : Ambient context} (form : Derivation _ ambient)
    (lower upper : SurfaceReading scope) (body : SurfaceReading (.dimension scope)) where
  low : SurfaceAt scope (.pull form (endpointSite context false))
  high : SurfaceAt scope (.pull form (endpointSite context true))
  line : SurfaceAt (.dimension scope) form
  lowChecked : lower.coerce host.conversions (.pull form (endpointSite context false)) = some low
  highChecked : upper.coerce host.conversions (.pull form (endpointSite context true)) = some high
  lineChecked : body.coerce host.conversions form = some line
  boundary : DependentPaths.BoundaryCheck ambient
  offered : host.pathBoundary ambient = some boundary
  fits : BoundaryMatches line.member (checkedEndpoints form low high)

def PathPremises.result {host : LexicalHost} {ambient : Ambient context} {form : Derivation _ ambient}
    {lower upper : SurfaceReading scope} {body : SurfaceReading (.dimension scope)}
    (checked : PathPremises host form lower upper body) : SurfaceReading scope :=
  pathResult form checked.low checked.high checked.line checked.fits

theorem path_exact (host : LexicalHost) {ambient : Ambient context} (form : Derivation _ ambient)
    (lower upper : SurfaceReading scope) (body : SurfaceReading (.dimension scope)) (result : SurfaceReading scope) :
    path host form lower upper body = some result ↔
      ∃ checked : PathPremises host form lower upper body, checked.result = result := by
  unfold path
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨low, lowChecked, high, highChecked, line, lineChecked, found⟩
    cases offered : host.pathBoundary ambient with
    | none =>
      rw [offered] at found
      cases found
    | some boundary =>
      rw [offered] at found
      change (if accepted : boundary.test line.member (checkedEndpoints form low high) = true then
        some (pathResult form low high line ((boundary.exact _ _).mp accepted)) else none) = some result at found
      by_cases valid : boundary.test line.member (checkedEndpoints form low high) = true
      · rw [dite_eq_left valid] at found
        exact ⟨⟨low, high, line, lowChecked, highChecked, lineChecked, boundary, offered,
          (boundary.exact _ _).mp valid⟩, Option.some.inj found⟩
      · rw [dite_eq_right valid] at found
        cases found
  · rintro ⟨checked, rfl⟩
    refine ⟨checked.low, checked.lowChecked, checked.high, checked.highChecked, checked.line, checked.lineChecked, ?_⟩
    rw [checked.offered]
    change (if accepted : checked.boundary.test checked.line.member (checkedEndpoints form checked.low checked.high) = true then
      some (pathResult form checked.low checked.high checked.line ((checked.boundary.exact _ _).mp accepted))
      else none) = some checked.result
    rw [dite_eq_left ((checked.boundary.exact _ _).mpr checked.fits)]
    rfl

/-- A face-local operand is indexed by the actual face of the supplied
formation. Its comparison to the partial type is checked on that face. -/
def glue (host : LexicalHost) (formed : DependentGlue.Formation context)
    (base : SurfaceReading scope) (part : SurfaceReading (.face scope formed.input.face)) : Option (SurfaceReading scope) := do
  let checkedBase ← base.coerce host.conversions formed.base
  let checkedPart ← part.coerce host.conversions formed.part
  match host.glueBoundary formed.input with
  | none => none
  | some boundary =>
    (ExpectedType.checkGlueBoundary formed checkedBase checkedPart boundary).map (fun result => .ofDecorated result.term)

structure GluePremises (host : LexicalHost) (formed : DependentGlue.Formation context)
    (base : SurfaceReading scope) (part : SurfaceReading (.face scope formed.input.face)) where
  whole : SurfaceAt scope formed.base
  localPart : SurfaceAt (.face scope formed.input.face) formed.part
  baseChecked : base.coerce host.conversions formed.base = some whole
  partChecked : part.coerce host.conversions formed.part = some localPart
  boundary : DependentGlue.BoundaryCheck formed.input
  offered : host.glueBoundary formed.input = some boundary
  fits : DependentGlue.Compatible formed.input whole.member localPart.member

def GluePremises.result {host : LexicalHost} {formed : DependentGlue.Formation context}
    {base : SurfaceReading scope} {part : SurfaceReading (.face scope formed.input.face)}
    (checked : GluePremises host formed base part) : SurfaceReading scope :=
  .ofDecorated (ExpectedType.introduceGlue formed checked.whole checked.localPart checked.fits).term

theorem GluePremises.result_reading {host : LexicalHost} {formed : DependentGlue.Formation context}
    {base : SurfaceReading scope} {part : SurfaceReading (.face scope formed.input.face)}
    (checked : GluePremises host formed base part) :
    checked.result.inferredMember = ⟨_, DependentGlue.introduce formed.input formed.extension checked.whole.member
      checked.localPart.member checked.fits, formed.tree⟩ := rfl

theorem GluePremises.result_tree {host : LexicalHost} {formed : DependentGlue.Formation context}
    {base : SurfaceReading scope} {part : SurfaceReading (.face scope formed.input.face)}
    (checked : GluePremises host formed base part) :
    checked.result.term.ruleTree = .node .glue [checked.whole.term.ruleTree, checked.localPart.term.ruleTree] := rfl

theorem glue_exact (host : LexicalHost) (formed : DependentGlue.Formation context)
    (base : SurfaceReading scope) (part : SurfaceReading (.face scope formed.input.face)) (result : SurfaceReading scope) :
    glue host formed base part = some result ↔
      ∃ checked : GluePremises host formed base part, checked.result = result := by
  unfold glue
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨whole, baseChecked, localPart, partChecked, found⟩
    cases offered : host.glueBoundary formed.input with
    | none =>
      rw [offered] at found
      cases found
    | some boundary =>
      rw [offered] at found
      change (ExpectedType.checkGlueBoundary formed whole localPart boundary).map (fun item => .ofDecorated item.term) = some result at found
      by_cases valid : boundary.test whole.member localPart.member = true
      · simp only [ExpectedType.checkGlueBoundary, dite_eq_left valid, Option.map_some] at found
        exact ⟨⟨whole, localPart, baseChecked, partChecked, boundary, offered, (boundary.exact _ _).mp valid⟩,
          Option.some.inj found⟩
      · simp only [ExpectedType.checkGlueBoundary, dite_eq_right valid, Option.map_none] at found
        cases found
  · rintro ⟨checked, rfl⟩
    refine ⟨checked.whole, checked.baseChecked, checked.localPart, checked.partChecked, ?_⟩
    rw [checked.offered]
    change (ExpectedType.checkGlueBoundary formed checked.whole checked.localPart checked.boundary).map
      (fun item => .ofDecorated item.term) = some checked.result
    simp only [ExpectedType.checkGlueBoundary, dite_eq_left ((checked.boundary.exact _ _).mpr checked.fits), Option.map_some]
    rfl

/-- The table contains whole wall operands in their actual restricted
interval contexts, in the same order as the written guards. -/
structure KanOperands (scope : Telescope context count) where
  arity : Nat
  guards : Fin arity → WrittenFace scope
  terms : (i : Fin arity) → SurfaceReading (.dimension (.face scope (guards i).interpret.face))

namespace KanOperands

variable (operands : KanOperands scope)

abbrev faces : Fin operands.arity → DependentKan.Exterior context :=
  fun i => (operands.guards i).interpret

abbrev Checked {ambient : Ambient context} (form : Derivation _ ambient) (i : Fin operands.arity) : Type 1 :=
  SurfaceAt (.dimension (.face scope (operands.faces i).face)) (.pull form (operands.faces i).includeInterval)

def checkAt (conversions : Conversions) {ambient : Ambient context} (form : Derivation _ ambient)
    (i : Fin operands.arity) : Option (operands.Checked form i) :=
  (operands.terms i).coerce conversions (.pull form (operands.faces i).includeInterval)

abbrev checkedTable {ambient : Ambient context} (form : Derivation _ ambient)
    (checked : ∀ i, operands.Checked form i) : WallReadings scope form :=
  ⟨operands.arity, operands.guards, checked⟩

end KanOperands

variable {ambient : TypeReading (intervalProduct context)}

/-- Reuse the lexical checked box once the cap and each whole wall have
been converted at their literal formations. The finite traversal keeps
the index-dependent row types. -/
def compose (host : LexicalHost) (ambient : TypeReading (intervalProduct context))
    (cap : SurfaceReading scope) (operands : KanOperands scope) : Option (SurfaceReading scope) := do
  let lower ← cap.coerce host.conversions (.pull ambient.expected.form (endpointSite context false))
  let walls ← allTable (operands.checkAt host.conversions ambient.expected.form)
  checkKanBoundary host (ambient := ambient) lower (operands.checkedTable _ walls)

structure KanPremises (host : LexicalHost) (ambient : TypeReading (intervalProduct context))
    (cap : SurfaceReading scope) (operands : KanOperands scope) where
  lower : SurfaceAt scope (.pull ambient.expected.form (endpointSite context false))
  walls : ∀ i, operands.Checked ambient.expected.form i
  capChecked : cap.coerce host.conversions (.pull ambient.expected.form (endpointSite context false)) = some lower
  wallsChecked : ∀ i, operands.checkAt host.conversions ambient.expected.form i = some (walls i)
  boundary : DependentKan.BoundaryCheck operands.faces ambient.expected.type
  offered : host.kanBoundary operands.faces ambient.expected.type = some boundary
  fits : DependentKan.Valid operands.faces lower.member (fun i => (walls i).member)

def KanPremises.result {host : LexicalHost} {cap : SurfaceReading scope} {operands : KanOperands scope}
    (checked : KanPremises host ambient cap operands) : SurfaceReading scope :=
  .ofDecorated (.compose operands.faces operands.guards rfl ambient.expected.form checked.lower.term
    (fun i => (checked.walls i).term) checked.fits)

theorem KanPremises.result_reading {host : LexicalHost} {cap : SurfaceReading scope} {operands : KanOperands scope}
    (checked : KanPremises host ambient cap operands) :
    checked.result.inferredMember = ⟨_, DependentKan.compose checked.fits, .pull ambient.expected.form (endpointSite context true)⟩ :=
  rfl

theorem KanPremises.result_tree {host : LexicalHost} {cap : SurfaceReading scope} {operands : KanOperands scope}
    (checked : KanPremises host ambient cap operands) :
    checked.result.term.ruleTree =
      .node .kan (checked.lower.term.ruleTree :: List.ofFn (fun i => (checked.walls i).term.ruleTree)) := rfl

private theorem kan_boundary_exact (host : LexicalHost) (operands : KanOperands scope)
    (lower : SurfaceAt scope (.pull ambient.expected.form (endpointSite context false)))
    (walls : ∀ i, operands.Checked ambient.expected.form i) (result : SurfaceReading scope) :
    checkKanBoundary host (ambient := ambient) lower (operands.checkedTable _ walls) = some result ↔
      ∃ boundary, host.kanBoundary operands.faces ambient.expected.type = some boundary ∧
        ∃ fits : DependentKan.Valid operands.faces lower.member (fun i => (walls i).member),
          SurfaceReading.ofDecorated (.compose operands.faces operands.guards rfl ambient.expected.form lower.term
            (fun i => (walls i).term) fits) = result := by
  unfold checkKanBoundary
  dsimp only [KanOperands.checkedTable, KanOperands.faces]
  cases picked : host.kanBoundary (fun i => (operands.guards i).interpret) ambient.expected.type with
  | none => simp
  | some boundary =>
    dsimp only
    constructor
    · intro found
      by_cases accepted : boundary.test lower.member (fun i => (walls i).member) = true
      · rw [dite_eq_left accepted] at found
        exact ⟨boundary, rfl, (boundary.exact _ _).mp accepted, Option.some.inj found⟩
      · rw [dite_eq_right accepted] at found
        cases found
    · rintro ⟨chosen, same, fits, rfl⟩
      cases Option.some.inj same
      rw [dite_eq_left ((boundary.exact _ _).mpr fits)]

theorem compose_exact (host : LexicalHost) (ambient : TypeReading (intervalProduct context))
    (cap : SurfaceReading scope) (operands : KanOperands scope) (result : SurfaceReading scope) :
    compose host ambient cap operands = some result ↔
      ∃ checked : KanPremises host ambient cap operands, checked.result = result := by
  unfold compose
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨lower, capChecked, walls, wallsChecked, accepted⟩
    obtain ⟨boundary, offered, fits, read⟩ := (kan_boundary_exact host operands lower walls result).mp accepted
    exact ⟨⟨lower, walls, capChecked, fun i => allTable_get wallsChecked i, boundary, offered, fits⟩, read⟩
  · rintro ⟨checked, rfl⟩
    exact ⟨checked.lower, checked.capChecked, checked.walls,
      allTable_complete _ checked.walls checked.wallsChecked,
      (kan_boundary_exact host operands checked.lower checked.walls checked.result).mpr
        ⟨checked.boundary, checked.offered, checked.fits, rfl⟩⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutBoundary
