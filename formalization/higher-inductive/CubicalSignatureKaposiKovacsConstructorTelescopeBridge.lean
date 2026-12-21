import CubicalSignatureKaposiKovacsConstructorBoundaryBridge

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsConstructorTelescopeBridge

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named (Names)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType checkSignature)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureCompleteSignature (Locals TypeHost)
open SignatureKaposiKovacsDeclarativeTelescope (SignatureDerives TypeDerives signature_elaborate_iff)
open SignatureKaposiKovacsConstructorBoundaryBridge (lexicalType TypeAgrees checkedTypeRecipe checkedType_lexical)
open SignatureIntrinsicBoundaries (BinderSource AppendSource PointwiseReady lowerer lowerer_exact compileWithIntrinsicBodies)
open SignatureLexicalGuardCertification (Declaration Trace Checked)
open SignatureDeclarationTelescope (Telescope)

universe u v m

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

set_option hygiene false in
local notation "Binder" => BinderSource.{m,u} (C := C) (sorts := sorts) (sortEq := sortEq)
  (VarLabel := VarLabel) (Token := Token)

/-- A written constructor carries its original two-zone type and
    its symbolic source reader at a checked prefix. -/
structure Constructor where
  type : RawType
  binder : Binder

abbrev Constructor.lexical {TermSyntax : Type v} (translate : RawTerm → TermSyntax) (decl : Constructor (C := C) (sorts := sorts)
    (sortEq := sortEq) (VarLabel := VarLabel) (Token := Token)) : Declaration TermSyntax Binder :=
  ⟨decl.binder, lexicalType translate decl.type⟩

variable {TermSyntax : Type v} (native : Host.{u}) (lexical : TypeHost.{u,v} TermSyntax) (translate : RawTerm → TermSyntax)

set_option hygiene false in
local notation "Constructors" => Constructor (C := C) (sorts := sorts) (sortEq := sortEq)
  (VarLabel := VarLabel) (Token := Token)

/-- Each local witness belongs to its precise native and adaptive prefix.
    The symbolic source chosen by its binder and the new guards are
    checked locally before the following declaration is considered. -/
structure Field (scope : Scope.{u}) (earlier : Stage) (written : Constructors) where
  formed : TypeForm scope.total
  type : TypeDerives native scope written.type formed
  agrees : TypeAgrees lexical translate (checkedTypeRecipe type)
  source : AppendSource earlier
  selected : written.binder scope.total scope.locals formed earlier = some source
  clauses : PointwiseReady source
  guards : (clauses.selected source).request.Evidence

namespace Field

variable {native lexical translate}
  {scope : Scope.{u}} {earlier : Stage} {written : Constructors}
  (field : Field native lexical translate scope earlier written)

abbrev request := (field.clauses.selected field.source).request
abbrev nextScope := scope.bind field.formed
abbrev nextStage := field.request.next field.guards

theorem lexical_type :
    SignatureCompleteSignature.Types.Derives lexical scope.total scope.locals (written.lexical translate).type field.formed :=
  checkedType_lexical lexical translate field.type field.agrees

theorem lowers :
    lowerer scope.total scope.locals (written.lexical translate) field.formed earlier = some field.request :=
  lowerer_exact.mpr ⟨field.source, field.selected, field.clauses.selected field.source, rfl⟩

end Field

/-- A finite certificate feeds each declaration the exact scope and
    adaptive stage produced by its predecessor. -/
inductive Certificate :
    Scope.{u} → Stage → List Constructors → Scope.{u} → Stage → Type (max (u+2) (m+1)) where
  | empty (scope : Scope.{u}) (stage : Stage) :
      Certificate scope stage [] scope stage
  | extend {scope finish : Scope.{u}} {earlier terminal : Stage}
      {first : Constructors} {rest : List Constructors}
      (field : Field native lexical translate scope earlier first)
      (tail : Certificate field.nextScope field.nextStage rest finish terminal) :
      Certificate scope earlier (first :: rest) finish terminal

/-- An original written position selects the actual native scope,
    adaptive prefix, and local witness for that constructor. -/
structure Sample (written : Constructors) where
  scope : Scope.{u}
  earlier : Stage
  field : Field native lexical translate scope earlier written

namespace Certificate

variable {native lexical translate}
  {scope finish : Scope.{u}} {earlier terminal : Stage} {written : List Constructors}
  (cert : Certificate native lexical translate scope earlier written finish terminal)

/-- Use exactly the native chosen type at each lexical binding. -/
def telescope : {scope finish : Scope.{u}} → {earlier terminal : Stage} → {written : List Constructors} →
    Certificate native lexical translate scope earlier written finish terminal → Telescope Locals scope.total
  | _, _, _, _, _, .empty _ _ => .empty
  | _, _, _, _, _, .extend field tail =>
    .extend (SignatureCompleteSignature.bind _ field.formed) (telescope tail)

def trace : Trace lexical lowerer scope.total scope.locals earlier (written.map (Constructor.lexical translate))
    cert.telescope terminal := by
  induction cert with
  | empty => exact .empty
  | extend field tail continuation =>
    exact .extend field.formed field.lexical_type field.request field.lowers field.guards continuation

def accepted : Checked lexical lowerer scope.total scope.locals earlier (written.map (Constructor.lexical translate)) :=
  ⟨terminal, cert.telescope, cert.trace⟩

def sample : {scope finish : Scope.{u}} → {earlier terminal : Stage} → {written : List Constructors} →
    Certificate native lexical translate scope earlier written finish terminal →
    (position : Fin written.length) → Sample native lexical translate written[position]
  | _, _, _, _, _, .empty _ _, position => Fin.elim0 position
  | _, _, _, _, _, .extend field tail, position =>
    Fin.cases ⟨_, _, field⟩ (fun later => sample tail later) position

private def lexicalPosition (written : List Constructors) (position : Fin written.length) :
    Fin (written.map (Constructor.lexical translate)).length :=
  ⟨position.val, by simpa only [List.length_map] using position.isLt⟩

/-- Selecting a source position in the actual compiler trace recovers
    the very scope, type, and local request of its checked native sample. -/
theorem sample_exact (position : Fin written.length) :
    let sample := cert.sample position
    let picked := cert.accepted.entry (lexicalPosition (translate := translate) written position)
    picked.context = sample.scope.total ∧ HEq picked.locals sample.scope.locals ∧
      picked.earlier = sample.earlier ∧ HEq picked.formed sample.field.formed ∧
      HEq picked.request sample.field.request ∧ HEq picked.evidence sample.field.guards := by
  induction cert with
  | empty => exact Fin.elim0 position
  | extend field tail ih =>
    refine Fin.cases ?_ (fun later => ?_) position
    · exact ⟨rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
    · exact ih later

include cert in
theorem native_signature : SignatureDerives native scope (written.map Constructor.type) finish := by
  induction cert with
  | empty => exact .empty _
  | extend field _ tail => exact .extend field.type tail

include cert in
theorem native_replay :
    checkSignature native scope (written.map Constructor.type) = some finish :=
  signature_elaborate_iff.mpr cert.native_signature

theorem lexical_finish :
    cert.telescope.total = finish.total ∧ HEq (cert.telescope.finalLocals scope.locals) finish.locals := by
  induction cert with
  | empty => exact ⟨rfl, HEq.rfl⟩
  | extend _ _ ih => exact ih

theorem native_parameters :
    finish.base = scope.base ∧ HEq (cert.telescope.projection.thenMap scope.parameters) finish.parameters := by
  induction cert with
  | empty =>
    exact ⟨rfl, heq_of_eq (Map.equal_of_apply_eq fun _ => rfl)⟩
  | extend field tail ih =>
    refine ⟨ih.1, ?_⟩
    exact (heq_of_eq (Map.equal_of_apply_eq fun _ => rfl)).trans ih.2

/-- Replay the full lexical and adaptive compiler on the same written
    signature, returning the actual terminal model over the original seed. -/
theorem compiles {X : Diagram.{m,m,m} J} (seed : earlier.Rows X) :
    compileWithIntrinsicBodies lexical scope.total scope.locals earlier (written.map (Constructor.lexical translate)) seed =
      some ⟨cert.accepted, cert.accepted.freeModel seed⟩ :=
  SignatureLexicalGuardCertification.compileFree_iff seed cert.accepted _ |>.mpr rfl

theorem model_certified {X : Diagram.{m,m,m} J} (seed : earlier.Rows X) :
    terminal.Full (cert.accepted.freeModel seed).rows ∧ RowImage.Separated (cert.accepted.freeModel seed).rows :=
  ⟨cert.accepted.free_model_full seed, cert.accepted.free_model_separated seed⟩

/-- Relative strict initiality of the complete selected free model. -/
theorem initial {X Y : Diagram.{m,m,m} J} (seed : earlier.Rows X) (target : terminal.Rows Y)
    (full : terminal.Full target) (separated : RowImage.Separated target)
    (given : RowImage.Strict seed (cert.accepted.chain.reduct target)) :
    ∃ extension : RowImage.Strict (cert.accepted.freeModel seed).rows target,
      (cert.accepted.freeUnit seed).thenMap (cert.accepted.chain.restrictStrict extension) = given ∧
        ∀ other : RowImage.Strict (cert.accepted.freeModel seed).rows target,
          (cert.accepted.freeUnit seed).thenMap (cert.accepted.chain.restrictStrict other) = given → other = extension :=
  cert.accepted.free_model_initial seed target full separated given

end Certificate

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsConstructorTelescopeBridge
