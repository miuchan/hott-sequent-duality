import CubicalSignatureLexicalGuardCertification
import CubicalSignatureAdaptiveSourceSemantics
import CubicalSignatureIntrinsicBoundaries

namespace NatCubical.Glue.Sections.SignatureLexicalGuardCertification

open SignatureIdentityCompiler (Context)
open SignatureCompleteSignature (Locals TypeHost)
open PrincipalMatching
open PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open DeclarativeRaw.Named (Names)
open LedgerIteration ConstructorCharts ScheduledTarget

universe u v w m

variable {TermSyntax : Type v} {Binder : Type w}
  {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {host : TypeHost.{u,v} TermSyntax} {lower : Lowerer.{u} C sorts sortEq VarLabel Token TermSyntax Binder}
  {Γ : Context.{u}} {locals : Locals Γ}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  {written : List (Declaration TermSyntax Binder)} {X Y : Diagram.{m,m,m} J}

namespace Checked

variable (accepted : Checked host lower Γ locals earlier written) (seed : earlier.Rows X)

/-- The carrier and separated rows are computed over the exact
terminal signature and the original assigned seed of the lexical run. -/
noncomputable def freeModel : AdaptiveSequential.Chain.Model accepted.terminal :=
  ⟨accepted.terminal.compiled.Free (accepted.chain.seedRows seed), accepted.chain.freeStrictRows seed⟩

theorem free_model_full : accepted.terminal.Full (accepted.freeModel seed).rows :=
  accepted.terminal.compiled.free_is_source_model (accepted.chain.seedRows seed)

theorem free_model_separated : RowImage.Separated (accepted.freeModel seed).rows :=
  accepted.terminal.compiled.free_separated (accepted.chain.seedRows seed)

/-- The domain read at a written declaration, after insertion through
its actual suffix, is the exact eligibility condition for its free rows. -/
theorem free_entry_fibres (position : Fin written.length)
    (op : (accepted.entry position).request.headers.signature.Operation)
    (inputs : (accepted.terminal.signature.head ((accepted.entry position).operation op)).inputs.scope.Env
      (accepted.freeModel seed).carrier) :
    let entry := accepted.entry position
    let operation := entry.operation op
    let widened := cast (congrArg (Signature.Context accepted.terminal.signature)
      (congrArg (fun head => head.inputs) (entry.suffix.head_embed (entry.freshOperation op))))
      (entry.suffix.widenContext (arity := (entry.admitted.signature.head (entry.freshOperation op)).inputs)
        (entry.evidence.read.domainScope op).context)
    let rows := (accepted.freeModel seed).rows
    widened.Valid rows inputs ↔ ∃ row : rows.Row operation, ∀ slot, rows.input row slot = inputs slot := by
  dsimp only
  rw [← (accepted.entry position).domain_in_final op]
  exact accepted.terminal.compiled.argument_fibres _ (accepted.free_model_full seed) _ inputs

noncomputable def freeUnit : RowImage.Strict seed (accepted.chain.reduct (accepted.freeModel seed).rows) :=
  accepted.chain.strictSeed seed

theorem free_model_initial (target : accepted.terminal.Rows Y) (full : accepted.terminal.Full target)
    (separated : RowImage.Separated target) (given : RowImage.Strict seed (accepted.chain.reduct target)) :
    ∃ extension : RowImage.Strict (accepted.freeModel seed).rows target,
      (accepted.freeUnit seed).thenMap (accepted.chain.restrictStrict extension) = given ∧
      ∀ other : RowImage.Strict (accepted.freeModel seed).rows target,
        (accepted.freeUnit seed).thenMap (accepted.chain.restrictStrict other) = given → other = extension :=
  accepted.chain.free_strict_initial seed target full separated given

/-- Each original signed law is read by the terminal raw checker and
holds at the actual corresponding restriction of every free-model row. -/
theorem free_original_endpoint (cell : accepted.terminal.compiled.scope.direct.Cell) (side : Bool)
    (row : (accepted.freeModel seed).rows.Row (accepted.terminal.written.cell cell)) :
    let output := accepted.freeModel seed
    let path := accepted.terminal.written.identity cell
    DeclarativeRaw.Expr.Reads ((accepted.terminal.compiled.scope.cells cell).ends side).direct
      (path.endpoint side) ∧
      DemandTerm.Eval output.rows (fun slot => output.rows.input row slot) ((path.endpoint side).lower C)
        ((output.carrier.carrier (accepted.terminal.signature.head (accepted.terminal.written.cell cell)).sort).restrict
          (output.rows.output row) (path.face side)) :=
  accepted.terminal.compiled.original_endpoint _ (accepted.free_model_full seed) cell side row

/-- A law checked in a written prefix holds with its widened
observation at the corresponding free rows of the terminal source. -/
theorem free_retains_law {prior : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
    (suffix : AdaptiveSequential.Chain prior accepted.terminal) {i d} (law : prior.written.Law i d) :
    ∃ retained : accepted.terminal.written.Law i d,
      accepted.terminal.written.equation retained = suffix.widenEquation (prior.written.equation law) ∧
      ∀ row : (accepted.freeModel seed).rows.Row (accepted.terminal.written.equation retained).op,
        let equation := accepted.terminal.written.equation retained
        let rows := (accepted.freeModel seed).rows
        DeclarativeRaw.Expr.Reads (accepted.terminal.certificate.original retained) equation.result ∧
          DemandTerm.Eval rows (fun slot => rows.input row slot) (equation.result.lower C)
            ((equation.lower C).observe (rows.output row)) := by
  obtain ⟨retained, exactLaw⟩ := suffix.inherited_equation law
  exact ⟨retained, exactLaw, accepted.terminal.compiled.free_original_law (accepted.chain.seedRows seed) retained⟩

/-- Reach the terminal model from the original declaration position,
fresh cell address and signed source endpoint. -/
theorem free_entry_cell (position : Fin written.length)
    (cell : (accepted.entry position).request.addition.Identity) (side : Bool) :
    let entry := accepted.entry position
    let name := entry.cellAddress cell
    ∃ retained : accepted.terminal.written.Law
        (entry.admitted.signature.head (entry.admitted.written.cell name)).sort
        (entry.admitted.written.dimension name),
      accepted.terminal.written.equation retained =
        entry.suffix.widenEquation (entry.admitted.written.equation (.endpoint name side)) ∧
      ∀ row : (accepted.freeModel seed).rows.Row (accepted.terminal.written.equation retained).op,
        let equation := accepted.terminal.written.equation retained
        let rows := (accepted.freeModel seed).rows
        DemandTerm.Eval rows (fun slot => rows.input row slot) (equation.result.lower C)
          ((equation.lower C).observe (rows.output row)) := by
  let entry := accepted.entry position
  obtain ⟨retained, exactLaw, evaluates⟩ :=
    accepted.free_retains_law seed entry.suffix (.endpoint (entry.cellAddress cell) side)
  exact ⟨retained, exactLaw, fun row => (evaluates row).2⟩

/-- Compute the free extension after each written declaration and
retain the actual input tuples of its final rows. -/
noncomputable abbrev successiveRows :
    accepted.terminal.Rows (accepted.chain.successive seed).carrier :=
  RowImage.image (accepted.chain.successive seed).rows

noncomputable def successiveUnit (empty : accepted.chain.length = 0 → earlier.Full seed) :
    RowImage.Strict seed (accepted.chain.reduct (accepted.successiveRows seed)) :=
  ⟨accepted.chain.successiveUnit seed,
    composeRows (accepted.chain.successiveUnitRows seed) (accepted.chain.restrictMap
      (RowImage.project (accepted.chain.successive seed).rows
        (accepted.chain.successive_full seed empty).1.functional).2)⟩

structure FreeComparison (empty : accepted.chain.length = 0 → earlier.Full seed) where
  forward : RowImage.Strict (accepted.successiveRows seed) (accepted.freeModel seed).rows
  backward : RowImage.Strict (accepted.freeModel seed).rows (accepted.successiveRows seed)
  forwardUnit : (accepted.successiveUnit seed empty).thenMap (accepted.chain.restrictStrict forward) =
    accepted.freeUnit seed
  backwardUnit : (accepted.freeUnit seed).thenMap (accepted.chain.restrictStrict backward) =
    accepted.successiveUnit seed empty
  leftInverse : forward.thenMap backward = RowImage.Strict.id (accepted.successiveRows seed)
  rightInverse : backward.thenMap forward = RowImage.Strict.id (accepted.freeModel seed).rows

/-- Adjoining the constructors one at a time and adjoining the exact
terminal signature at once give inverse strict maps over the seed. -/
theorem compare_free (empty : accepted.chain.length = 0 → earlier.Full seed) :
    Nonempty (accepted.FreeComparison seed empty) := by
  obtain ⟨comparison⟩ := accepted.chain.compare seed empty
  let staged := (accepted.chain.successive seed).rows
  let joint := (accepted.chain.oneShot seed).rows
  let stagedFull := accepted.chain.successive_full seed empty
  let jointFull := accepted.chain.oneShot_full seed
  let forward : RowImage.Strict (accepted.successiveRows seed) (accepted.freeModel seed).rows :=
    ((RowImage.rep staged).thenMap ⟨comparison.toOneShot, comparison.toOneShotRows⟩).thenMap
      (RowImage.project joint jointFull.1.functional)
  let backward : RowImage.Strict (accepted.freeModel seed).rows (accepted.successiveRows seed) :=
    ((RowImage.rep joint).thenMap ⟨comparison.toSuccessive, comparison.toSuccessiveRows⟩).thenMap
      (RowImage.project staged stagedFull.1.functional)
  refine ⟨⟨forward, backward, ?_, ?_, ?_, ?_⟩⟩
  · exact RowImage.Strict.ext (accepted.chain.reduct_separated _ (accepted.free_model_separated seed)) comparison.toOneShotUnit
  · exact RowImage.Strict.ext (accepted.chain.reduct_separated _ (RowImage.image_separated staged)) comparison.toSuccessiveUnit
  · exact RowImage.Strict.ext (RowImage.image_separated staged) comparison.successiveInverse
  · exact RowImage.Strict.ext (accepted.free_model_separated seed) comparison.oneShotInverse

end Checked

/-- Run the lexical and adaptive checks before returning the actual
free model of the emitted signature, on the original seed. -/
noncomputable def compileFree (host : TypeHost.{u,v} TermSyntax)
    (lower : Lowerer.{u} C sorts sortEq VarLabel Token TermSyntax Binder)
    (Γ : Context.{u}) (locals : Locals Γ)
    (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
    (written : List (Declaration TermSyntax Binder)) (seed : earlier.Rows X) :
    Option ((accepted : Checked host lower Γ locals earlier written) ×
      AdaptiveSequential.Chain.Model accepted.terminal) :=
  (compile host lower Γ locals earlier written).map fun accepted => ⟨accepted, accepted.freeModel seed⟩

/-- A successful model run has the identical lexical telescope,
terminal checker certificate, and relative free model. -/
theorem compileFree_iff (seed : earlier.Rows X) (accepted : Checked host lower Γ locals earlier written)
    (model : AdaptiveSequential.Chain.Model accepted.terminal) :
    compileFree host lower Γ locals earlier written seed = some ⟨accepted, model⟩ ↔
      model = accepted.freeModel seed := by
  rw [compileFree, compile_replay host lower accepted, Option.map_some]
  exact ⟨fun same => (eq_of_heq (Sigma.mk.inj (Option.some.inj same)).2).symm,
    fun same => same ▸ rfl⟩

end NatCubical.Glue.Sections.SignatureLexicalGuardCertification

namespace NatCubical.Glue.Sections.SignatureLexicalBoundaryLowering

open SignatureIdentityCompiler (Context)
open SignatureCompleteSignature (Locals TypeHost)
open SignatureLexicalGuardCertification (Declaration)
open PrincipalMatching
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named (Names)
open LedgerIteration

universe u v m

variable {TermSyntax : Type v}
  {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Binders" => BinderSource.{m,u} (C := C) (sorts := sorts) (sortEq := sortEq)
  (VarLabel := VarLabel) (Token := Token)

/-- Run the joint compiler with the lexical producer for every domain,
index and cell clause in the declaration's source. -/
noncomputable def compileWithClauses (host : TypeHost.{u,v} TermSyntax)
    (Γ : Context.{u}) (locals : Locals Γ)
    (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
    (written : List (Declaration TermSyntax Binders)) {X : Diagram.{m,m,m} J} (seed : earlier.Rows X) :=
  SignatureLexicalGuardCertification.compileFree host lowerer Γ locals earlier written seed

/-- Recovery by written position gives the source of every raw request.
Its accepted producer retains the original arguments and both endpoint
terms, which the terminal semantic theorems use at the same addresses. -/
theorem entry_source {host : TypeHost.{u,v} TermSyntax}
    {Γ : Context.{u}} {locals : Locals Γ}
    {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
    {written : List (Declaration TermSyntax Binders)}
    (accepted : SignatureLexicalGuardCertification.Checked host lowerer Γ locals earlier written)
    (position : Fin written.length) :
    let entry := accepted.entry position
    ∃ source : RequestSource entry.earlier entry.context entry.locals,
      written[position].binder entry.context entry.locals entry.formed entry.earlier = some source ∧
      ∃ produced : source.Accepted, produced.request = entry.request :=
  lowerer_exact.mp (accepted.entry position).lowered

end NatCubical.Glue.Sections.SignatureLexicalBoundaryLowering

namespace NatCubical.Glue.Sections.SignatureIntrinsicBoundaries

open SignatureIdentityCompiler (Context)
open SignatureCompleteSignature (Locals TypeHost)
open SignatureLexicalGuardCertification (Declaration Checked)
open PrincipalMatching
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named (Names)
open LedgerIteration

universe u v m

variable {TermSyntax : Type v}
  {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "Binders" => BinderSource.{m,u} (C := C) (sorts := sorts) (sortEq := sortEq)
  (VarLabel := VarLabel) (Token := Token)

/-- Produce symbolic bodies and check their guards before choosing
the free row model over the original seed. -/
noncomputable def compileWithIntrinsicBodies (host : TypeHost.{u,v} TermSyntax)
    (Γ : Context.{u}) (locals : Locals Γ)
    (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
    (written : List (Declaration TermSyntax Binders)) {X : Diagram.{m,m,m} J} (seed : earlier.Rows X) :=
  SignatureLexicalGuardCertification.compileFree host lowerer Γ locals earlier written seed

theorem entry_intrinsic_source {host : TypeHost.{u,v} TermSyntax}
    {Γ : Context.{u}} {locals : Locals Γ}
    {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
    {written : List (Declaration TermSyntax Binders)}
    (accepted : SignatureLexicalGuardCertification.Checked host lowerer Γ locals earlier written)
    (position : Fin written.length) :
    let entry := accepted.entry position
    ∃ source : AppendSource entry.earlier,
      written[position].binder entry.context entry.locals entry.formed entry.earlier = some source ∧
      ∃ translated : source.Accepted, translated.request = entry.request :=
  lowerer_exact.mp (accepted.entry position).lowered

end NatCubical.Glue.Sections.SignatureIntrinsicBoundaries
