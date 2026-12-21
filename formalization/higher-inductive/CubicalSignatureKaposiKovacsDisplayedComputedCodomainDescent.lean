import CubicalSignatureKaposiKovacsDisplayedScopedEvaluationAdequacy

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedCodomainDescent

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedScopedEvaluation (Reader evaluate evaluate_adequate readCode readCode_at_size)

universe u

/-- Product recovery follows these written children. Entering a code-valued
    positive application follows its actual operand, which can be a second
    computed application spine. -/
inductive Child : RawTerm → RawTerm → Prop where
  | function (source : RawTerm) (token : Nat) :
      Child source (.infinitaryApply source token)
  | codeMotive (type motive method endpoint proof : RawTerm) :
      Child motive (.codeJ type motive method endpoint proof)
  | memberMotive (type point motive method endpoint proof : RawTerm) :
      Child motive (.memberJ type point motive method endpoint proof)
  | codomain (token : Nat) (body : RawTerm) :
      Child body (.infinitaryProduct token body)
  | positiveArgument (function operand : RawTerm) :
      Child operand (.positiveApply function operand)

namespace Child

theorem smaller {inner outer : RawTerm} (step : Child inner outer) :
    sizeOf inner < sizeOf outer := by
  cases step <;> simp only [RawTerm.infinitaryApply.sizeOf_spec, RawTerm.codeJ.sizeOf_spec,
    RawTerm.memberJ.sizeOf_spec, RawTerm.infinitaryProduct.sizeOf_spec,
    RawTerm.positiveApply.sizeOf_spec] <;> omega

/-- A codomain-to-operand call can restart spine discovery. All such
    calls still decrease the size of the original written source. -/
theorem wellFounded : WellFounded Child :=
  Subrelation.wf (fun step => step.smaller) (measure (fun source : RawTerm => sizeOf source)).wf

end Child

/-- Count calls along a sequence of application prefixes, motive openings,
    external codomains and positive operands. Each call may spend a unit
    of the ancestor's source-size budget. -/
inductive Path : RawTerm → RawTerm → Nat → Prop where
  | here (source : RawTerm) : Path source source 0
  | descend {inner middle outer : RawTerm} {steps : Nat}
      (step : Child middle outer) (tail : Path inner middle steps) :
      Path inner outer (steps + 1)

namespace Path

theorem append {inner middle outer : RawTerm} {first rest : Nat}
    (fromOuter : Path middle outer first) (fromMiddle : Path inner middle rest) :
    Path inner outer (rest + first) := by
  induction fromOuter with
  | here => exact fromMiddle
  | descend step _ ih => exact .descend step ih

theorem size_le {inner outer : RawTerm} {steps : Nat} (path : Path inner outer steps) :
    sizeOf inner + steps ≤ sizeOf outer := by
  induction path with
  | here => omega
  | descend step _ lower =>
    have edge := step.smaller
    omega

theorem enough {inner outer : RawTerm} {steps depth : Nat} (path : Path inner outer steps)
    (budget : sizeOf outer ≤ depth) :
    sizeOf inner ≤ depth - steps := by
  have selected := path.size_le
  omega

/-- At any actual context reached by these calls, reading with the
    ancestor's remaining depth returns the complete selected checked code,
    including the same displayed witness. -/
theorem code_replays {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}}
    {over : Map P scope.total} (reader : Reader host over)
    {inner outer : RawTerm} {steps depth : Nat} (path : Path inner outer steps)
    (budget : sizeOf outer ≤ depth) :
    readCode (depth - steps) reader inner = readCode (sizeOf inner) reader inner :=
  readCode_at_size reader (path.enough budget)

/-- The same bound preserves the full scoped readback, including a member
    carrying the computed operand of a code-valued positive application. -/
theorem evaluate_replays {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}}
    {over : Map P scope.total} (reader : Reader host over)
    {inner outer : RawTerm} {steps depth : Nat} (path : Path inner outer steps)
    (budget : sizeOf outer ≤ depth) :
    evaluate (depth - steps) reader inner = evaluate (sizeOf inner) reader inner :=
  evaluate_adequate inner reader (depth - steps) (sizeOf inner) (path.enough budget) (Nat.le_refl _)

end Path

/-- One full restart from an outer code-J application to the operand of
    its nonliteral, code-valued codomain. Its descendant path can be
    appended to another restart after any further applications there. -/
theorem codeJ_positive_codomain_operand_path
    (type method endpoint proof family operand : RawTerm) (domain argument : Nat) :
    Path operand
      (.infinitaryApply (.codeJ type (.infinitaryProduct domain (.positiveApply family operand)) method endpoint proof)
        argument) 4 :=
  .descend (.function _ _) (.descend (.codeMotive _ _ _ _ _)
    (.descend (.codomain _ _) (.descend (.positiveArgument _ _) (.here _))))

/-- The same source route applies to member elimination, whose motive
    opens the checked member endpoint and proof. -/
theorem memberJ_positive_codomain_operand_path
    (type point method endpoint proof family operand : RawTerm) (domain argument : Nat) :
    Path operand
      (.infinitaryApply (.memberJ type point (.infinitaryProduct domain (.positiveApply family operand)) method endpoint proof)
        argument) 4 :=
  .descend (.function _ _) (.descend (.memberMotive _ _ _ _ _ _)
    (.descend (.codomain _ _) (.descend (.positiveArgument _ _) (.here _))))

/-- The successful or failed scoped operand reading itself is preserved
    when the four written calls reserve one unit apiece. This covers
    positive codomains whose operand is another computed (J) spine. -/
theorem codeJ_positive_codomain_operand_replays
    {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}}
    {over : Map P scope.total} (reader : Reader host over)
    (type method endpoint proof family operand : RawTerm) (domain argument : Nat) {depth : Nat}
    (budget : sizeOf
      (RawTerm.infinitaryApply
        (.codeJ type (.infinitaryProduct domain (.positiveApply family operand)) method endpoint proof)
        argument) ≤ depth) :
    evaluate (depth - 4) reader operand = evaluate (sizeOf operand) reader operand :=
  (codeJ_positive_codomain_operand_path type method endpoint proof family operand domain argument).evaluate_replays reader budget

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedCodomainDescent
