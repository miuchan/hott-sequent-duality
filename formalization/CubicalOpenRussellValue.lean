import CubicalFaithfulFusionQuotient

namespace NatCubical.Glue.Sections.OpenRussellValue

open BoundSides (CubeSub)
open ComposedKanInference (Family Term)
open ComposedKanInference.NestedSystems.OpenPrograms (OpenExpr Environment MixedSubstitution)
open FaithfulCodeQuotient (SourceQuotient quoteEnvironment quoteOpen)
open ReadyCuts (Process)
open Russell (decodeFibrant nameMap_code decodeFibrant_classify)

variable {carrier : Family} {Γ Δ : List Family} {d e f : Nat}

abbrev Interpretation (carrier : Family) :=
  Map carrier.type.family.total russellUniverse.{0}

/-- Interpret the actual stored value of any checked open term as
a code in the ambient Russell universe. -/
def execute (meaning : Interpretation carrier) (term : OpenExpr Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e) : Process.{1,0} (Option (RussellCode.{0} e)) :=
  (term.execution env sub).bind (fun result => .done (result.map meaning.apply))

theorem execute_infer (meaning : Interpretation carrier) (term : OpenExpr Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    (execute meaning term env sub).run =
      (term.inferAt env sub).map (fun code => meaning.apply (carrier.codes.denote code)) := by
  rw [Process.run_exact, execute, Process.result_bind, term.execution_exact]
  exact Option.map_map _ _ _

/-- The formed type is precisely the actual Russell code at this
cube, with its whole displayed family and chosen Kan operation. -/
def formation (code : RussellCode.{0} d) :
    FormationCompiler.Derivation (representable d) code :=
  (decodeFibrant_classify code) ▸ .universeTerm code.classify

theorem native_decode (code : RussellCode.{0} d) :
    decodeFibrant (nameMap (context := russellUniverse.{0}) code) = code :=
  (congrArg decodeFibrant (nameMap_code code)).trans (decodeFibrant_classify code)

/-- Delay the next checked judgment until the open universe
calculation has supplied its actual type. -/
def cut {R : Type} (meaning : Interpretation carrier) (term : OpenExpr Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e)
    (body : (type : RussellCode.{0} e) → FormationCompiler.Derivation (representable e) type →
      Process.{0,0} (Option R)) : Process.{0,0} (Option R) :=
  (execute meaning term env sub).checkedBind fun type => body type (formation type)

theorem cut_beta {R : Type} (meaning : Interpretation carrier) (term : OpenExpr Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e)
    (body : (type : RussellCode.{0} e) → FormationCompiler.Derivation (representable e) type →
      Process.{0,0} (Option R)) :
    (cut meaning term env sub body).run =
      (term.inferAt env sub).bind (fun code =>
        let actual := meaning.apply (carrier.codes.denote code)
        (body actual (formation actual)).run) := by
  rw [Process.run_exact, cut, Process.result_checkedBind, ← Process.run_exact (execute meaning term env sub),
    execute_infer]
  cases term.inferAt env sub with
  | none => rfl
  | some code => exact (Process.run_exact _).symm

/-- Signed rechecking returns the restriction of the entire decoded
type, even if inference chooses a different carrier code. -/
theorem execute_pull (meaning : Interpretation carrier) (term : OpenExpr Γ carrier d)
    (env : Environment Γ d) (first : CubeSub d e) (next : CubeSub e f)
    {actual : RussellCode.{0} e} (ready : (execute meaning term env first).run = some actual) :
    (execute meaning term env (first.thenDo next)).run = some (actual.reindex (cubeMap next)) := by
  rw [execute_infer] at ready
  obtain ⟨original, inferred, exactCode⟩ := Option.map_eq_some_iff.mp ready
  obtain ⟨rewritten, rechecked, same⟩ := term.inferAt_stable env first next inferred
  rw [execute_infer, rechecked, Option.map_some]
  apply congrArg some
  rw [same, ← meaning.natural, exactCode]
  rfl

theorem execute_afterReindex (meaning : Interpretation carrier) (term : OpenExpr Γ carrier d)
    (env : Environment Γ d) (first : CubeSub d e) (next : CubeSub e f) :
    (execute meaning (term.reindex first) (env.reindex first) next).run =
      (execute meaning term env (first.thenDo next)).run := by
  rw [execute_infer, execute_infer]
  let interpretAt : carrier.At f → RussellCode.{0} f := meaning.apply
  exact ((Option.map_map interpretAt carrier.codes.denote _).symm.trans
    (congrArg (Option.map interpretAt) (term.inferAt_after_reindex env first next))).trans
    (Option.map_map interpretAt carrier.codes.denote _)

theorem execute_quote (meaning : Interpretation carrier) (term : OpenExpr Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    (execute (carrier := FaithfulCodeQuotient.family carrier) meaning (quoteOpen term)
      (quoteEnvironment Γ env) sub).run = (execute meaning term env sub).run := by
  rw [execute_infer (carrier := FaithfulCodeQuotient.family carrier) meaning (quoteOpen term) (quoteEnvironment Γ env),
    execute_infer meaning term env, FaithfulCodeQuotient.quote_open_infer, Option.map_map]
  rfl

def readClass (meaning : Interpretation carrier) (term : SourceQuotient Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e) : Process.{1,0} (Option (RussellCode.{0} e)) :=
  execute (carrier := FaithfulCodeQuotient.family carrier) meaning term.written (quoteEnvironment Γ env) sub

theorem readClass_exact (meaning : Interpretation carrier) (term : SourceQuotient Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    (readClass meaning term env sub).run = (term.inferAt env sub).map
      (fun code => meaning.apply ((FaithfulCodeQuotient.family carrier).codes.denote code)) :=
  execute_infer _ _ _ _

theorem readClass_normalize (meaning : Interpretation carrier) (term : SourceQuotient Γ carrier d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    (readClass meaning term.normalizeWithFusion env sub).run = (readClass meaning term env sub).run := by
  rw [readClass_exact, readClass_exact, SourceQuotient.normalizeWithFusion_inferAt]

theorem readClass_mixed (meaning : Interpretation carrier) {first next : SourceQuotient Γ carrier d}
    (path : SourceQuotient.StepsWithFusion first next) (substitution : MixedSubstitution Γ Δ d e)
    (env : Environment Δ e) (probe : CubeSub e f) :
    (readClass meaning (SourceQuotient.act substitution first) env probe).run =
      (readClass meaning (SourceQuotient.act substitution next) env probe).run := by
  rw [readClass_exact, readClass_exact,
    SourceQuotient.StepsWithFusion.inferAt_eq (SourceQuotient.mixed_pathsWithFusion substitution path) env probe]

end NatCubical.Glue.Sections.OpenRussellValue
