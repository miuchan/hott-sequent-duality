import CubicalNativeUnifiedNestedKanFull

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified

open Lexical (SubstitutionContext)

/-- A synthesizing raw term and the literal mixed cuts surrounding
    it. The index is the original written term at its actual scope. -/
inductive WrittenCutSpine :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → Written scope decls goal → Type 1 where
  | raw {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (term : Source .synth n scope.dimensionCount) : WrittenCutSpine (Written.raw term : Written scope decls .synth)
  | cuts {ctx : SubstitutionContext} (chain : NestedKanFull.Chain ctx)
      (term : Source .synth ctx.n ctx.source.dimensionCount) :
      WrittenCutSpine (chain.applyWritten (.raw term : Written ctx.source ctx.sourceDecls .synth))

namespace WrittenCutSpine

def push (ctx : SubstitutionContext) {mode : Judgement} {goal : Goal ctx.old mode}
    {body : Written ctx.source ctx.sourceDecls goal} (spine : WrittenCutSpine body) : WrittenCutSpine (.cut ctx body) := by
  cases ctx with
  | @mk old new n m source target written geometry sourceDecls targetDecls =>
    cases spine with
    | raw term => exact .cuts (.single ⟨source, target, written, geometry, sourceDecls, targetDecls⟩) term
    | cuts prior term => exact .cuts (.append prior target targetDecls geometry) term

def read :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
    {mode : Judgement} → {goal : Goal c mode} → (written : Written scope decls goal) → Option (WrittenCutSpine written)
  | _, _, _, _, mode, goal, .raw term =>
    match mode, goal, term with
    | .synth, .synth, term => some (.raw term)
    | .check, .check _, _ | .russell _, .russell _, _ => none
  | _, _, _, _, _, _, .original _ => none
  | _, _, _, _, _, _, @Written.cut _ ctx _ body => (read body).map (push ctx)
termination_by structural _ _ _ _ _ _ written => written

theorem read_chain {ctx : SubstitutionContext} (chain : NestedKanFull.Chain ctx)
    (term : Source .synth ctx.n ctx.source.dimensionCount) :
    read (chain.applyWritten (.raw term : Written ctx.source ctx.sourceDecls .synth)) = some (.cuts chain term) := by
  induction chain with
  | single ctx =>
    cases ctx
    rfl
  | @append priorCtx prior new k target targetDecls written geometry ih =>
    let outer := priorCtx.next target targetDecls geometry
    have readCut := congrArg (Option.map (push outer)) (ih term)
    exact readCut

end WrittenCutSpine

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified
