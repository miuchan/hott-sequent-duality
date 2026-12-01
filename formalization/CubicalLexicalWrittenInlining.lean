import CubicalLexicalWrittenCuts
import CubicalLexicalDirectSourceCutObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.WrittenCut

open BoundSides (CubeSub Dimension)
open CutSource

def CutFree : WrittenCut n d → Prop
  | .name _ | .variable _ | .ascribeLexical _ _ => True
  | .ascribe _ body | .ascribeCode _ body | .lambda _ body
  | .first body | .second body | .pathAbstract body | .pathApply body _
  | .unglue body => CutFree body
  | .apply left right | .pair _ _ left right | .glue _ _ _ _ _ left right =>
    CutFree left ∧ CutFree right
  | .pathAt _ low high line => CutFree low ∧ CutFree high ∧ CutFree line
  | .compose _ cap _ walls => CutFree cap ∧ ∀ i, CutFree (walls i)
  | .termCut _ _ _ | .dimensionCut _ _ => False

private theorem lowerAt_cutFree (host : Host) : ∀ {n d : Nat} (source : WrittenCut n d)
    {context : Presheaf.{0}} (scope : Telescope context n) (decls : VariableDeclarations scope)
    (dimensions : d = scope.dimensionCount) (_free : source.CutFree) {target : CutSource scope decls},
    lowerAt host source scope decls dimensions = some target → target.SourceCutFree
  | _, _, .name _, _, _, _, _, _, _, lowered
  | _, _, .variable _, _, _, _, _, _, _, lowered
  | _, _, .ascribeLexical _ _, _, _, _, _, _, _, lowered => by
    cases Option.some.inj lowered
    exact True.intro
  | _, _, .termCut _ _ _, _, _, _, _, impossible, _, _
  | _, _, .dimensionCut _ _, _, _, _, _, impossible, _, _ => False.elim impossible
  | _, _, .ascribe _ body, _, _, _, _, free, _, lowered
  | _, _, .ascribeCode _ body, _, _, _, _, free, _, lowered
  | _, _, .first body, _, _, _, _, free, _, lowered
  | _, _, .second body, _, _, _, _, free, _, lowered
  | _, _, .pathAbstract body, _, _, _, _, free, _, lowered
  | _, _, .pathApply body _, _, _, _, _, free, _, lowered
  | _, _, .unglue body, _, _, _, _, free, _, lowered => by
    simp only [lowerAt, Option.map_eq_some_iff] at lowered
    obtain ⟨child, compiled, rfl⟩ := lowered
    simp only [SourceCutFree]
    exact lowerAt_cutFree host body _ _ _ free compiled
  | _, _, .lambda _ body, _, _, _, _, free, _, lowered => by
    simp only [lowerAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at lowered
    obtain ⟨_, _, child, compiled, selected⟩ := lowered
    cases Option.some.inj selected
    exact lowerAt_cutFree host body _ _ _ free compiled
  | _, _, .apply lhs rhs, _, _, _, _, free, _, lowered => by
    simp only [lowerAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at lowered
    obtain ⟨left, leftAt, right, rightAt, selected⟩ := lowered
    cases Option.some.inj selected
    exact ⟨lowerAt_cutFree host lhs _ _ _ free.1 leftAt, lowerAt_cutFree host rhs _ _ _ free.2 rightAt⟩
  | _, _, .pair _ _ lhs rhs, _, _, _, _, free, _, lowered => by
    simp only [lowerAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at lowered
    obtain ⟨_, _, _, _, left, leftAt, right, rightAt, selected⟩ := lowered
    cases Option.some.inj selected
    exact ⟨lowerAt_cutFree host lhs _ _ _ free.1 leftAt, lowerAt_cutFree host rhs _ _ _ free.2 rightAt⟩
  | _, _, .pathAt _ lo hi body, _, _, _, _, free, _, lowered => by
    simp only [lowerAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at lowered
    obtain ⟨left, leftAt, right, rightAt, line, lineAt, selected⟩ := lowered
    cases Option.some.inj selected
    exact ⟨lowerAt_cutFree host lo _ _ _ free.1 leftAt, lowerAt_cutFree host hi _ _ _ free.2.1 rightAt,
      lowerAt_cutFree host body _ _ _ free.2.2 lineAt⟩
  | _, _, .glue _ _ _ _ _ base part, _, _, _, _, free, _, lowered => by
    simp only [lowerAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at lowered
    obtain ⟨_, _, _, _, whole, wholeAt, piece, pieceAt, selected⟩ := lowered
    cases Option.some.inj selected
    exact ⟨lowerAt_cutFree host base _ _ _ free.1 wholeAt, lowerAt_cutFree host part _ _ _ free.2 pieceAt⟩
  | _, _, .compose _ cap _ walls, _, _, _, _, free, _, lowered => by
    simp only [lowerAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at lowered
    obtain ⟨base, baseAt, table, tableAt, selected⟩ := lowered
    cases Option.some.inj selected
    exact ⟨lowerAt_cutFree host cap _ _ _ free.1 baseAt,
      fun i => lowerAt_cutFree host (walls i) _ _ _ (free.2 i) (allTable_get tableAt i)⟩

theorem lower_cutFree {host : Host} {context : Presheaf.{0}} {scope : Telescope context n}
    {decls : VariableDeclarations scope} {source : WrittenCut n scope.dimensionCount}
    {target : CutSource scope decls} (free : source.CutFree)
    (lowered : lower host scope decls source = some target) : target.SourceCutFree :=
  lowerAt_cutFree host source scope decls rfl free lowered

private inductive Replacement (n d : Nat) where
  | variable (index : Fin n)
  | argument (type : Expr .formation n d) (term : LexicalTerm n d)

private def Replacement.lexical : Replacement n d → LexicalTerm n d
  | .variable index => .variable index
  | .argument _ term => term

private def Replacement.write (value : Replacement n d) : { output : WrittenCut n d // output.CutFree } :=
  match value with
  | .variable index => ⟨.variable index, True.intro⟩
  | .argument type term => ⟨.ascribeLexical type term, True.intro⟩

private def Replacement.rename (change : LexicalRenaming n d m e) (value : Replacement n d) : Replacement m e :=
  match value with
  | .variable index => .variable (change.variables index)
  | .argument type term => .argument (type.subst (.ofRenaming change)) (term.rename change)

private structure Environment (n d m e : Nat) where
  binding : Fin n → Replacement m e
  dimensions : CubeSub d e

private def Environment.identity : Environment n d n d :=
  ⟨Replacement.variable, CubeSub.identity⟩

private def Environment.lexical (environment : Environment n d m e) : LexicalSubstitution n d m e :=
  ⟨fun i => (environment.binding i).lexical, environment.dimensions⟩

private def Environment.termBinder (environment : Environment n d m e) : Environment (n + 1) d (m + 1) e :=
  ⟨Fin.cases (.variable 0) (fun i => (environment.binding i).rename LexicalSubstitution.termWeakening),
    environment.dimensions⟩

private def Environment.dimensionBinder (environment : Environment n d m e) : Environment n (d + 1) m (e + 1) :=
  ⟨fun i => (environment.binding i).rename LexicalSubstitution.dimensionWeakening, environment.dimensions.lift⟩

private def Environment.bindTerm (environment : Environment n d m e)
    (type : Expr .formation n d) (argument : LexicalTerm n d) : Environment (n + 1) d m e :=
  ⟨Fin.cases (.argument (type.subst environment.lexical) (argument.subst environment.lexical))
    environment.binding, environment.dimensions⟩

private def Environment.bindDimension (environment : Environment n d m e)
    (coordinate : Dimension d) : Environment n (d + 1) m e :=
  ⟨environment.binding, Fin.cases (coordinate.subst environment.dimensions) environment.dimensions⟩

/-- Consume both kinds of elementary cut in one traversal of the
original written tree. The lexical environment serves annotations and
the scoped replacements retain the type of an inlined argument. -/
private def inlineAt : {n d m e : Nat} → WrittenCut n d → Environment n d m e →
    {output : WrittenCut m e // output.CutFree}
  | _, _, _, _, .name label, _ => ⟨.name label, True.intro⟩
  | _, _, _, _, .variable index, environment => (environment.binding index).write
  | _, _, _, _, .ascribe type body, environment =>
    let core := inlineAt body environment
    ⟨.ascribe (type.subst environment.lexical) core.val, core.property⟩
  | _, _, _, _, .ascribeCode code body, environment =>
    let core := inlineAt body environment
    ⟨.ascribeCode (code.subst environment.lexical) core.val, core.property⟩
  | _, _, _, _, .ascribeLexical type term, environment =>
    ⟨.ascribeLexical (type.subst environment.lexical) (term.subst environment.lexical), True.intro⟩
  | _, _, _, _, .lambda domain body, environment =>
    let core := inlineAt body environment.termBinder
    ⟨.lambda (domain.subst environment.lexical) core.val, core.property⟩
  | _, _, _, _, .apply function argument, environment =>
    let head := inlineAt function environment
    let operand := inlineAt argument environment
    ⟨.apply head.val operand.val, head.property, operand.property⟩
  | _, _, _, _, .pair domain codomain left right, environment =>
    let first := inlineAt left environment
    let second := inlineAt right environment
    ⟨.pair (domain.subst environment.lexical) (codomain.subst environment.termBinder.lexical)
      first.val second.val, first.property, second.property⟩
  | _, _, _, _, .first body, environment =>
    let core := inlineAt body environment
    ⟨.first core.val, core.property⟩
  | _, _, _, _, .second body, environment =>
    let core := inlineAt body environment
    ⟨.second core.val, core.property⟩
  | _, _, _, _, .pathAbstract body, environment =>
    let core := inlineAt body environment.dimensionBinder
    ⟨.pathAbstract core.val, core.property⟩
  | _, _, _, _, .pathAt family low high body, environment =>
    let lower := inlineAt low environment
    let upper := inlineAt high environment
    let line := inlineAt body environment.dimensionBinder
    ⟨.pathAt (family.subst environment.dimensionBinder.lexical) lower.val upper.val line.val,
      lower.property, upper.property, line.property⟩
  | _, _, _, _, .pathApply term coordinate, environment =>
    let core := inlineAt term environment
    ⟨.pathApply core.val (coordinate.subst environment.dimensions), core.property⟩
  | _, _, _, _, .glue guard baseType partType forward extension base part, environment =>
    let whole := inlineAt base environment
    let piece := inlineAt part environment
    ⟨.glue (guard.subst environment.dimensions) (baseType.subst environment.lexical)
      (partType.subst environment.lexical) (forward.subst environment.lexical) extension whole.val piece.val,
      whole.property, piece.property⟩
  | _, _, _, _, .unglue body, environment =>
    let core := inlineAt body environment
    ⟨.unglue core.val, core.property⟩
  | _, _, _, _, .compose family cap guards walls, environment =>
    let base := inlineAt cap environment
    let sides := fun i => inlineAt (walls i) environment.dimensionBinder
    ⟨.compose (family.subst environment.dimensionBinder.lexical) base.val
      (fun i => (guards i).subst environment.dimensions) (fun i => (sides i).val),
      base.property, fun i => (sides i).property⟩
  | _, _, _, _, .termCut domain argument body, environment =>
    inlineAt body (environment.bindTerm domain argument)
  | _, _, _, _, .dimensionCut coordinate body, environment =>
    inlineAt body (environment.bindDimension coordinate)

def inlineCuts (source : WrittenCut n d) : { output : WrittenCut n d // output.CutFree } :=
  inlineAt source Environment.identity

private theorem Environment.identity_lexical :
    (Environment.identity : Environment n d n d).lexical = LexicalSubstitution.identity := rfl

private theorem Environment.identity_dimensions :
    (Environment.identity : Environment n d n d).dimensions = CubeSub.identity := rfl

private theorem Environment.identity_termBinder :
    (Environment.identity : Environment n d n d).termBinder = Environment.identity := by
  have bindings : ∀ index : Fin (n + 1),
      (Fin.cases (.variable 0) (fun i : Fin n => .variable i.succ) index : Replacement (n + 1) d) =
        .variable index := fun i => Fin.cases rfl (fun _ => rfl) i
  exact congrArg (fun values => Environment.mk values (CubeSub.identity : CubeSub d d)) (funext bindings)

private theorem Environment.identity_dimensionBinder :
    (Environment.identity : Environment n d n d).dimensionBinder = Environment.identity :=
  congrArg (Environment.mk (Replacement.variable (n := n) (d := d + 1)))
    (cube_lift_identity d)

theorem inlineCuts_fixes_cutFree (source : WrittenCut n d) (free : source.CutFree) :
    (inlineCuts source).val = source := by
  induction source <;> simp only [inlineCuts] at *
  case name => rfl
  case «variable» => rfl
  case ascribe type body smaller =>
    simp only [inlineAt, Environment.identity_lexical, Expr.subst_identity, smaller free]
  case ascribeCode code body smaller =>
    simp only [inlineAt, Environment.identity_lexical, Expr.subst_identity, smaller free]
  case ascribeLexical type term =>
    simp only [inlineAt, Environment.identity_lexical, Expr.subst_identity, LexicalTerm.subst_identity]
  case lambda type body smaller =>
    simp only [inlineAt, Environment.identity_termBinder, Environment.identity_lexical,
      Expr.subst_identity, smaller free]
  case apply left right leftSmaller rightSmaller =>
    simp only [inlineAt, leftSmaller free.1, rightSmaller free.2]
  case pair head tail left right leftSmaller rightSmaller =>
    simp only [inlineAt, Environment.identity_termBinder, Environment.identity_lexical,
      Expr.subst_identity, leftSmaller free.1, rightSmaller free.2]
  case first body smaller => exact congrArg WrittenCut.first (smaller free)
  case second body smaller => exact congrArg WrittenCut.second (smaller free)
  case pathAbstract body smaller =>
    simp only [inlineAt, Environment.identity_dimensionBinder, smaller free]
  case pathAt family low high line lowSmaller highSmaller lineSmaller =>
    simp only [inlineAt, Environment.identity_dimensionBinder, Environment.identity_lexical,
      Expr.subst_identity, lowSmaller free.1, highSmaller free.2.1, lineSmaller free.2.2]
  case pathApply body position smaller =>
    simp only [inlineAt, smaller free, Environment.identity_dimensions, Dimension.subst_identity]
  case glue guard low high forward tag base part baseSmaller partSmaller =>
    simp only [inlineAt, Environment.identity_lexical, Expr.subst_identity, LexicalTerm.subst_identity,
      Environment.identity_dimensions, Dimension.subst_identity, baseSmaller free.1, partSmaller free.2]
  case unglue body smaller => exact congrArg WrittenCut.unglue (smaller free)
  case compose family cap guards walls capSmaller wallSmaller =>
    have wallRead : (fun i => (inlineAt (walls i) Environment.identity).val) = walls :=
      funext fun i => wallSmaller i (free.2 i)
    simp only [inlineAt, Environment.identity_dimensionBinder, Environment.identity_lexical,
      Expr.subst_identity, capSmaller free.1, wallRead]
    exact congrArg (fun table => WrittenCut.compose family cap table walls)
      (funext fun i => Dimension.subst_identity (guards i))
  case termCut => exact False.elim free
  case dimensionCut => exact False.elim free

theorem inlineCuts_idempotent (source : WrittenCut n d) :
    inlineCuts (inlineCuts source).val = inlineCuts source :=
  Subtype.ext (inlineCuts_fixes_cutFree _ (inlineCuts source).property)

variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}
variable {host : Host} {type : Expr .formation n scope.dimensionCount}

/-- Recheck both written terms at the chosen formation. Return the
cut-free spelling only when the actual typed comparison verifies it. -/
def inlineChecked (host : Host) (scope : Telescope context n) (decls : VariableDeclarations scope)
    (type : Expr .formation n scope.dimensionCount) (source : WrittenCut n scope.dimensionCount)
    (generators : FiniteGenerators context)
    (tests : (expected : Lexical.TypeReading context) → Forms host scope decls type expected →
      GeneratorFibreTests generators expected.expected.type) :
    Option { output : WrittenCut n scope.dimensionCount // output.CutFree } :=
  let proposed := inlineCuts source
  match compareWritten host scope decls type source proposed.val generators tests with
  | some true => some proposed
  | _ => none

theorem inlineChecked_exact (source : WrittenCut n scope.dimensionCount)
    (generators : FiniteGenerators context)
    (tests : (expected : Lexical.TypeReading context) → Forms host scope decls type expected →
      GeneratorFibreTests generators expected.expected.type) :
    inlineChecked host scope decls type source generators tests = some (inlineCuts source) ↔
      ∃ first next, lower host scope decls source = some first ∧
        lower host scope decls (inlineCuts source).val = some next ∧
        (∃ reading, Derives host (.ascribeBuilt type first) reading) ∧
        (∃ reading, Derives host (.ascribeBuilt type next) reading) ∧
        ContextualEquality host (.ascribeBuilt type first) (.ascribeBuilt type next) := by
  rw [← compareWritten_exact source (inlineCuts source).val generators tests]
  cases verdict : compareWritten host scope decls type source (inlineCuts source).val generators tests with
  | none => simp [inlineChecked, verdict]
  | some answer => cases answer <;> simp [inlineChecked, verdict]

theorem inlineChecked_output {source : WrittenCut n scope.dimensionCount}
    {result : { output : WrittenCut n scope.dimensionCount // output.CutFree }}
    {generators : FiniteGenerators context}
    {tests : (expected : Lexical.TypeReading context) → Forms host scope decls type expected →
      GeneratorFibreTests generators expected.expected.type}
    (success : inlineChecked host scope decls type source generators tests = some result) :
    ∃ first next, lower host scope decls source = some first ∧ lower host scope decls result.val = some next ∧
      next.SourceCutFree ∧
      (∃ reading, Derives host (.ascribeBuilt type first) reading) ∧
      (∃ reading, Derives host (.ascribeBuilt type next) reading) ∧
      ContextualEquality host (.ascribeBuilt type first) (.ascribeBuilt type next) := by
  cases verdict : compareWritten host scope decls type source (inlineCuts source).val generators tests with
  | none => simp [inlineChecked, verdict] at success
  | some answer =>
    cases answer with
    | false => simp [inlineChecked, verdict] at success
    | true =>
      have chosen : inlineCuts source = result := by simpa [inlineChecked, verdict] using success
      subst result
      obtain ⟨first, next, sourceAt, outputAt, before, after, equal⟩ :=
        (compareWritten_exact source (inlineCuts source).val generators tests).mp verdict
      exact ⟨first, next, sourceAt, outputAt, lower_cutFree (inlineCuts source).property outputAt, before, after, equal⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.WrittenCut
