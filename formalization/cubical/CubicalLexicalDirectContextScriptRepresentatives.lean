import CubicalLexicalDirectPrincipalScriptRepresentatives

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

private theorem sameClass {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : scriptClass first = scriptClass next :=
  Quotient.sound (s := scriptSetoid scope decls) same

private theorem fromClass {first next : CutSource scope decls}
    (same : scriptClass first = scriptClass next) : ScriptEquivalent first next :=
  Quotient.exact (s := scriptSetoid scope decls) same

private inductive Unary (scope : Telescope context count) where
  | ascribeBuilt (type : Expr .formation count scope.dimensionCount)
  | ascribeBuiltCode (code : Expr .code count scope.dimensionCount)
  | first | second
  | pathApply (position : Dimension scope.dimensionCount)
  | unglue

private def Unary.plug (tag : Unary scope) (term : CutSource scope decls) : CutSource scope decls :=
  match tag with
  | .ascribeBuilt type => .ascribeBuilt type term
  | .ascribeBuiltCode code => .ascribeBuiltCode code term
  | .first => .first term
  | .second => .second term
  | .pathApply position => .pathApply term position
  | .unglue => .unglue term

private theorem Unary.equivalent (tag : Unary scope) {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : ScriptEquivalent (tag.plug first) (tag.plug next) := by
  cases tag
  · exact .ascribeBuilt _ same
  · exact .ascribeBuiltCode _ same
  · exact .first same
  · exact .second same
  · exact .pathApply _ same
  · exact .unglue same

private theorem Unary.step (tag : Unary scope) {rule : RootRelation} {first next : CutSource scope decls}
    (move : ContextStep rule first next) : ContextStep rule (tag.plug first) (tag.plug next) := by
  cases tag
  · exact .ascribeBuilt _ move
  · exact .ascribeBuiltCode _ move
  · exact .first move
  · exact .second move
  · exact .pathApply _ move
  · exact .unglue move

/-- A single shell of source syntax. Data indexing the operand
scopes are literal, and operands themselves are in script classes.
At cuts this records both declarations and the interpreted map. -/
private inductive Shell (scope : Telescope context count) (decls : VariableDeclarations scope) where
  | leaf
  | unary (tag : Unary scope) (child : ScriptClass scope decls)
  | cut {old : Presheaf.{0}} {n : Nat} (source : Telescope old n) (sourceDecls : VariableDeclarations source)
      (map : Map context old) (body : ScriptClass source sourceDecls)
  | lambda {domain : Small context} (head : Derivation context domain)
      (body : ScriptClass (.term scope domain) (decls.termExtension head))
  | apply (fn arg : ScriptClass scope decls)
  | pair {domain : Small context} {family : Small domain.family.total}
      (head : Derivation context domain) (tail : Derivation _ family)
      (lhs rhs : ScriptClass scope decls)
  | pathAbstract (body : ScriptClass scope.dimension decls.dimensionExtension)
  | pathAt (family : Expr .formation count (scope.dimensionCount + 1))
      (lower upper : ScriptClass scope decls) (body : ScriptClass scope.dimension decls.dimensionExtension)
  | glue (formed : DependentGlue.Formation context) (base : ScriptClass scope decls)
      (part : ScriptClass (.face scope formed.input.face) (decls.faceExtension formed.input.face))
  | compose {arity : Nat} (family : Expr .formation count (scope.dimensionCount + 1))
      (cap : ScriptClass scope decls) (guards : Fin arity → WrittenFace scope)
      (walls : (i : Fin arity) → ScriptClass (.dimension (.face scope (guards i).interpret.face))
        (decls.faceExtension (guards i).interpret.face).dimensionExtension)

private def shell (term : CutSource scope decls) : Shell scope decls :=
  match term with
  | .ascribeBuilt type body => .unary (.ascribeBuilt type) (scriptClass body)
  | .ascribeBuiltCode code body => .unary (.ascribeBuiltCode code) (scriptClass body)
  | .first body => .unary .first (scriptClass body)
  | .second body => .unary .second (scriptClass body)
  | .pathApply body position => .unary (.pathApply position) (scriptClass body)
  | .unglue body => .unary .unglue (scriptClass body)
  | .cut ctx body => .cut ctx.source ctx.sourceDecls ctx.geometry.map (scriptClass body)
  | .lambda head body => .lambda head (scriptClass body)
  | .apply fn arg => .apply (scriptClass fn) (scriptClass arg)
  | .pair head tail lhs rhs => .pair head tail (scriptClass lhs) (scriptClass rhs)
  | .pathAbstract body => .pathAbstract (scriptClass body)
  | .pathAt family lower upper body => .pathAt family (scriptClass lower) (scriptClass upper) (scriptClass body)
  | .glue formed base part => .glue formed (scriptClass base) (scriptClass part)
  | .compose family cap guards walls => .compose family (scriptClass cap) guards (fun i => scriptClass (walls i))
  | _ => .leaf

private theorem ScriptEquivalent.shell_eq {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : shell first = shell next := by
  induction same with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | ascribeBuilt _ child _ | ascribeBuiltCode _ child _ | first child _ | second child _
  | pathApply _ child _ | unglue child _ | lambda _ child _ | pathAbstract child _ =>
    simp only [shell, sameClass child]
  | cut _ _ _ maps child _ => simp only [shell, recodeCut, maps, sameClass child]
  | apply fn arg _ _ | pair _ _ fn arg _ _ | glue _ fn arg _ _ =>
    simp only [shell, sameClass fn, sameClass arg]
  | pathAt _ lower upper body _ _ _ => simp only [shell, sameClass lower, sameClass upper, sameClass body]
  | compose _ _ cap walls _ _ =>
    have table := funext (fun i => sameClass (walls i))
    simp only [shell, sameClass cap, table]

private theorem Unary.shell_plug (tag : Unary scope) (term : CutSource scope decls) :
    shell (tag.plug term) = .unary tag (scriptClass term) := by
  cases tag <;> rfl

private theorem ScriptEquivalent.unaryShape (tag : Unary scope) {first next : CutSource scope decls}
    (same : ScriptEquivalent (tag.plug first) next) :
    ∃ child, next = tag.plug child ∧ ScriptEquivalent first child := by
  have differs := same.shell_eq
  rw [tag.shell_plug] at differs
  cases next <;> simp only [shell] at differs
  all_goals
    first
    | obtain ⟨rfl, agrees⟩ := Shell.unary.inj differs
      exact ⟨_, rfl, fromClass agrees⟩
    | cases differs

theorem ScriptEquivalent.ascriptionShape {first next : CutSource scope decls}
    {type : Expr .formation count scope.dimensionCount}
    (same : ScriptEquivalent (.ascribeBuilt type first) next) :
    ∃ child, next = .ascribeBuilt type child ∧ ScriptEquivalent first child :=
  same.unaryShape (.ascribeBuilt type)

theorem ScriptEquivalent.codeAscriptionShape {first next : CutSource scope decls}
    {code : Expr .code count scope.dimensionCount}
    (same : ScriptEquivalent (.ascribeBuiltCode code first) next) :
    ∃ child, next = .ascribeBuiltCode code child ∧ ScriptEquivalent first child :=
  same.unaryShape (.ascribeBuiltCode code)

theorem ScriptEquivalent.cutShape (ctx : SubstitutionContext)
    {body : CutSource ctx.source ctx.sourceDecls} {recoded : CutSource ctx.target ctx.targetDecls}
    (same : ScriptEquivalent (.cut ctx body) recoded) :
    ∃ (written : LexicalSubstitution ctx.n ctx.source.dimensionCount ctx.m ctx.target.dimensionCount)
      (geometry : Geometry ctx.source ctx.target written) (next : CutSource ctx.source ctx.sourceDecls),
      recoded = .cut (recodeCut ctx written geometry) next ∧ ctx.geometry.map = geometry.map ∧ ScriptEquivalent body next := by
  cases ctx with
  | mk source target written geom sourceDecls targetDecls =>
    have differs := same.shell_eq
    cases recoded <;> simp only [shell] at differs
    case cut nextCtx next =>
      cases nextCtx with
      | mk newSource _ newWritten newGeom newDecls _ =>
        obtain ⟨rfl, rfl, sources, declarations, maps, bodies⟩ := Shell.cut.inj differs
        cases eq_of_heq sources
        cases eq_of_heq declarations
        exact ⟨newWritten, newGeom, next, rfl, eq_of_heq maps, fromClass (eq_of_heq bodies)⟩
    all_goals cases differs

private theorem ScriptEquivalent.lambdaShape {domain : Small context} (head : Derivation context domain)
    {body : CutSource (.term scope domain) (decls.termExtension head)} {recoded : CutSource scope decls}
    (same : ScriptEquivalent (.lambda head body) recoded) :
    ∃ next, recoded = .lambda head next ∧ ScriptEquivalent body next := by
  have differs := same.shell_eq
  cases recoded <;> simp only [shell] at differs
  case lambda nextHead next =>
    obtain ⟨rfl, forms, operands⟩ := Shell.lambda.inj differs
    cases eq_of_heq forms
    exact ⟨next, rfl, fromClass (eq_of_heq operands)⟩
  all_goals cases differs

private theorem ScriptEquivalent.applyShape {fn arg recoded : CutSource scope decls}
    (same : ScriptEquivalent (.apply fn arg) recoded) :
    ∃ fn' arg', recoded = .apply fn' arg' ∧ ScriptEquivalent fn fn' ∧ ScriptEquivalent arg arg' := by
  have differs := same.shell_eq
  cases recoded <;> simp only [shell] at differs
  case apply fn' arg' =>
    obtain ⟨fnEq, argEq⟩ := Shell.apply.inj differs
    exact ⟨fn', arg', rfl, fromClass fnEq, fromClass argEq⟩
  all_goals cases differs

private theorem ScriptEquivalent.pairShape {domain : Small context} {family : Small domain.family.total}
    {head : Derivation context domain} {tail : Derivation _ family}
    {lhs rhs recoded : CutSource scope decls} (same : ScriptEquivalent (.pair head tail lhs rhs) recoded) :
    ∃ lhs' rhs', recoded = .pair head tail lhs' rhs' ∧ ScriptEquivalent lhs lhs' ∧ ScriptEquivalent rhs rhs' := by
  have differs := same.shell_eq
  cases recoded <;> simp only [shell] at differs
  case pair nextHead nextTail nextLeft nextRight =>
    obtain ⟨rfl, families, heads, tails, left, right⟩ := Shell.pair.inj differs
    cases eq_of_heq families
    cases eq_of_heq heads
    cases eq_of_heq tails
    exact ⟨_, _, rfl, fromClass left, fromClass right⟩
  all_goals cases differs

private theorem ScriptEquivalent.pathAbstractShape {body : CutSource scope.dimension decls.dimensionExtension}
    {recoded : CutSource scope decls} (same : ScriptEquivalent (.pathAbstract body) recoded) :
    ∃ next, recoded = .pathAbstract next ∧ ScriptEquivalent body next := by
  have differs := same.shell_eq
  cases recoded <;> simp only [shell] at differs
  case pathAbstract next => exact ⟨next, rfl, fromClass (Shell.pathAbstract.inj differs)⟩
  all_goals cases differs

theorem ScriptEquivalent.pathAtShape {family : Expr .formation count (scope.dimensionCount + 1)}
    {lower upper recoded : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
    (same : ScriptEquivalent (.pathAt family lower upper body) recoded) :
    ∃ lower' upper' body', recoded = .pathAt family lower' upper' body' ∧
      ScriptEquivalent lower lower' ∧ ScriptEquivalent upper upper' ∧ ScriptEquivalent body body' := by
  have differs := same.shell_eq
  cases recoded <;> simp only [shell] at differs
  case pathAt nextFamily nextLower nextUpper nextBody =>
    obtain ⟨rfl, lowerEq, upperEq, bodyEq⟩ := Shell.pathAt.inj differs
    exact ⟨nextLower, nextUpper, nextBody, rfl, fromClass lowerEq, fromClass upperEq, fromClass bodyEq⟩
  all_goals cases differs

private theorem ScriptEquivalent.glueShape {formed : DependentGlue.Formation context}
    {base recoded : CutSource scope decls}
    {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
    (same : ScriptEquivalent (.glue formed base part) recoded) :
    ∃ base' part', recoded = .glue formed base' part' ∧ ScriptEquivalent base base' ∧ ScriptEquivalent part part' := by
  have differs := same.shell_eq
  cases recoded <;> simp only [shell] at differs
  case glue nextFormed nextBase nextPart =>
    obtain ⟨rfl, baseEq, partEq⟩ := Shell.glue.inj differs
    exact ⟨_, _, rfl, fromClass baseEq, fromClass (eq_of_heq partEq)⟩
  all_goals cases differs

theorem ScriptEquivalent.composeShape {arity : Nat}
    {family : Expr .formation count (scope.dimensionCount + 1)} {cap recoded : CutSource scope decls}
    {guards : Fin arity → WrittenFace scope} {walls : (i : Fin arity) → WallSource (decls := decls) guards i}
    (same : ScriptEquivalent (.compose family cap guards walls) recoded) :
    ∃ (cap' : CutSource scope decls) (walls' : (i : Fin arity) → WallSource (decls := decls) guards i),
      recoded = .compose family cap' guards walls' ∧ ScriptEquivalent cap cap' ∧
        ∀ i, ScriptEquivalent (walls i) (walls' i) := by
  have differs := same.shell_eq
  cases recoded <;> simp only [shell] at differs
  case compose nextArity nextFamily nextGuards nextCap nextWalls =>
    obtain ⟨rfl, rfl, capEq, guardEq, wallEq⟩ := Shell.compose.inj differs
    cases eq_of_heq guardEq
    exact ⟨_, _, rfl, fromClass capEq, fun i => fromClass (congrFun (eq_of_heq wallEq) i)⟩
  all_goals cases differs

/-- A root rule has exact script replay when a genuine contraction
can start at any script-equivalent source. Its target must still be
in the original target class. -/
def RootScriptReplay (rule : RootRelation) : Prop :=
  ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {source target representative : CutSource scope decls},
    rule.moves source target → ScriptEquivalent source representative →
    ∃ target', rule.moves representative target' ∧ ScriptEquivalent target target'

private theorem Unary.replay (tag : Unary scope) {rule : RootRelation} {source target : CutSource scope decls}
    (simulate : ∀ {representative}, ScriptEquivalent source representative →
      ∃ target', ContextStep rule representative target' ∧ ScriptEquivalent target target')
    {representative : CutSource scope decls} (same : ScriptEquivalent (tag.plug source) representative) :
    ∃ target', ContextStep rule representative target' ∧ ScriptEquivalent (tag.plug target) target' := by
  obtain ⟨_, rfl, child⟩ := same.unaryShape tag
  obtain ⟨target', move, agrees⟩ := simulate child
  exact ⟨tag.plug target', tag.step move, tag.equivalent agrees⟩

/-- Replay in the same compatible position of an arbitrary written
representative. For an ordered Kan table the new move changes one
row in its own face-and-interval telescope. -/
theorem ContextStep.replayScriptRepresentative {rule : RootRelation} (roots : RootScriptReplay rule)
    {source target representative : CutSource scope decls} (step : ContextStep rule source target)
    (same : ScriptEquivalent source representative) :
    ∃ target', ContextStep rule representative target' ∧ ScriptEquivalent target target' := by
  induction step with
  | root atRoot =>
    obtain ⟨target', adapted, equivalent⟩ := roots atRoot same
    exact ⟨target', .root adapted, equivalent⟩
  | ascribeBuilt type _ ih => exact Unary.replay (.ascribeBuilt type) ih same
  | ascribeBuiltCode code _ ih => exact Unary.replay (.ascribeBuiltCode code) ih same
  | cut ctx _ ih =>
    obtain ⟨written, geometry, child, rfl, maps, operands⟩ := same.cutShape ctx
    obtain ⟨target', move, equivalent⟩ := ih operands
    exact ⟨_, .cut (recodeCut ctx written geometry) move, .cut ctx written geometry maps equivalent⟩
  | lambda head _ ih =>
    obtain ⟨_, rfl, child⟩ := same.lambdaShape head
    obtain ⟨_, move, equivalent⟩ := ih child
    exact ⟨_, .lambda head move, .lambda head equivalent⟩
  | applyFn _ _ ih =>
    obtain ⟨_, newArg, rfl, fn, arg⟩ := same.applyShape
    obtain ⟨_, move, equivalent⟩ := ih fn
    exact ⟨_, .applyFn newArg move, .apply equivalent arg⟩
  | applyArg _ _ ih =>
    obtain ⟨newFn, _, rfl, fn, arg⟩ := same.applyShape
    obtain ⟨_, move, equivalent⟩ := ih arg
    exact ⟨_, .applyArg newFn move, .apply fn equivalent⟩
  | pairLeft head tail _ _ ih =>
    obtain ⟨_, newRight, rfl, left, right⟩ := same.pairShape
    obtain ⟨_, move, equivalent⟩ := ih left
    exact ⟨_, .pairLeft head tail newRight move, .pair head tail equivalent right⟩
  | pairRight head tail _ _ ih =>
    obtain ⟨newLeft, _, rfl, left, right⟩ := same.pairShape
    obtain ⟨_, move, equivalent⟩ := ih right
    exact ⟨_, .pairRight head tail newLeft move, .pair head tail left equivalent⟩
  | first _ ih => exact Unary.replay .first ih same
  | second _ ih => exact Unary.replay .second ih same
  | pathAbstract _ ih =>
    obtain ⟨_, rfl, body⟩ := same.pathAbstractShape
    obtain ⟨_, move, equivalent⟩ := ih body
    exact ⟨_, .pathAbstract move, .pathAbstract equivalent⟩
  | pathLower family _ _ _ ih =>
    obtain ⟨_, upper, body, rfl, lowEq, highEq, bodyEq⟩ := same.pathAtShape
    obtain ⟨_, move, equivalent⟩ := ih lowEq
    exact ⟨_, .pathLower family upper body move, .pathAt family equivalent highEq bodyEq⟩
  | pathUpper family _ _ _ ih =>
    obtain ⟨lower, _, body, rfl, lowEq, highEq, bodyEq⟩ := same.pathAtShape
    obtain ⟨_, move, equivalent⟩ := ih highEq
    exact ⟨_, .pathUpper family lower body move, .pathAt family lowEq equivalent bodyEq⟩
  | pathBody family _ _ _ ih =>
    obtain ⟨lower, upper, _, rfl, lowEq, highEq, bodyEq⟩ := same.pathAtShape
    obtain ⟨_, move, equivalent⟩ := ih bodyEq
    exact ⟨_, .pathBody family lower upper move, .pathAt family lowEq highEq equivalent⟩
  | pathApply position _ ih => exact Unary.replay (.pathApply position) ih same
  | glueBase formed _ _ ih =>
    obtain ⟨_, part, rfl, baseEq, partEq⟩ := same.glueShape
    obtain ⟨_, move, equivalent⟩ := ih baseEq
    exact ⟨_, .glueBase formed part move, .glue formed equivalent partEq⟩
  | gluePart formed _ _ ih =>
    obtain ⟨base, _, rfl, baseEq, partEq⟩ := same.glueShape
    obtain ⟨_, move, equivalent⟩ := ih partEq
    exact ⟨_, .gluePart formed base move, .glue formed baseEq equivalent⟩
  | unglue _ ih => exact Unary.replay .unglue ih same
  | composeCap family guards _ _ ih =>
    obtain ⟨_, walls, rfl, capEq, wallEq⟩ := same.composeShape
    obtain ⟨_, move, equivalent⟩ := ih capEq
    exact ⟨_, .composeCap family guards walls move, .compose family guards equivalent wallEq⟩
  | composeWall family _ guards index _ untouched ih =>
    obtain ⟨cap, walls, rfl, capEq, wallEq⟩ := same.composeShape
    obtain ⟨chosen, move, equivalent⟩ := ih (wallEq index)
    refine ⟨_, ContextStep.composeAtWall family cap guards walls index move, .compose family guards capEq ?_⟩
    intro row
    by_cases picked : row = index
    · subst row
      simpa only [replaceWall, dite_true] using equivalent
    · rw [← untouched row picked]
      simpa only [replaceWall, dite_eq_right picked] using wallEq row

/-- Principal replay needs no extra witness for the surrounding
cuts or faces beyond the given script equivalence itself. -/
theorem PrincipalStep.replayRepresentative {source target representative : CutSource scope decls}
    (step : PrincipalStep host source target) (same : ScriptEquivalent source representative) :
    ∃ target', PrincipalStep host representative target' ∧ ScriptEquivalent target target' :=
  step.replayScriptRepresentative (fun move => PrincipalRoot.replayRepresentative move) same

/-- Replay a finite principal computation on a specified source
representative, retaining the exact target script class. -/
theorem PrincipalSteps.replayRepresentative {source target representative : CutSource scope decls}
    (steps : PrincipalSteps host source target) (same : ScriptEquivalent source representative) :
    ∃ target', PrincipalSteps host representative target' ∧ ScriptEquivalent target target' := by
  induction steps generalizing representative with
  | refl => exact ⟨_, .refl _, same⟩
  | more step _ ih =>
    obtain ⟨middle, checked, middleEq⟩ := PrincipalStep.replayRepresentative step same
    obtain ⟨target', rest, equivalent⟩ := ih middleEq
    exact ⟨target', .more checked rest, equivalent⟩

private theorem ScriptClassStep.representatives {source target : ScriptClass scope decls}
    (step : ScriptClassStep host source target) :
    ∃ first next, PrincipalStep host first next ∧ scriptClass first = source ∧ scriptClass next = target := by
  cases step with
  | represented move => exact ⟨_, _, move, rfl, rfl⟩

/-- Reflect a quotient step at any chosen representative. In
particular, membership in the step relation can never depend on
having guessed a representative without its own principal move. -/
theorem scriptClassStep_iff_representative (host : Host) (source : CutSource scope decls) (target : ScriptClass scope decls) :
    ScriptClassStep host (scriptClass source) target ↔
      ∃ found, PrincipalStep host source found ∧ scriptClass found = target := by
  constructor
  · intro step
    obtain ⟨first, next, checked, sourceEq, targetEq⟩ := step.representatives
    obtain ⟨found, replay, scripts⟩ := checked.replayRepresentative (fromClass sourceEq)
    exact ⟨found, replay, (sameClass scripts).symm.trans targetEq⟩
  · rintro ⟨found, checked, rfl⟩
    exact .represented checked

/-- The same exact reflection holds for finite directed sequences. -/
theorem scriptClassSteps_iff_representative (host : Host) (source : CutSource scope decls) (target : ScriptClass scope decls) :
    ScriptClassSteps host (scriptClass source) target ↔
      ∃ found, PrincipalSteps host source found ∧ scriptClass found = target := by
  constructor
  · intro steps
    have reflected {left right : ScriptClass scope decls} (path : ScriptClassSteps host left right) :
        ∀ {first : CutSource scope decls}, scriptClass first = left →
          ∃ found, PrincipalSteps host first found ∧ scriptClass found = right := by
      induction path with
      | refl => intro first same; exact ⟨first, .refl _, same⟩
      | more edge _ ih =>
        intro first same
        obtain ⟨middle, firstStep, middleClass⟩ :=
          (scriptClassStep_iff_representative host first _).mp (same.symm ▸ edge)
        obtain ⟨found, after, targetClass⟩ := ih middleClass
        exact ⟨found, .more firstStep after, targetClass⟩
    exact reflected steps rfl
  · rintro ⟨found, steps, rfl⟩
    exact steps.lift scriptClass (fun move => .single (.represented move))

/-- A concrete whole-wall step reflects at the same index in the
representative's own ordered table. The resulting syntax uses its
original cap and all of its other rows literally. -/
theorem ContextStep.replayAtWallFromRepresentative {rule : RootRelation} (roots : RootScriptReplay rule)
    {arity : Nat} {family : Expr .formation count (scope.dimensionCount + 1)}
    {cap representative : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
    {walls : (i : Fin arity) → WallSource (decls := decls) guards i}
    (index : Fin arity) {after : WallSource (decls := decls) guards index}
    (step : ContextStep rule (walls index) after)
    (scripts : ScriptEquivalent (.compose family cap guards walls) representative) :
    ∃ (newCap : CutSource scope decls) (newWalls : (i : Fin arity) → WallSource (decls := decls) guards i)
      (newAfter : WallSource (decls := decls) guards index),
      representative = .compose family newCap guards newWalls ∧
      ContextStep rule (newWalls index) newAfter ∧
      ContextStep rule representative (.compose family newCap guards (replaceWall guards newWalls index newAfter)) ∧
      ScriptEquivalent (.compose family cap guards (replaceWall guards walls index after))
        (.compose family newCap guards (replaceWall guards newWalls index newAfter)) := by
  obtain ⟨newCap, newWalls, rfl, capEq, wallEq⟩ := scripts.composeShape
  obtain ⟨newAfter, actual, chosenEq⟩ := step.replayScriptRepresentative roots (wallEq index)
  refine ⟨newCap, newWalls, newAfter, rfl, actual, .composeAtWall family newCap guards newWalls index actual,
    .compose family guards capEq ?_⟩
  intro row
  by_cases picked : row = index
  · subst row
    simpa only [replaceWall, dite_true] using chosenEq
  · simpa only [replaceWall, dite_eq_right picked] using wallEq row

/-- Exact compiler acceptance at the original source transfers to
the replayed source. The new target is also rechecked and has that
same full inferred reading. -/
theorem PrincipalStep.replayRepresentative_checked {source target representative : CutSource scope decls}
    (step : PrincipalStep host source target) (scripts : ScriptEquivalent source representative)
    {reading : SurfaceReading scope} (checked : Derives host source reading) :
    ∃ target' nextRead, PrincipalStep host representative target' ∧ ScriptEquivalent target target' ∧
      Derives host representative reading ∧ Derives host target' nextRead ∧ reading.inferredMember = nextRead.inferredMember := by
  obtain ⟨target', actual, targets⟩ := step.replayRepresentative scripts
  have sourceCheck := scripts.recheck checked
  obtain ⟨nextRead, targetCheck, memberEq⟩ := (actual.toEquality (principalRules_sound host)).transport sourceCheck
  exact ⟨target', nextRead, actual, targets, sourceCheck, targetCheck, memberEq⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
