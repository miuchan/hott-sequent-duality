import CubicalLexicalDirectFiniteDescent
import CubicalLexicalDirectPrincipalSelection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath)
open Lexical (SubstitutionContext)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

/-- The ordinary beta inference rule with a fixed written script.
The actual checked argument, selected conversion and geometric cut
are still parameters of the inference. -/
inductive FixedLambdaRoot (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | beta {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {head : Derivation context domain}
      {body : CutSource (.term scope domain) (decls.termExtension head)} {argument : CutSource scope decls}
      {bodyRead : SurfaceReading (.term scope domain)} {argRead : SurfaceReading scope} {used : SurfaceAt scope head}
      (bodyAt : Derives host body bodyRead) (argumentAt : Derives host argument argRead)
      (chosen : argRead.coerce host.lexical.conversions head = some used) :
      FixedLambdaRoot host (.apply (.lambda head body) argument)
        (.cut (SubstitutionContext.singleTerm decls head (.name 0) used.member) body)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

theorem FixedLambdaRoot.toPrincipal {first next : CutSource scope decls} (step : FixedLambdaRoot host first next) :
    PrincipalRoot host first next := by
  cases step with
  | beta bodyAt argAt chosen => exact .lambda bodyAt argAt chosen (.name 0)

section CheckedLambda

variable {domain : Small context} {head : Derivation context domain}
variable {body : CutSource (.term scope domain) (decls.termExtension head)} {argument : CutSource scope decls}

private theorem selectLambda_fixed
    {selected : PrincipalReduct host (.apply (.lambda head body) argument)}
    (found : selectLambdaRoot host head body argument = some selected) :
    FixedLambdaRoot host (.apply (.lambda head body) argument) selected.val := by
  unfold selectLambdaRoot at found
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨bodyRead, _, argRead, _, chosen, _, computed⟩ := found
  have result := Option.some.inj computed
  rw [← result]
  exact .beta (eliminate_reflects host _ _ bodyRead.property)
    (eliminate_reflects host _ _ argRead.property) chosen.property

theorem selectLambda_exact {bodyRead : SurfaceReading (.term scope domain)}
    {argRead : SurfaceReading scope} {used : SurfaceAt scope head}
    (bodyAt : Derives host body bodyRead) (argumentAt : Derives host argument argRead)
    (chosen : argRead.coerce host.lexical.conversions head = some used) :
    selectLambdaRoot host head body argument =
      some ⟨.cut (SubstitutionContext.singleTerm decls head (.name 0) used.member) body,
        .lambda bodyAt argumentAt chosen (.name 0)⟩ := by
  unfold selectLambdaRoot
  rw [Option.attach_eq_some _ ⟨bodyRead, bodyAt.accepts⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨argRead, argumentAt.accepts⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨used, chosen⟩]
  rfl

/-- Selection returns exactly the script class of any established
ordinary beta reduct, even when its literal script differs. -/
theorem selectLambda_class_iff (target : ScriptClass scope decls) :
    (selectLambdaRoot host head body argument).map (fun found => scriptClass found.val) = some target ↔
      ∃ written, PrincipalRoot host (.apply (.lambda head body) argument) written ∧ scriptClass written = target := by
  constructor
  · intro selected
    obtain ⟨found, _, rfl⟩ := Option.map_eq_some_iff.mp selected
    exact ⟨found.val, found.property, rfl⟩
  · rintro ⟨written, move, classEq⟩
    cases move with
    | lambda bodyAt argumentAt chosen script =>
      rw [selectLambda_exact bodyAt argumentAt chosen, Option.map_some,
        PrincipalRoot.lambda_classes_eq (.lambda bodyAt argumentAt chosen (.name 0))
          (.lambda bodyAt argumentAt chosen script), classEq]

end CheckedLambda

def fixedLambdaRules (host : Host) : RootRelation := ⟨FixedLambdaRoot host⟩

def selectFixedLambda (host : Host) (term : CutSource scope decls) :
    Option {next : CutSource scope decls // FixedLambdaRoot host term next} :=
  match term with
  | .apply (.lambda head body) argument =>
    (selectLambdaRoot host head body argument).attach.map fun result =>
      ⟨result.val.val, selectLambda_fixed result.property⟩
  | _ => none

def finiteLambdaEnumerator (host : Host) : FiniteRootEnumerator (fixedLambdaRules host) where
  roots term := (selectFixedLambda host term).toList
  complete := by
    intro _ _ _ declarations _ _ move
    cases (show FixedLambdaRoot host _ _ from move) with
    | @beta _ head body argument _ _ used bodyAt argAt chosen =>
      change ∃ chosen ∈ (selectFixedLambda host (CutSource.apply (.lambda head body) argument)).toList,
        chosen.val = .cut (SubstitutionContext.singleTerm declarations head (.name 0) used.member) body
      rw [selectFixedLambda, Option.attach_eq_some _ ⟨_, selectLambda_exact bodyAt argAt chosen⟩]
      simp only [Option.map_some]
      exact ⟨_, List.mem_cons_self, rfl⟩

theorem fixedLambdaRules_sound (host : Host) : RootSound (fixedLambdaRules host) host :=
  fun move => (show FixedLambdaRoot host _ _ from move).toPrincipal.toEquality

theorem fixedLambdaRules_decrease (host : Host) : RootDecreasing (fixedLambdaRules host) :=
  fun move => principalRules_decrease host (show FixedLambdaRoot host _ _ from move).toPrincipal

private def applicationView (term : CutSource scope decls) : Option (ScriptClass scope decls × ScriptClass scope decls) :=
  match term with
  | .apply fn arg => some (scriptClass fn, scriptClass arg)
  | _ => none

private def binderView (term : CutSource scope decls) :
    Option (Σ domain : Small context, Σ head : Derivation context domain,
      ScriptClass (.term scope domain) (decls.termExtension head)) :=
  match term with
  | .lambda head body => some ⟨_, head, scriptClass body⟩
  | _ => none

private theorem scriptClass_eq {left right : CutSource scope decls} (same : ScriptEquivalent left right) :
    scriptClass left = scriptClass right :=
  Quotient.sound (s := scriptSetoid scope decls) same

private theorem ScriptEquivalent.applicationView_eq {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : applicationView first = applicationView next := by
  induction same with
  | refl _ => rfl
  | symm _ before => exact before.symm
  | trans _ _ before after => exact before.trans after
  | apply fn arg _ _ =>
    simp only [applicationView, scriptClass_eq fn, scriptClass_eq arg]
  | _ => rfl

private theorem ScriptEquivalent.binderView_eq {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : binderView first = binderView next := by
  induction same with
  | refl _ => rfl
  | symm _ before => exact before.symm
  | trans _ _ before after => exact before.trans after
  | lambda head body _ =>
    simp only [binderView, scriptClass_eq body]
  | _ => rfl

/-- Replay the canonical lambda step on any representative of its
script class. The application and binder views recover the actual
scopes and annotations, then the real checker results transport
through the two operand equations. -/
theorem FixedLambdaRoot.replay {first next source : CutSource scope decls}
    (step : FixedLambdaRoot host first next) (same : ScriptEquivalent first source) :
    ∃ target, FixedLambdaRoot host source target ∧ ScriptEquivalent next target := by
  cases step with
  | @beta _ head body argument _ _ used bodyAt argumentAt chosen =>
    have view := same.applicationView_eq
    cases source with
    | apply newFn newArg =>
      have pairEq := Option.some.inj view
      have fnEq := Quotient.exact (s := scriptSetoid _ _) (congrArg Prod.fst pairEq)
      have argEq := Quotient.exact (s := scriptSetoid _ _) (congrArg Prod.snd pairEq)
      have abstraction := fnEq.binderView_eq
      cases newFn with
      | lambda newHead newBody =>
        have joined := Option.some.inj abstraction
        simp only [Sigma.mk.injEq] at joined
        obtain ⟨sameDomain, tail⟩ := joined
        cases sameDomain
        have actualTail := eq_of_heq tail
        simp only [Sigma.mk.injEq] at actualTail
        obtain ⟨sameHead, bodies⟩ := actualTail
        cases sameHead
        have bodyEq := Quotient.exact (s := scriptSetoid _ _) (eq_of_heq bodies)
        have nextBody := eliminate_reflects host newBody _ ((bodyEq.eliminate_eq host).symm.trans bodyAt.accepts)
        have nextArg := eliminate_reflects host newArg _ ((argEq.eliminate_eq host).symm.trans argumentAt.accepts)
        let ctx := SubstitutionContext.singleTerm decls head (.name 0) used.member
        have output : ScriptEquivalent (.cut ctx body) (.cut ctx newBody) :=
          ScriptEquivalent.cut ctx ctx.written ctx.geometry rfl bodyEq
        exact ⟨_, .beta nextBody nextArg chosen, output⟩
      | _ => cases abstraction
    | _ => cases view

/-- The actual ordinary beta successor on a script class. Its
witness may initially come from any representative of the class. -/
def LambdaClassStep (host : Host) (first next : ScriptClass scope decls) : Prop :=
  ∃ source target, FixedLambdaRoot host source target ∧ scriptClass source = first ∧ scriptClass target = next

/-- The executable checker on any representative returns the unique
possible quotient target, if there is one. -/
theorem selectFixedLambda_class_exact (host : Host) (source : CutSource scope decls)
    (target : ScriptClass scope decls) :
    (selectFixedLambda host source).map (fun result => scriptClass result.val) = some target ↔
      LambdaClassStep host (scriptClass source) target := by
  constructor
  · intro accepted
    obtain ⟨selected, _, agrees⟩ := Option.map_eq_some_iff.mp accepted
    exact ⟨source, selected.val, selected.property, rfl, agrees⟩
  · rintro ⟨old, written, checked, classes, final⟩
    have same := Quotient.exact (s := scriptSetoid scope decls) classes
    obtain ⟨replayed, move, targetEq⟩ := checked.replay same
    obtain ⟨found, inList, literal⟩ := (finiteLambdaEnumerator host).complete move
    change found ∈ (selectFixedLambda host source).toList at inList
    have saw :
        (show Option {next : CutSource scope decls // (fixedLambdaRules host).moves source next} from
          selectFixedLambda host source) = some found :=
      Option.mem_toList.mp inList
    exact Option.map_eq_some_iff.mpr
      ⟨(show {next : CutSource scope decls // FixedLambdaRoot host source next} from found),
        saw, (congrArg scriptClass literal).trans ((scriptClass_eq targetEq).symm.trans final)⟩

def IsOrdinaryBetaHead (written : CutSource scope decls) : Prop :=
  match written with
  | .apply (.lambda _ _) _ => True
  | _ => False

/-- Keep every non-lambda inference rule and the fixed-script
ordinary beta rule. A separate certified script step can still
relate the discarded literal spellings. -/
def standardPrincipalRules (host : Host) : RootRelation :=
  ⟨fun first next => FixedLambdaRoot host first next ∨
    (¬ first.IsOrdinaryBetaHead ∧ PrincipalRoot host first next)⟩

theorem standardPrincipal_toPrincipal (host : Host) {first next : CutSource scope decls}
    (edge : (standardPrincipalRules host).moves first next) : PrincipalRoot host first next :=
  edge.elim FixedLambdaRoot.toPrincipal And.right

private theorem replayPrincipalRoot {first next : CutSource scope decls}
    (edge : PrincipalRoot host first next) :
    SourceConversion (withCanonicalBetaScripts (standardPrincipalRules host) host) first next := by
  by_cases written : first.IsOrdinaryBetaHead
  · cases edge with
    | lambda bodyAt argAt chosen script =>
      have canonical := FixedLambdaRoot.beta bodyAt argAt chosen
      classical
      by_cases same : script = .name 0
      · subst script
        exact .single (.inl (.root (.inl (.inl canonical))))
      · exact .more (.inl (.root (.inl (.inl canonical))))
          (.single (.inr (.root (.inr (.reset _ bodyAt argAt chosen same)))))
    | _ => exact (show False from written).elim
  · exact .single (.inl (.root (.inl (.inr ⟨written, edge⟩))))

private theorem replayScriptRoot {first next : CutSource scope decls}
    (edge : CanonicalBetaScriptRoot host first next) : SourceConversion (principalRules host) first next := by
  cases edge with
  | reset head bodyAt argAt chosen different =>
    exact .more (.inr (.root (.lambda bodyAt argAt chosen _)))
      (.single (.inl (.root (.lambda bodyAt argAt chosen (.name 0)))))

/-- Choosing one written script for ordinary beta and admitting the
checked script change generates exactly the old principal equality.
This is a contextual statement, including arbitrary nested cuts
and all typed Kan wall positions. -/
theorem principalConversion_standard_scripts_iff {first next : CutSource scope decls} :
    SourceConversion (principalRules host) first next ↔
      SourceConversion (withCanonicalBetaScripts (standardPrincipalRules host) host) first next := by
  constructor
  · intro original
    exact SourceConversion.convert_via_roots (targetRule := withCanonicalBetaScripts (standardPrincipalRules host) host)
      (fun edge => replayPrincipalRoot edge) original
  · intro standardized
    apply SourceConversion.convert_via_roots _ standardized
    intro _ _ _ _ _ _ edge
    rcases edge with principal | script
    · exact .single (.inl (.root (standardPrincipal_toPrincipal host principal)))
    · exact replayScriptRoot script

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
