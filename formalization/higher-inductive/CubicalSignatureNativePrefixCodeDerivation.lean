import CubicalSignatureNativePrefixDecodedPositiveStep

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeDerivation

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening CheckedCode)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixCodeMeaningSubstitution (along shiftVariable freshSite freshUniverse retainUniverse)
open SignatureNativePrefixPositiveCodeProducers (Producer Body opened)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixTermExpressions (Member Substitution)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- One checked cut into the universe. The body code's generic name
    is compared before any operand is substituted. -/
structure PositiveStep (host : Host.{u}) (site : Site P.paths scope) (function argument source : RawTerm) where
  domainSource : RawTerm
  domain : CodeRead host site domainSource
  producer : Producer host scope function
  aligns : producer.change.thenMap producer.domain.name = domain.code.name
  generic : ∀ code : Term (scope.decoded domain.code).total russellUniverse.{u},
    RawTerm.code host (scope.decoded domain.code) source = some code →
      code.name = (producer.genericCode domain.code aligns).name
  operand : Member host site argument
  member : MemberAt domain.code.name
  picked : host.atMember domain.code operand.lexical = some member
  index : ∀ X, operand.index.map X = domain.index.map X

namespace PositiveStep

variable {function argument source : RawTerm} (step : PositiveStep host site function argument source)

abbrev binder := opened step.domain

def substitution : Substitution site step.binder :=
  Substitution.positive step.domain step.operand step.picked step.index

def body (meaning : Meaning host step.binder source) : Body step.producer step.domain :=
  ⟨step.aligns, source, meaning, step.generic meaning.code meaning.checked⟩

def interpret (meaning : Meaning host step.binder source) : Meaning host site (.positiveApply function argument) :=
  (step.body meaning).apply step.operand step.picked step.index

theorem name (meaning : Meaning host step.binder source) :
    (step.interpret meaning).code.name = step.substitution.lexical.thenMap meaning.code.name :=
  (step.producer.specializes step.domain.code step.aligns step.member).trans
    (congrArg step.member.term.name.thenMap (step.generic meaning.code meaning.checked).symm)

theorem family (meaning : Meaning host step.binder source) (X : P.models.Obj) :
    (step.interpret meaning).endpoint.family X =
      (meaning.endpoint.family X).reindex (step.substitution.arity.map X) :=
  congrArg (fun entry => entry.family X) ((step.body meaning).apply_endpoint step.operand step.picked step.index)

theorem preservesPaths (meaning : Meaning host step.binder source) (chosen : ExactPaths meaning.endpoint) :
    ExactPaths (step.interpret meaning).endpoint :=
  (step.body meaning).apply_paths step.operand step.picked step.index chosen

/-- Reuse a checked generic producer body through uniqueness of its
    original native code read. -/
def ofBody {writtenDomain : RawTerm} {domain : CodeRead host site writtenDomain}
    {producer : Producer host scope function} (known : Body producer domain)
    (operand : Member host site argument) {member : MemberAt domain.code.name}
    (picked : host.atMember domain.code operand.lexical = some member)
    (index : ∀ X, operand.index.map X = domain.index.map X) :
    PositiveStep host site function argument known.written :=
  ⟨writtenDomain, domain, producer, known.domainFits, fun _code read =>
    (congrArg (fun value : Term (scope.decoded domain.code).total russellUniverse.{u} => value.name)
      (Option.some.inj (read.symm.trans known.meaning.checked))).trans known.generic,
    operand, member, picked, index⟩

end PositiveStep

/-- Typed structural code syntax across actual opened sites. A positive cut
    and an external product both recurse into their already opened body. -/
inductive CodeDerivation (host : Host.{u}) :
    ∀ {P : Prefix B} {scope : Scope.{u}}, Site P.paths scope → RawTerm → Type (u+3) where
  | known {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm} :
      Meaning host site source → CodeDerivation host site source
  | fresh {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope) :
      CodeDerivation (P := P.adjoinUniverse site.input) host (freshSite site) (.variable 0)
  | retainUniverse {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {slot : Nat} :
      CodeDerivation host site (.variable slot) →
      CodeDerivation (P := P.adjoinUniverse site.input) host (freshSite site) (.variable (slot+1))
  | shift {P : Prefix B} {scope target : Scope.{u}} {site : Site P.paths scope} {prior : Site P.paths target}
      {slot : Nat} (sub : Substitution site prior) (weakens : ScopeWeakening target scope)
      (over : weakens.map = sub.lexical) :
      CodeDerivation host prior (.variable slot) → CodeDerivation host site (.variable (slot+weakens.offset))
  | positive {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {function argument source : RawTerm}
      (step : PositiveStep host site function argument source) :
      CodeDerivation host step.binder source → CodeDerivation host site (.positiveApply function argument)
  | decodedPositive {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {function argument source : RawTerm}
      (step : SignatureNativePrefixDecodedPositiveStep.Step host site function argument source) :
      CodeDerivation host step.binder source → CodeDerivation host site (.positiveApply function argument)
  | externalProduct {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {token : Nat}
      {domain : Fibrant.{u+1,u} scope.base} {source : RawTerm} :
      host.external.type scope.base token = some domain →
      CodeDerivation host (site.externalBinder domain) source → CodeDerivation host site (.infinitaryProduct token source)

namespace CodeDerivation

def evaluate {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
    (tree : CodeDerivation host site source) : Meaning host site source := by
  induction tree with
  | known meaning => exact meaning
  | fresh site => exact freshUniverse host site
  | retainUniverse _ meaning => exact SignatureNativePrefixCodeMeaningSubstitution.retainUniverse meaning
  | shift sub weakening over _ meaning => exact shiftVariable sub _ meaning weakening over
  | positive step _ meaning => exact step.interpret meaning
  | decodedPositive step _ meaning => exact step.interpret meaning
  | externalProduct lookup _ meaning => exact SignatureNativePrefixInfinitaryCodeSemantics.product lookup meaning

variable {source : RawTerm} (tree : CodeDerivation host site source)

theorem checked : RawTerm.code host scope source = some tree.evaluate.code :=
  tree.evaluate.checked

theorem decoded (X : P.models.Obj) :
    tree.evaluate.endpoint.family X = Russell.decodeFibrant ((site.chart X).thenMap tree.evaluate.code.name) :=
  tree.evaluate.decodes X

theorem selected {X : P.models.Obj} (value : CheckedCode host (site.chart X) source) :
    tree.evaluate.endpoint.family X = Russell.decodeFibrant ((site.chart X).thenMap value.code.name) :=
  tree.evaluate.selected_family value

/-- A chain of positive body openings records a single composite of
    the actual lexical and native substitutions. -/
inductive PositiveChain (P : Prefix B) :
    ∀ {scope target : Scope.{u}} {here : Site P.paths scope} {there : Site P.paths target} {written source : RawTerm},
      CodeDerivation host here written → CodeDerivation host there source → Substitution here there → Type (u+3) where
  | stop {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
      (tree : CodeDerivation host site source) : PositiveChain P tree tree (Substitution.id site)
  | step {scope target : Scope.{u}} {here : Site P.paths scope} {there : Site P.paths target}
      {function argument middleSource source : RawTerm} (step : PositiveStep host here function argument middleSource)
      {body : CodeDerivation host step.binder middleSource}
      {leaf : CodeDerivation host there source} {sub : Substitution step.binder there} :
      PositiveChain P body leaf sub → PositiveChain P (.positive step body) leaf (step.substitution.thenMap sub)

namespace PositiveChain

variable {target : Scope.{u}} {there : Site P.paths target} {last : RawTerm}
  {leaf : CodeDerivation host there last} {sub : Substitution site there}
  (chain : PositiveChain P tree leaf sub)

include chain
theorem code_name : tree.evaluate.code.name = sub.lexical.thenMap leaf.evaluate.code.name := by
  induction chain with
  | stop _ => rfl
  | step step _ ih =>
    exact (step.name _).trans (congrArg step.substitution.lexical.thenMap ih)

/-- Every hereditary cut gives the actual leaf family pulled along the
    composite argument map, with equality of the chosen Kan operations. -/
theorem family (X : P.models.Obj) :
    tree.evaluate.endpoint.family X = (leaf.evaluate.endpoint.family X).reindex (sub.arity.map X) := by
  induction chain with
  | stop tree => exact (tree.evaluate.endpoint.family X).reindex_identity.symm
  | step step _ ih =>
    exact (step.family _ X).trans
      ((congrArg (fun family => family.reindex (step.substitution.arity.map X)) ih).trans
        (Fibrant.reindex_compose _ _ _))

theorem paths (chosen : ExactPaths leaf.evaluate.endpoint) : ExactPaths tree.evaluate.endpoint := by
  induction chain with
  | stop _ => exact chosen
  | step step _ ih => exact step.preservesPaths _ (ih chosen)

end PositiveChain
end CodeDerivation

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeDerivation
