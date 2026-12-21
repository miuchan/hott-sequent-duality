import CubicalParameterDecoratedOrdinary

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

/-- Return only comparisons supported by actual evidence. This matcher
can decline a comparison when the presentation has no decision for it. -/
structure OrdinaryHeadMatching where
  sameType : ∀ {context : Presheaf.{0}} (left right : Small context), Option (PLift (left = right))
  identity : ∀ {context : Presheaf.{0}} {type : Small context} (iso : FibrantIso type type),
    Option (PLift (iso = FibrantIso.identity type))

private def withSameType {context : Presheaf.{0}} {Result : Type u} (matching : OrdinaryHeadMatching)
    (left right : Small context) (action : left = right → Option Result) : Option Result :=
  match matching.sameType left right with
  | none => none
  | some agreed => action agreed.down

private structure Value (context : Presheaf.{0}) where
  type : Small context
  member : Section type

private theorem Value.member_eq {context : Presheaf.{0}} {type : Small context} {left right : Section type}
    (same : Value.mk type left = Value.mk type right) : left = right := by
  cases same
  rfl

private def readIdentity {context : Presheaf.{0}} {source target : Small context}
    (matching : OrdinaryHeadMatching) (iso : FibrantIso source target) (term : Section source) :
    Option (PLift (Value.mk target (DependentPiSigma.convert iso term) = Value.mk source term)) := by
  cases matching.sameType source target with
  | none => exact none
  | some equalTypes =>
    have equal := equalTypes.down
    subst target
    cases matching.identity iso with
    | none => exact none
    | some identity =>
      have exactIso := identity.down
      subst iso
      exact some ⟨rfl⟩

private structure LambdaHead {context : Presheaf.{0}} (scope : Telescope context count) (value : Value context) where
  domain : Small context
  codomain : Small domain.family.total
  body : Section codomain
  formed : Derivation context domain
  term : ParameterDecorated (.term scope domain) body
  actual : Value.mk (domain.pi codomain) (DependentPiSigma.lambda body) = value

private def lambdaHead (matching : OrdinaryHeadMatching) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} →
    ParameterDecorated scope member → Option (LambdaHead scope (Value.mk type member))
  | _, _, _, _, _, .lambda form body => some ⟨_, _, _, form, body, rfl⟩
  | _, _, _, _, _, .convert (member := member) _ iso child =>
    match readIdentity matching iso member with
    | none => none
    | some same => (lambdaHead matching child).map (fun view => same.down.symm ▸ view)
  | _, _, _, _, _, _ => none

private structure PairHead {context : Presheaf.{0}} (scope : Telescope context count) (value : Value context) where
  domain : Small context
  codomain : Small domain.family.total
  first : Section domain
  second : Section (codomain.reindex first.member)
  formed : Derivation domain.family.total codomain
  left : ParameterDecorated scope first
  right : ParameterDecorated scope second
  actual : Value.mk (domain.sigma codomain) (DependentPiSigma.pairTerm first second) = value

private def pairHead (matching : OrdinaryHeadMatching) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} →
    ParameterDecorated scope member → Option (PairHead scope (Value.mk type member))
  | _, _, _, _, _, .pair form left right => some ⟨_, _, _, _, form, left, right, rfl⟩
  | _, _, _, _, _, .convert (member := member) _ iso child =>
    match readIdentity matching iso member with
    | none => none
    | some same => (pairHead matching child).map (fun view => same.down.symm ▸ view)
  | _, _, _, _, _, _ => none

private def lambdaContraction {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {codomain : Small domain.family.total} {function : Section (domain.pi codomain)} {argument : Section domain}
    (matching : OrdinaryHeadMatching) (tail : Derivation _ codomain)
    (fn : ParameterDecorated scope function) (arg : ParameterDecorated scope argument)
    (view : LambdaHead scope (Value.mk (domain.pi codomain) function)) :
    Option (Replacement (ParameterDecorated.apply tail fn arg)) := by
  rcases view with ⟨bodyDomain, bodyCodomain, body, head, term, actual⟩
  refine withSameType matching bodyDomain domain (fun equalDomain => ?_)
  subst bodyDomain
  refine withSameType matching bodyCodomain codomain (fun equalCodomain => ?_)
  subst bodyCodomain
  have sameFunction := Value.member_eq actual
  let result := betaBody (argument := argument) tail term
  refine some (Replacement.ofReading (.apply tail fn arg) result ?_)
  exact (betaBody_exact head tail term arg).trans
    (congrArg (fun value => InferredMember.mk _
      (DependentPiSigma.application value argument) (.pull tail argument.member)) sameFunction)

private def firstContraction {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {codomain : Small domain.family.total} {pair : Section (domain.sigma codomain)}
    (matching : OrdinaryHeadMatching) (formed : Derivation context domain) (term : ParameterDecorated scope pair)
    (view : PairHead scope (Value.mk (domain.sigma codomain) pair)) :
    Option (Replacement (ParameterDecorated.first formed term)) := by
  rcases view with ⟨pairDomain, pairCodomain, first, second, tail, left, right, actual⟩
  refine withSameType matching pairDomain domain (fun equalDomain => ?_)
  subst pairDomain
  refine withSameType matching pairCodomain codomain (fun equalCodomain => ?_)
  subst pairCodomain
  refine some (Replacement.ofReading (.first formed term) (firstField formed left) ?_)
  exact (firstField_exact formed tail left right).trans
    (congrArg (fun value => InferredMember.mk _ (DependentPiSigma.sigmaFirst value) formed) (Value.member_eq actual))

private def secondContraction {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {codomain : Small domain.family.total} {pair : Section (domain.sigma codomain)}
    (matching : OrdinaryHeadMatching) (formed : Derivation _ codomain) (term : ParameterDecorated scope pair)
    (view : PairHead scope (Value.mk (domain.sigma codomain) pair)) :
    Option (Replacement (ParameterDecorated.second formed term)) := by
  rcases view with ⟨pairDomain, pairCodomain, first, second, _, left, right, actual⟩
  refine withSameType matching pairDomain domain (fun equalDomain => ?_)
  subst pairDomain
  refine withSameType matching pairCodomain codomain (fun equalCodomain => ?_)
  subst pairCodomain
  refine some (Replacement.ofReading (.second formed term) (secondField (first := first) formed right) ?_)
  exact (secondField_exact formed left right).trans
    (congrArg (fun value => InferredMember.mk _ (DependentPiSigma.sigmaSecond value)
      (.pull formed (DependentPiSigma.sigmaFirst value).member)) (Value.member_eq actual))

/-- Recognition is based on the actual checked introduction under a
chain of certified identity conversions, with the actual domain and
codomain matched before contraction. An opaque conversion is retained. -/
def contractOrdinaryHead (matching : OrdinaryHeadMatching) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} →
    (source : ParameterDecorated scope member) → Option (Replacement source)
  | _, _, _, _, _, .apply form fn arg =>
    (lambdaHead matching fn).bind (lambdaContraction matching form fn arg)
  | _, _, _, _, _, .first form operand =>
    (pairHead matching operand).bind (firstContraction matching form operand)
  | _, _, _, _, _, .second form operand =>
    (pairHead matching operand).bind (secondContraction matching form operand)
  | _, _, _, _, _, _ => none

theorem beta_head_selected {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {codomain : Small domain.family.total} {body : Section codomain} {argument : Section domain}
    (matching : OrdinaryHeadMatching) (head : Derivation context domain) (tail : Derivation _ codomain)
    (term : ParameterDecorated (.term scope domain) body) (arg : ParameterDecorated scope argument)
    (domains : matching.sameType domain domain = some ⟨rfl⟩)
    (codomains : matching.sameType codomain codomain = some ⟨rfl⟩) :
    (contractOrdinaryHead matching (.apply tail (.lambda head term) arg)).isSome = true := by
  simp [contractOrdinaryHead, lambdaHead, lambdaContraction, withSameType, domains, codomains]

theorem pair_heads_selected {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {codomain : Small domain.family.total} {first : Section domain} {second : Section (codomain.reindex first.member)}
    (matching : OrdinaryHeadMatching) (head : Derivation context domain) (tail : Derivation _ codomain)
    (left : ParameterDecorated scope first) (right : ParameterDecorated scope second)
    (domains : matching.sameType domain domain = some ⟨rfl⟩)
    (codomains : matching.sameType codomain codomain = some ⟨rfl⟩) :
    (contractOrdinaryHead matching (.first head (.pair tail left right))).isSome = true ∧
      (contractOrdinaryHead matching (.second tail (.pair tail left right))).isSome = true := by
  simp [contractOrdinaryHead, pairHead, firstContraction, secondContraction, withSameType, domains, codomains]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated
