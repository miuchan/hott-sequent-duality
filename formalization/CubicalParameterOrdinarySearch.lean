import CubicalParameterPrincipalSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

/-- Primitive decisions on formed annotations and the selected identity
query. The matcher itself handles scope transport and checks operands. -/
structure AnnotationDecisions (registry : Conversions) where
  types : ∀ {context : Presheaf.{0}} (first next : Small context), Decidable (first = next)
  forms : ∀ {context : Presheaf.{0}} {type : Small context}
    (first next : Derivation context type), Decidable (first = next)
  identity : ∀ {context : Presheaf.{0}} {type : Small context} (form : Derivation context type),
    Decidable (registry.query form form = some (FibrantIso.identity type))

namespace AnnotationDecisions

variable {registry : Conversions}

private structure AscriptionSpelling {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} (form : Derivation context type) (term : ParameterRaw scope) where
  body : ParameterRaw scope
  spelling : term = .ascribe form body

private def ascriptionSpelling (decisions : AnnotationDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    (form : Derivation context type) (term : ParameterRaw scope) : Option (AscriptionSpelling form term) :=
  match term with
  | .ascribe (type := actualType) actualForm body =>
    letI := decisions.types actualType type
    if sameType : actualType = type then by
      subst actualType
      exact
        letI := decisions.forms actualForm form
        if sameForm : actualForm = form then some ⟨body, by rw [sameForm]⟩ else none
    else none
  | _ => none

structure LambdaHead {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    (head : Derivation context domain) (term : ParameterRaw scope) where
  body : ParameterRaw (.term scope domain)
  spelling : term = .lambda head body

/-- Match the annotation of a lambda while retaining its actual body
at the original dependent binder scope. -/
def lambdaHead (decisions : AnnotationDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    (head : Derivation context domain) (term : ParameterRaw scope) : Option (LambdaHead head term) :=
  match term with
  | .lambda (domain := actualDomain) actualHead body =>
    letI := decisions.types actualDomain domain
    if sameDomain : actualDomain = domain then by
      subst actualDomain
      exact
        letI := decisions.forms actualHead head
        if sameHead : actualHead = head then
          some ⟨body, congrArg (fun form => ParameterRaw.lambda form body) sameHead⟩
        else none
    else none
  | _ => none

theorem lambdaHead_exact (decisions : AnnotationDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    (head : Derivation context domain) (body : ParameterRaw (.term scope domain)) :
    decisions.lambdaHead (scope := scope) head (.lambda head body) = some ⟨body, rfl⟩ := by
  simp only [lambdaHead]
  rfl

private structure LambdaSpelling {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {bodyType : Small domain.family.total} (head : Derivation context domain)
    (tail : Derivation domain.family.total bodyType) (term : ParameterRaw scope) where
  body : ParameterRaw (.term scope domain)
  spelling : term = .lambda head (.ascribe tail body)

private def lambdaSpelling (decisions : AnnotationDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {bodyType : Small domain.family.total} (head : Derivation context domain)
    (tail : Derivation domain.family.total bodyType) (term : ParameterRaw scope) :
    Option (LambdaSpelling head tail term) := do
  let written ← decisions.lambdaHead head term
  let typed ← decisions.ascriptionSpelling tail written.body
  return ⟨typed.body, written.spelling.trans (congrArg (ParameterRaw.lambda head) typed.spelling)⟩

set_option maxHeartbeats 1000000 in
private theorem lambdaSpelling_present (decisions : AnnotationDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {bodyType : Small domain.family.total} (head : Derivation context domain)
    (tail : Derivation domain.family.total bodyType) (body : ParameterRaw (.term scope domain)) :
    (decisions.lambdaSpelling (scope := scope) head tail (.lambda head (.ascribe tail body))).isSome = true := by
  simp only [lambdaSpelling, lambdaHead_exact, ascriptionSpelling, Option.bind_eq_bind, Option.bind_some]
  rfl

private structure PairSpelling {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {bodyType : Small domain.family.total} (head : Derivation context domain)
    (tail : Derivation domain.family.total bodyType) (term : ParameterRaw scope) where
  left : ParameterRaw scope
  right : ParameterRaw scope
  spelling : term = .pair head tail left right

private def pairSpelling (decisions : AnnotationDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {bodyType : Small domain.family.total} (head : Derivation context domain)
    (tail : Derivation domain.family.total bodyType) (term : ParameterRaw scope) :
    Option (PairSpelling head tail term) :=
  match term with
  | .pair (domain := actualDomain) (bodyType := actualType) actualHead actualTail left right =>
    letI := decisions.types actualDomain domain
    if sameDomain : actualDomain = domain then by
      subst actualDomain
      exact
        letI := decisions.types actualType bodyType
        if sameType : actualType = bodyType then by
          subst actualType
          exact
            letI := decisions.forms actualHead head
            letI := decisions.forms actualTail tail
            if sameHead : actualHead = head then
              if sameTail : actualTail = tail then
                some ⟨left, right, by rw [sameHead, sameTail]⟩
              else none
            else none
        else none
    else none
  | _ => none

private theorem pairSpelling_complete (decisions : AnnotationDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
    {bodyType : Small domain.family.total} (head : Derivation context domain)
    (tail : Derivation domain.family.total bodyType) (left right : ParameterRaw scope) :
    decisions.pairSpelling head tail (.pair head tail left right) = some ⟨left, right, rfl⟩ := by
  simp only [pairSpelling]
  rfl

private abbrev OrdinaryReduct (registry : Conversions)
    {context : Presheaf.{0}} {scope : Telescope context count} (term : ParameterRaw scope) :=
  {target : ParameterRaw scope // OrdinaryRootStep registry term target}

private def transport {context : Presheaf.{0}} {scope : Telescope context count}
    {source spelled : ParameterRaw scope} (same : source = spelled)
    (reduct : OrdinaryReduct registry spelled) : OrdinaryReduct registry source :=
  ⟨reduct.val, same.symm ▸ reduct.property⟩

/-- Match the principal dependent product or sum rule, testing actual
annotations before the checker selects the dependent argument. -/
def ordinary (decisions : AnnotationDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} (source : ParameterRaw scope) :
    Option (OrdinaryReduct registry source) :=
  match source with
  | .apply head tail function argument => do
    let spelling ← decisions.lambdaSpelling head tail function
    letI := decisions.identity (.pi head tail)
    if identity : registry.query (.pi head tail) (.pi head tail) = some (FibrantIso.identity _) then
      (ParameterSelectedArgument.select registry head argument).map fun actual =>
        transport (congrArg (fun term => ParameterRaw.apply head tail term argument) spelling.spelling)
          ⟨_, .beta head tail spelling.body argument actual identity⟩
    else none
  | .first head tail operand => do
    let spelling ← decisions.pairSpelling head tail operand
    letI := decisions.identity (.sigma head tail)
    if identity : registry.query (.sigma head tail) (.sigma head tail) = some (FibrantIso.identity _) then
      some (transport (congrArg (ParameterRaw.first head tail) spelling.spelling)
        ⟨_, .first head tail spelling.left spelling.right identity⟩)
    else none
  | .second head tail operand => do
    let spelling ← decisions.pairSpelling head tail operand
    letI := decisions.identity (.sigma head tail)
    if identity : registry.query (.sigma head tail) (.sigma head tail) = some (FibrantIso.identity _) then
      (ParameterSelectedArgument.select registry head spelling.left).map fun actual =>
        transport (congrArg (ParameterRaw.second head tail) spelling.spelling)
          ⟨_, .second head tail spelling.left spelling.right actual identity⟩
    else none
  | _ => none

theorem ordinary_exhausted (decisions : AnnotationDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} (source : ParameterRaw scope)
    (empty : decisions.ordinary source = none) (target : ParameterRaw scope) :
    ¬ OrdinaryRootStep registry source target := by
  intro move
  cases move with
  | beta head tail body arg actual identity =>
    cases spelling : decisions.lambdaSpelling head tail (.lambda head (.ascribe tail body)) with
    | none =>
      have appears := decisions.lambdaSpelling_present head tail body
      rw [spelling] at appears
      contradiction
    | some found => simp [ordinary, spelling, identity, actual.select_complete] at empty
  | first head tail left right identity =>
    simp [ordinary, decisions.pairSpelling_complete head tail left right, identity] at empty
  | second head tail left right actual identity =>
    simp [ordinary, decisions.pairSpelling_complete head tail left right, identity, actual.select_complete] at empty

theorem ordinary_none_iff (decisions : AnnotationDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} (source : ParameterRaw scope) :
    decisions.ordinary source = none ↔ ∀ target, ¬ OrdinaryRootStep registry source target := by
  refine ⟨decisions.ordinary_exhausted source, ?_⟩
  intro absent
  cases found : decisions.ordinary source with
  | none => rfl
  | some target => exact (absent target.val target.property).elim

/-- Implement the ordinary half of the normalizer's decisions using
only primitive annotation comparisons and the supplied checker. -/
def principalDecisions (decisions : AnnotationDecisions registry)
    (findFull : ∀ {context : Presheaf.{0}} {count arity} {scope : Telescope context count}
      (written : CodedComposition scope arity), Option {index : Fin arity // written.Full index})
    (exhausted : ∀ {context : Presheaf.{0}} {count arity} {scope : Telescope context count}
      (written : CodedComposition scope arity), findFull written = none → ∀ index, ¬written.Full index) :
    PrincipalDecisions registry where
  ordinary := decisions.ordinary
  ordinary_exhausted := decisions.ordinary_exhausted
  fullWall := findFull
  fullWall_exhausted := exhausted

end AnnotationDecisions

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
