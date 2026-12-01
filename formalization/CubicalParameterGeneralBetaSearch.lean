import CubicalParameterGeneralBeta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

namespace CheckedLambdaBody

variable {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
variable {codomain : Small domain.family.total} {registry : Conversions}

def select (decisions : AnnotationDecisions registry)
    (form : Derivation domain.family.total codomain) (body : ParameterRaw (.term scope domain)) :
    Option (CheckedLambdaBody registry form body) :=
  match found : body.infer registry with
  | none => none
  | some ⟨actualType, checked⟩ =>
    letI := decisions.types actualType codomain
    if same : actualType = codomain then by
      subst actualType
      exact
        letI := decisions.forms checked.derivation.formation form
        if formed : checked.derivation.formation = form then
          some ⟨checked, infer_sound found, formed⟩
        else none
    else none

theorem select_complete (decisions : AnnotationDecisions registry)
    {form : Derivation domain.family.total codomain} {body : ParameterRaw (.term scope domain)}
    (ready : CheckedLambdaBody registry form body) :
    select decisions form body = some ready := by
  cases ready with
  | mk checked read formed =>
    have original := (infer_iff _ _ _).mpr read
    unfold select
    split
    · rename_i missing
      rw [original] at missing
      contradiction
    · rename_i actualType actual selected
      cases Option.some.inj (selected.symm.trans original)
      simp only [dite_eq_left formed]
      rfl

end CheckedLambdaBody

namespace AnnotationDecisions

variable {registry : Conversions}

def chooseLambdaBeta (decisions : AnnotationDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} (source : ParameterRaw scope) :
    Option {target : ParameterRaw scope // LambdaBetaRoot registry source target} :=
  match source with
  | .apply head tail function arg => do
    let written ← decisions.lambdaHead head function
    let ready ← CheckedLambdaBody.select decisions tail written.body
    let actual ← ParameterSelectedArgument.select registry head arg
    letI := decisions.identity (.pi head tail)
    if identity : registry.query (.pi head tail) (.pi head tail) = some (FibrantIso.identity _) then
      let root := LambdaBetaRoot.beta head tail written.body arg ready actual identity
      let shape := congrArg (fun term => ParameterRaw.apply head tail term arg) written.spelling
      some ⟨instantiateTerm actual.checked.member written.body, shape.symm ▸ root⟩
    else none
  | _ => none

theorem chooseLambdaBeta_exact (decisions : AnnotationDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} (source target : ParameterRaw scope) :
    (decisions.chooseLambdaBeta source).map Subtype.val = some target ↔ LambdaBetaRoot registry source target := by
  constructor
  · intro selected
    obtain ⟨result, _, rfl⟩ := Option.map_eq_some_iff.mp selected
    exact result.property
  · intro root
    cases root with
    | beta head tail body arg ready actual identity =>
      simp only [chooseLambdaBeta, decisions.lambdaHead_exact head body, Option.bind_eq_bind, Option.bind_some,
        CheckedLambdaBody.select_complete decisions ready, actual.select_complete, dite_eq_left identity, Option.map_some]

/-- Old root choices keep priority. When their lookup is exhausted,
test whether the function is a lambda with the actual expected formation. -/
def lambdaSelector (annotations : AnnotationDecisions registry) (prior : AdministrativeDecisions registry) :
    RootSelector (lambdaBetaRule registry) where
  next source :=
    ((prior.introductionSelector.next source).map fun result => ⟨result.val, Or.inl result.property⟩).orElse
      fun _ => (annotations.chooseLambdaBeta source).map fun result => ⟨result.val, Or.inr result.property⟩
  exhausted source empty target move := by
    cases old : prior.introductionSelector.next source with
    | some => simp [old, Option.orElse] at empty
    | none =>
      rcases move with oldMove | beta
      · exact prior.introductionSelector.exhausted source old target oldMove
      · have missing : annotations.chooseLambdaBeta source = none := by
          simpa [old, Option.orElse, Option.map_eq_none_iff] using empty
        have found := (annotations.chooseLambdaBeta_exact source target).mpr beta
        rw [missing] at found
        cases found

def normalizeLambdas (annotations : AnnotationDecisions registry) (prior : AdministrativeDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} (source : ParameterRaw scope) :
    FinishedReduction (lambdaBetaRule registry) source :=
  let selector := annotations.lambdaSelector prior
  normalizeWith (lambdaBeta_decreases registry) selector.locate
    (fun term empty => (selector.locate_none_iff term).mp empty) source

theorem normalizeLambdas_recheck (annotations : AnnotationDecisions registry) (prior : AdministrativeDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} {source : ParameterRaw scope} {input : Typed scope}
    (accepted : source.infer registry = some input) :
    ∃ output, (annotations.normalizeLambdas prior source).normal.infer registry = some output ∧
      input.inferredMember = output.inferredMember :=
  (annotations.normalizeLambdas prior source).path.recheck (lambdaBeta_preserves registry) accepted

end AnnotationDecisions

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
