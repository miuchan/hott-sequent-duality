import CubicalLexicalJudgmentAdequacy
import CubicalRawOrdinaryReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open BoundSides (Dimension)
open DependentPaths (Ambient BoundaryMatches Endpoints Interval endpointPosition endpointSite siteMap scopedPosition
  formPath line pathType abstractAt applyHead evaluationSite)

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {host : LexicalHost} {declarations : VariableDeclarations scope}

def checkedEndpoints {ambient : Ambient context} (form : Derivation _ ambient)
    (lower : SurfaceAt scope (.pull form (endpointSite context false)))
    (upper : SurfaceAt scope (.pull form (endpointSite context true))) : Endpoints ambient
  | false => lower.member
  | true => upper.member

/-- A visible, formed Path is applied at the actual signed coordinate.
The old and new eliminators agree on the complete pulled reading. -/
theorem formedPath_application {ambient : Ambient context}
    (form : Derivation _ ambient) (ends : Endpoints ambient)
    (checked : SurfaceAt scope (formPath form ends)) (position : Dimension scope.dimensionCount) :
    ∃ result : SurfaceReading scope,
      (SurfaceReading.ofDecorated checked.term).pathApplyScoped position = some result ∧
        result.inferredMember =
          ⟨ambient.reindex (evaluationSite (line ends) (scopedPosition scope position)),
            applyHead (line ends) checked.member (scopedPosition scope position),
            .pull form (evaluationSite (line ends) (scopedPosition scope position))⟩ := by
  let operand := SurfaceReading.ofDecorated checked.term
  let prior := Typed.given (scope := scope) (formPath form ends) checked.member
  have exactReading : operand.inferredMember = prior.inferredMember :=
    congrArg (InferredMember.mk _ checked.member) checked.formation
  have selected := operand.pathApplyScoped_recheck position exactReading
  change (operand.pathApplyScoped position).map SurfaceReading.inferredMember = some _ at selected
  exact Option.map_eq_some_iff.mp selected

private theorem lexical_formedPath_application {ambient : TypeReading (Russell.UATransport.intervalProduct context)}
    {family : LexicalType count (scope.dimensionCount + 1)}
    {lower upper operand : LexicalTerm count scope.dimensionCount}
    {low : SurfaceAt scope (.pull ambient.expected.form (endpointSite context false))}
    {high : SurfaceAt scope (.pull ambient.expected.form (endpointSite context true))}
    (formed : Forms host (.dimension scope) declarations.dimensionExtension family ambient)
    (lowerAt : Checks host scope declarations lower ⟨⟨_, .pull ambient.expected.form (endpointSite context false)⟩, none⟩ low)
    (upperAt : Checks host scope declarations upper ⟨⟨_, .pull ambient.expected.form (endpointSite context true)⟩, none⟩ high)
    {path : SurfaceAt scope (formedPath ambient.expected.form low high).expected.form}
    (operandAt : Checks host scope declarations operand (formedPath ambient.expected.form low high) path)
    (position : Dimension scope.dimensionCount) :
    let data := line (checkedEndpoints ambient.expected.form low high)
    let coordinate := scopedPosition scope position
    ∃ result : SurfaceReading scope,
      Synthesizes host scope declarations (.pathApply (.annotate (.path family lower upper) operand) position) result ∧
        result.inferredMember = ⟨ambient.expected.type.reindex (evaluationSite data coordinate),
          applyHead data path.member coordinate, .pull ambient.expected.form (evaluationSite data coordinate)⟩ := by
  obtain ⟨result, applies, observation⟩ :=
    formedPath_application ambient.expected.form (checkedEndpoints ambient.expected.form low high) path position
  exact ⟨result, .pathApply (.annotate (.path formed lowerAt upperAt) operandAt) applies, observation⟩

private theorem application_of_abstraction {ambient : Ambient context} (form : Derivation _ ambient)
    (body : Section ambient) (ends : Endpoints ambient) (agreement : BoundaryMatches body ends)
    (position : Map context Interval) :
    InferredMember.mk _
      (applyHead (line ends) (abstractAt body ends agreement) position) (.pull form (evaluationSite (line ends) position)) =
    InferredMember.mk _ (body.pull (siteMap position)) (.pull form (siteMap position)) := by
  apply pulledMember_eq form (DependentPaths.expectedSite (endpoints := ends) position)
  intro d site
  let actual := siteMap position
  exact (DependentPaths.abstractAt_apply_value body ends agreement position site).trans
    (Section.recover_value (Comparison.canonical ambient actual) (body.along actual) site).symm

/-- The lexical Path beta rule identifies the synthesized application
with the actual specialization of the checked abstraction body. -/
theorem lexical_path_beta {ambient : TypeReading (Russell.UATransport.intervalProduct context)}
    {family : LexicalType count (scope.dimensionCount + 1)}
    {lower upper : LexicalTerm count scope.dimensionCount}
    {body : LexicalTerm count (scope.dimensionCount + 1)}
    {low : SurfaceAt scope (.pull ambient.expected.form (endpointSite context false))}
    {high : SurfaceAt scope (.pull ambient.expected.form (endpointSite context true))}
    {inside : SurfaceAt (.dimension scope) ambient.expected.form}
    {boundary : DependentPaths.BoundaryCheck ambient.expected.type}
    (formed : Forms host (.dimension scope) declarations.dimensionExtension family ambient)
    (lowerAt : Checks host scope declarations lower ⟨⟨_, .pull ambient.expected.form (endpointSite context false)⟩, none⟩ low)
    (upperAt : Checks host scope declarations upper ⟨⟨_, .pull ambient.expected.form (endpointSite context true)⟩, none⟩ high)
    (bodyAt : Checks host (.dimension scope) declarations.dimensionExtension body ⟨ambient.expected, none⟩ inside)
    (available : host.pathBoundary ambient.expected.type = some boundary)
    (fits : BoundaryMatches inside.member (checkedEndpoints ambient.expected.form low high))
    (position : Dimension scope.dimensionCount) :
    let change := siteMap (scopedPosition scope position)
    ∃ result : SurfaceReading scope,
      synthesizeWithDeclarations host scope declarations
        (.pathApply (.annotate (.path family lower upper) (.pathAbstract body)) position) = some result ∧
      result.inferredMember =
        ⟨ambient.expected.type.reindex change, inside.member.pull change, .pull ambient.expected.form change⟩ := by
  let ends := checkedEndpoints ambient.expected.form low high
  let path := ExpectedType.introducePath ambient.expected.form ends inside fits
  have checked : Checks host scope declarations (.pathAbstract body) (formedPath ambient.expected.form low high) path := by
    exact Checks.pathAbstract (goal := formedPath ambient.expected.form low high)
      (ends := ends) (site := IntroductionSite.direct)
      rfl bodyAt available fits
  obtain ⟨result, reads, exactRead⟩ := lexical_formedPath_application formed lowerAt upperAt checked position
  exact ⟨result, (synthesize_iff host _ _ _ _).mpr reads, exactRead.trans
    (application_of_abstraction ambient.expected.form inside.member ends fits (scopedPosition scope position))⟩

private theorem application_at_endpoint {ambient : Ambient context} (form : Derivation _ ambient)
    (ends : Endpoints ambient) (path : Section (pathType ends))
    (position : Map context Interval) (side : Bool) (atEnd : position = endpointPosition context side) :
    InferredMember.mk _ (applyHead (line ends) path position) (.pull form (evaluationSite (line ends) position)) =
      InferredMember.mk _ (ends side) (.pull form (endpointSite context side)) := by
  subst position
  apply pulledMember_eq form (DependentPaths.expectedSite (endpoints := ends) (endpointPosition context side))
  exact fun site => DependentPaths.applyHead_endpoint (line ends) path side site

/-- A signed expression that denotes a declared endpoint recovers
that endpoint's checked section and literal endpoint formation. -/
theorem lexical_path_endpoint {ambient : TypeReading (Russell.UATransport.intervalProduct context)}
    {family : LexicalType count (scope.dimensionCount + 1)}
    {lower upper operand : LexicalTerm count scope.dimensionCount}
    {low : SurfaceAt scope (.pull ambient.expected.form (endpointSite context false))}
    {high : SurfaceAt scope (.pull ambient.expected.form (endpointSite context true))}
    (formed : Forms host (.dimension scope) declarations.dimensionExtension family ambient)
    (lowerAt : Checks host scope declarations lower ⟨⟨_, .pull ambient.expected.form (endpointSite context false)⟩, none⟩ low)
    (upperAt : Checks host scope declarations upper ⟨⟨_, .pull ambient.expected.form (endpointSite context true)⟩, none⟩ high)
    {path : SurfaceAt scope (formedPath ambient.expected.form low high).expected.form}
    (operandAt : Checks host scope declarations operand (formedPath ambient.expected.form low high) path)
    {position : Dimension scope.dimensionCount} {side : Bool}
    (atEnd : Raw.EndpointArgument position side) :
    ∃ result : SurfaceReading scope,
      synthesizeWithDeclarations host scope declarations
        (.pathApply (.annotate (.path family lower upper) operand) position) = some result ∧
      result.inferredMember = ⟨ambient.expected.type.reindex (endpointSite context side),
        checkedEndpoints ambient.expected.form low high side, .pull ambient.expected.form (endpointSite context side)⟩ := by
  obtain ⟨result, checked, exactRead⟩ := lexical_formedPath_application formed lowerAt upperAt operandAt position
  exact ⟨result, (synthesize_iff host _ _ _ _).mpr checked, exactRead.trans
    (application_at_endpoint ambient.expected.form (checkedEndpoints ambient.expected.form low high)
      path.member (scopedPosition scope position) side (atEnd.scoped scope))⟩

/-- If a checked abstraction is applied at an endpoint, the specialized
body and the declared endpoint have literally the same observed fibre,
section, and formation. This is the overlap of the two Path equations. -/
theorem path_beta_endpoint_agree {ambient : Ambient context} (form : Derivation _ ambient)
    (body : Section ambient) (ends : Endpoints ambient) (agreement : BoundaryMatches body ends)
    {position : Dimension scope.dimensionCount} {side : Bool} (atEnd : Raw.EndpointArgument position side) :
    let change := siteMap (scopedPosition scope position)
    InferredMember.mk _ (body.pull change) (.pull form change) =
      InferredMember.mk _ (ends side) (.pull form (endpointSite context side)) := by
  have beta := application_of_abstraction form body ends agreement (scopedPosition scope position)
  have endpoint := application_at_endpoint form ends (abstractAt body ends agreement)
    (scopedPosition scope position) side (atEnd.scoped scope)
  exact beta.symm.trans endpoint

/-- A checked specialization that projects to the original body is
the actual pullback section, by the Cartesian lift property. This
applies to both ordinary substitution and dimension specialization. -/
theorem checked_pull_reading {old : Presheaf.{0}} {source : Telescope old oldCount} {type : Small old}
    (form : Derivation old type) (body : SurfaceAt source form) (change : Map context old)
    (specialized : SurfaceAt scope (.pull form change))
    (projects : Section.Compares (Comparison.canonical type change) body.member specialized.member) :
    specialized.term.inferredMember = ⟨type.reindex change, body.member.pull change, .pull form change⟩ := by
  have member := section_eq_of_member (Section.recover_unique
    (Comparison.canonical type change) (body.member.along change) specialized.member projects)
  exact (congrArg (InferredMember.mk _ specialized.member) specialized.formation).trans
    (congrArg (fun value => InferredMember.mk _ value (.pull form change)) member)

theorem specializedBody_reading {ambient : Ambient context} (form : Derivation _ ambient)
    (body : SurfaceAt (.dimension scope) form) (position : Dimension scope.dimensionCount)
    (specialized : SurfaceAt scope (.pull form (siteMap (scopedPosition scope position))))
    (projects : Section.Compares (Comparison.canonical ambient (siteMap (scopedPosition scope position)))
      body.member specialized.member) :
    specialized.term.inferredMember = ⟨ambient.reindex (siteMap (scopedPosition scope position)),
      body.member.pull (siteMap (scopedPosition scope position)), .pull form (siteMap (scopedPosition scope position))⟩ :=
  checked_pull_reading form body _ specialized projects

private theorem directAbstraction_check {ambient : Ambient context} (form : Derivation _ ambient)
    (low : SurfaceAt scope (.pull form (endpointSite context false)))
    (high : SurfaceAt scope (.pull form (endpointSite context true)))
    (body : LexicalTerm count (scope.dimensionCount + 1))
    (checked : SurfaceAt scope (formedPath form low high).expected.form) :
    checkWithDeclarations host scope declarations (.pathAbstract body) (formedPath form low high) = some checked ↔
      ∃ (inside : SurfaceAt (.dimension scope) form) (boundary : DependentPaths.BoundaryCheck ambient),
        checkWithDeclarations host (.dimension scope) declarations.dimensionExtension body ⟨⟨_, form⟩, none⟩ = some inside ∧
        host.pathBoundary ambient = some boundary ∧ ∃ agreement : BoundaryMatches inside.member (checkedEndpoints form low high),
          ExpectedType.introducePath form (checkedEndpoints form low high) inside agreement = checked := by
  rw [checkWithDeclarations.eq_def]
  exact ExpectedType.StandardPathHead.checkOptional_formed_exact form (checkedEndpoints form low high)
    (fun expected => checkWithDeclarations host (.dimension scope) declarations.dimensionExtension body ⟨expected, none⟩)
    host.pathBoundary checked

/-- Every accepted instance of the direct lexical beta expression
supplies the actual abstraction body for its semantic equation. -/
theorem lexical_path_beta_accepted
    {family : LexicalType count (scope.dimensionCount + 1)}
    {lower upper : LexicalTerm count scope.dimensionCount}
    {body : LexicalTerm count (scope.dimensionCount + 1)}
    {position : Dimension scope.dimensionCount} {result : SurfaceReading scope}
    (accepted : synthesizeWithDeclarations host scope declarations
      (.pathApply (.annotate (.path family lower upper) (.pathAbstract body)) position) = some result) :
    ∃ (ambient : TypeReading (Russell.UATransport.intervalProduct context)),
      Forms host (.dimension scope) declarations.dimensionExtension family ambient ∧
      ∃ inside : SurfaceAt (.dimension scope) ambient.expected.form,
        Checks host (.dimension scope) declarations.dimensionExtension body ⟨ambient.expected, none⟩ inside ∧
        let change := siteMap (scopedPosition scope position)
        result.inferredMember =
          ⟨ambient.expected.type.reindex change, inside.member.pull change, .pull ambient.expected.form change⟩ := by
  have source := (synthesize_iff host _ _ _ _).mp accepted
  cases source with
  | pathApply principal _ =>
    cases principal with
    | annotate formed checked =>
      cases formed with
      | path typedFamily typedLower typedUpper =>
        rename_i ambient low high compiledPath projected
        have checkedAbs := (check_iff host scope declarations (.pathAbstract body)
          (formedPath ambient.expected.form low high) _).mpr checked
        obtain ⟨inside, boundary, inner, available, agreement, _⟩ :=
          (directAbstraction_check ambient.expected.form low high body _).mp checkedAbs
        have bodyAt := (check_iff host _ _ _ _ _).mp inner
        obtain ⟨target, compiled, observation⟩ :=
          lexical_path_beta typedFamily typedLower typedUpper bodyAt available agreement position
        have same := Option.some.inj (accepted.symm.trans compiled)
        exact ⟨ambient, typedFamily, inside, bodyAt, same.symm ▸ observation⟩

section DependentProduct

variable {head : TypeReading context} {tail : TypeReading head.expected.type.family.total}
variable {domain : LexicalType count scope.dimensionCount} {codomain : LexicalType (count + 1) scope.dimensionCount}
variable {body : LexicalTerm (count + 1) scope.dimensionCount} {operand : LexicalTerm count scope.dimensionCount}
variable {inside : SurfaceAt (.term scope head.expected.type) tail.expected.form}
variable {argument : SurfaceAt scope head.expected.form}

/-- Direct product beta uses the actual checked argument to specialize
the actual checked body. The fibre and formation are those selected
by that argument, with no fresh conversion query at the root. -/
theorem lexical_lambda_beta
    (domainAt : Forms host scope declarations domain head)
    (codomainAt : Forms host (.term scope head.expected.type) (declarations.termExtension head.expected.form) codomain tail)
    (bodyAt : Checks host (.term scope head.expected.type) (declarations.termExtension head.expected.form)
      body ⟨tail.expected, none⟩ inside)
    (argumentAt : Checks host scope declarations operand ⟨head.expected, none⟩ argument) :
    ∃ result : SurfaceReading scope,
      synthesizeWithDeclarations host scope declarations (.apply (.annotate (.pi domain codomain) (.lambda body)) operand) =
        some result ∧ result.inferredMember = ⟨tail.expected.type.reindex argument.member.member,
          inside.member.pull argument.member.member, .pull tail.expected.form argument.member.member⟩ := by
  let goal : TypeReading context := ⟨⟨_, .pi head.expected.form tail.expected.form⟩, none⟩
  have introAt : Checks host scope declarations (.lambda body) goal (ExpectedType.lambdaResult head.expected.form inside) :=
    Checks.lambda (goal := goal) (site := IntroductionSite.direct) rfl bodyAt
  let function := ParameterDecorated.lambda head.expected.form inside.term
  let headReading : SurfaceReading.ProductHead scope :=
    ⟨_, _, head.expected.form, inside.term.read.formation, DependentPiSigma.lambda inside.member, function, rfl⟩
  have inferred : Synthesizes host scope declarations (.apply (.annotate (.pi domain codomain) (.lambda body)) operand)
      (headReading.applyExact argument.term) :=
    .apply (.annotate (.pi domainAt codomainAt) introAt) rfl argumentAt
  refine ⟨_, (synthesize_iff host _ _ _ _).mpr inferred, ?_⟩
  change InferredMember.mk _ (application (DependentPiSigma.lambda inside.member) argument.member)
    (.pull inside.term.read.formation argument.member.member) = _
  rw [inside.formation]
  exact congrArg (fun member => InferredMember.mk _ member (.pull tail.expected.form argument.member.member))
    (section_eq_of_member (pi_beta inside.member argument.member))

end DependentProduct

section DependentPair

variable {head : TypeReading context} {tail : TypeReading head.expected.type.family.total}
variable {domain : LexicalType count scope.dimensionCount} {codomain : LexicalType (count + 1) scope.dimensionCount}
variable {lhs rhs : LexicalTerm count scope.dimensionCount}
variable {left : SurfaceAt scope head.expected.form}
variable {right : SurfaceAt scope (.pull tail.expected.form left.member.member)}

private def sigmaGoal (head : TypeReading context) (tail : TypeReading head.expected.type.family.total) : TypeReading context :=
  ⟨⟨_, .sigma head.expected.form tail.expected.form⟩, none⟩

private theorem annotated_pair_reading
    (domainAt : Forms host scope declarations domain head)
    (codomainAt : Forms host (.term scope head.expected.type) (declarations.termExtension head.expected.form) codomain tail)
    (leftAt : Checks host scope declarations lhs ⟨head.expected, none⟩ left)
    (rightAt : Checks host scope declarations rhs ⟨⟨_, .pull tail.expected.form left.member.member⟩, none⟩ right) :
    Synthesizes host scope declarations (.annotate (.sigma domain codomain) (.pair lhs rhs))
      (SurfaceReading.ofDecorated (.pair tail.expected.form left.term right.term)) := by
  have both : Checks host scope declarations (.pair lhs rhs) (sigmaGoal head tail)
      (ExpectedType.pairResult tail.expected.form left right) :=
    Checks.pair (goal := sigmaGoal head tail) (site := IntroductionSite.direct) rfl leftAt rightAt
  exact .annotate (.sigma domainAt codomainAt) both

/-- The first projection of a directly annotated lexical pair reads
the actual checked left section in its selected formation. -/
theorem lexical_pair_first
    (domainAt : Forms host scope declarations domain head)
    (codomainAt : Forms host (.term scope head.expected.type) (declarations.termExtension head.expected.form) codomain tail)
    (leftAt : Checks host scope declarations lhs ⟨head.expected, none⟩ left)
    (rightAt : Checks host scope declarations rhs ⟨⟨_, .pull tail.expected.form left.member.member⟩, none⟩ right) :
    ∃ result : SurfaceReading scope,
      synthesizeWithDeclarations host scope declarations (.first (.annotate (.sigma domain codomain) (.pair lhs rhs))) =
        some result ∧ result.inferredMember = ⟨head.expected.type, left.member, head.expected.form⟩ := by
  let pair := ParameterDecorated.pair tail.expected.form left.term right.term
  let result := SurfaceReading.ofDecorated (.first left.term.read.formation pair)
  have _checked : Synthesizes host scope declarations (.first (.annotate (.sigma domain codomain) (.pair lhs rhs))) result :=
    .first (annotated_pair_reading domainAt codomainAt leftAt rightAt) rfl
  refine ⟨result, (synthesize_iff host _ _ _ _).mpr _checked, ?_⟩
  change InferredMember.mk _ (sigmaFirst (pairTerm left.member right.member)) left.term.read.formation = _
  rw [left.formation]
  exact congrArg (fun member => InferredMember.mk _ member head.expected.form)
    (section_eq_of_member (sigma_beta_first left.member right.member))

/-- The second projection is compared in the actual fibre over the
selected first component, including the change of dependent index. -/
theorem lexical_pair_second
    (domainAt : Forms host scope declarations domain head)
    (codomainAt : Forms host (.term scope head.expected.type) (declarations.termExtension head.expected.form) codomain tail)
    (leftAt : Checks host scope declarations lhs ⟨head.expected, none⟩ left)
    (rightAt : Checks host scope declarations rhs ⟨⟨_, .pull tail.expected.form left.member.member⟩, none⟩ right) :
    ∃ result : SurfaceReading scope,
      synthesizeWithDeclarations host scope declarations (.second (.annotate (.sigma domain codomain) (.pair lhs rhs))) =
        some result ∧ result.inferredMember = ⟨tail.expected.type.reindex left.member.member,
          right.member, .pull tail.expected.form left.member.member⟩ := by
  let pair := ParameterDecorated.pair tail.expected.form left.term right.term
  let result := SurfaceReading.ofDecorated (.second tail.expected.form pair)
  have _checked : Synthesizes host scope declarations (.second (.annotate (.sigma domain codomain) (.pair lhs rhs))) result :=
    .second (annotated_pair_reading domainAt codomainAt leftAt rightAt) rfl
  exact ⟨result, (synthesize_iff host _ _ _ _).mpr _checked,
    Typed.sigma_beta_second_observation (scope := scope) tail.expected.form left.member right.member⟩

end DependentPair

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
