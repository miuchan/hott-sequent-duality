import CubicalLexicalFormationSubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open FormationCompiler (Comparison Derivation)
open LexicalSubstitution (Geometry)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {scope : Telescope context count}

private def identityAlong (type : Small context) (change : Map context context)
    (equal : Map.identityMap context = change) : Comparison type type change :=
  equal ▸ ⟨FamilyMap.identityFamily type.family.projection, FamilyMap.identityLift type.family.projection,
    FamilyMap.identity_preserves type.kan⟩

private theorem identityAlong_value (type : Small context) (change : Map context context)
    (equal : Map.identityMap context = change) (value : type.family.total.At d) :
    (identityAlong type change equal).map.value.apply value = value := by
  subst change
  rfl

private theorem argument_projection {domain : Small context} (argument : Section domain) :
    Map.identityMap context = argument.member.thenMap domain.family.projection :=
  Map.equal_of_apply_eq fun site => (argument.indexed site).symm

/-- The fibre of the newest variable pulled along an actual argument
is Cartesian over that argument's domain. Factor the identity
comparison through the original binder projection. -/
def newestVariableComparison (scope : Telescope context count) {domain : Small context} (argument : Section domain) :
    Comparison domain (variableType (.term scope domain) 0) argument.member :=
  Comparison.factor domain.family.projection argument.member
    (identityAlong domain _ (argument_projection argument))

theorem newestVariable_compare (scope : Telescope context count) {domain : Small context} (argument : Section domain) :
    Section.Compares (newestVariableComparison scope argument) (variableSection (.term scope domain) 0) argument := by
  intro d site
  let value := argument.member.apply site
  let comparison := newestVariableComparison scope argument
  let original := variableSection (.term scope domain) 0
  apply (domain.family.reindexLift domain.family.projection).ext
  · exact (comparison.map.over value).trans
      ((congrArg argument.member.apply (argument.indexed site)).trans (original.indexed value).symm)
  · let prefixComparison := identityAlong domain _ (argument_projection argument)
    let projection := domain.family.reindexFamilyMap domain.family.projection
    have fromArgument : projection.value.apply (comparison.map.value.apply value) = value := by
      change projection.value.apply ((domain.family.reindexLift domain.family.projection).lift
        (argument.member.apply value.1) (prefixComparison.map.value.apply value) (prefixComparison.map.over value)) = value
      exact ((domain.family.reindexLift domain.family.projection).lift_value _ _ _).trans
        (identityAlong_value domain _ (argument_projection argument) value)
    have fromVariable : projection.value.apply (original.member.apply value) = value :=
      (domain.family.reindexLift domain.family.projection).lift_value value value rfl
    exact fromArgument.trans fromVariable.symm

theorem newestVariable_geometry (scope : Telescope context count) {domain : Small context}
    (argumentCode : LexicalTerm count scope.dimensionCount) (argument : Section domain) :
    convert (newestVariableComparison scope argument).iso argument =
      (Geometry.singleTerm scope argumentCode argument).variableMember 0 :=
  CutFreeJudgement.convert_to_pull _ (newestVariable_compare scope argument)

private theorem convert_then {first second last : Small context}
    (initial : FibrantIso first second) (final : FibrantIso second last) (member : Section first) :
    convert (initial.thenIso final) member = convert final (convert initial member) :=
  section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl)

/-- This is the conversion of the checked argument into the actual
specialized codomain of a newest-variable body. It includes the
source checker's selected conversion at the body. -/
def newestSpecializationIso (scope : Telescope context count) {domain : Small context}
    {range : Small domain.family.total} (argument : Section domain)
    (bodyIso : FibrantIso (variableType (.term scope domain) 0) range) :
    FibrantIso domain (range.reindex argument.member) :=
  (newestVariableComparison scope argument).iso.thenIso (bodyIso.reindex argument.member)

theorem newestSpecialization_member (scope : Telescope context count) {domain : Small context}
    {range : Small domain.family.total} (argument : Section domain)
    (bodyIso : FibrantIso (variableType (.term scope domain) 0) range) :
    convert (newestSpecializationIso scope argument bodyIso) argument =
      (convert bodyIso (variableSection (.term scope domain) 0)).pull argument.member := by
  rw [newestSpecializationIso, convert_then]
  have member := CutFreeJudgement.convert_to_pull _ (newestVariable_compare scope argument)
  rw [member, CutFreeJudgement.convert_pull]

private def convertedAt {target : Small context} (form : Derivation context target)
    (reading : SurfaceReading scope) (iso : FibrantIso reading.type target) : SurfaceAt scope form :=
  ⟨convert iso reading.member, .convert form iso reading.term, rfl⟩

section LexicalNewest

variable {host : LexicalHost} {declarations : VariableDeclarations scope}
variable {domain : LexicalType count scope.dimensionCount} {codomain : LexicalType (count + 1) scope.dimensionCount}
variable {operand : LexicalTerm count scope.dimensionCount} {reading : SurfaceReading scope}
variable {head : TypeReading context} {tail : TypeReading head.expected.type.family.total}

/-- With the selected coercions composed on the actual specialized
formation, the raw newest-variable beta reduct is accepted by the
original lexical checker and reads exactly like the application. -/
theorem lexical_lambda_newest_variable_beta
    (domainAt : Forms host scope declarations domain head)
    (codomainAt : Forms host (.term scope head.expected.type) (declarations.termExtension head.expected.form) codomain tail)
    (operandAt : Synthesizes host scope declarations operand reading)
    (argumentIso : FibrantIso reading.type head.expected.type)
    (argumentQuery : host.conversions.query reading.formation head.expected.form = some argumentIso)
    (bodyIso : FibrantIso (variableType (.term scope head.expected.type) 0) tail.expected.type)
    (bodyQuery : host.conversions.query ((declarations.termExtension head.expected.form).variableForm 0)
      tail.expected.form = some bodyIso)
    (specializedQuery :
      let actual := convert argumentIso reading.member
      host.conversions.query reading.formation (.pull tail.expected.form actual.member) =
        some (argumentIso.thenIso (newestSpecializationIso scope actual bodyIso))) :
    let actual := convert argumentIso reading.member
    let specializedForm := Derivation.pull tail.expected.form (Geometry.singleTerm scope operand actual).map
    let beta := (.variable 0 : LexicalTerm (count + 1) scope.dimensionCount).subst (.singleTerm operand)
    ∃ (application : SurfaceReading scope) (specialized : SurfaceAt scope specializedForm),
      synthesizeWithDeclarations host scope declarations (.apply (.annotate (.pi domain codomain) (.lambda (.variable 0)))
        operand) = some application ∧
      checkWithDeclarations host scope declarations beta ⟨⟨_, specializedForm⟩, none⟩ = some specialized ∧
      application.inferredMember = specialized.term.inferredMember := by
  let argument := convertedAt head.expected.form reading argumentIso
  let bodyVar := (declarations.termExtension head.expected.form).readVariable 0
  let inside := convertedAt tail.expected.form bodyVar bodyIso
  have checkedArgument : Checks host scope declarations operand ⟨head.expected, none⟩ argument :=
    Checks.convert (goal := ⟨head.expected, none⟩) operandAt argumentQuery
  have checkedBody : Checks host (.term scope head.expected.type) (declarations.termExtension head.expected.form)
      (.variable 0) ⟨tail.expected, none⟩ inside :=
    Checks.convert (goal := ⟨tail.expected, none⟩) (.variable _ 0) bodyQuery
  obtain ⟨application, acceptedApplication, exactApplication⟩ :=
    lexical_lambda_beta domainAt codomainAt checkedBody checkedArgument
  let specializedForm := Derivation.pull tail.expected.form (Geometry.singleTerm scope operand argument.member).map
  let specialization := newestSpecializationIso scope argument.member bodyIso
  let specialized := convertedAt specializedForm reading (argumentIso.thenIso specialization)
  let goal : TypeReading context := ⟨⟨_, specializedForm⟩, none⟩
  have rechecked : Checks host scope declarations operand goal specialized :=
    Checks.convert (goal := goal) operandAt specializedQuery
  have sameMember : specialized.member = inside.member.pull argument.member.member := by
    have variableMember := (declarations.termExtension head.expected.form).readVariable_member 0
    change convert (argumentIso.thenIso specialization) reading.member =
      (convert bodyIso bodyVar.member).pull argument.member.member
    rw [convert_then]
    change convert specialization argument.member = (convert bodyIso bodyVar.member).pull argument.member.member
    change bodyVar.member = variableSection (.term scope head.expected.type) 0 at variableMember
    rw [variableMember]
    exact newestSpecialization_member scope argument.member bodyIso
  have readingExact : specialized.term.inferredMember =
      ⟨tail.expected.type.reindex argument.member.member, inside.member.pull argument.member.member, specializedForm⟩ :=
    (congrArg (InferredMember.mk _ specialized.member) specialized.formation).trans
      (congrArg (fun member => InferredMember.mk _ member specializedForm) sameMember)
  refine ⟨application, specialized, acceptedApplication, ?_, exactApplication.trans readingExact.symm⟩
  change checkWithDeclarations host scope declarations operand goal = some specialized
  exact (check_iff host scope declarations operand goal specialized).mpr rechecked

end LexicalNewest

section ConversionReplay

variable {old new : Presheaf.{0}} {source : Telescope old n} {target : Telescope new m}
variable {written : LexicalSubstitution n source.dimensionCount m target.dimensionCount}
variable (geometry : Geometry source target written)

/-- Replay a selected conversion using the two actual Cartesian
comparisons and the pullback of the original selected isomorphism. -/
def reindexCheckingIso {actual expected : Small old} {nextActual nextExpected : Small new}
    (principal : Comparison nextActual actual geometry.map) (goal : Comparison nextExpected expected geometry.map)
    (initial : FibrantIso actual expected) : FibrantIso nextActual nextExpected :=
  (principal.iso.thenIso (initial.reindex geometry.map)).thenIso (CutFreeJudgement.reverseIso goal.iso)

theorem reindexCheckingIso_compares {actual expected : Small old} {nextActual nextExpected : Small new}
    (principal : Comparison nextActual actual geometry.map) (goal : Comparison nextExpected expected geometry.map)
    (initial : FibrantIso actual expected) {original : Section actual} {localMember : Section nextActual}
    (agrees : Section.Compares principal original localMember) :
    Section.Compares goal (convert initial original)
      (convert (reindexCheckingIso geometry principal goal initial) localMember) := by
  unfold reindexCheckingIso
  rw [convert_then, convert_then, CutFreeJudgement.convert_to_pull principal agrees, CutFreeJudgement.convert_pull]
  exact CutFreeJudgement.localize_compares goal (convert initial original)

variable {sourceHost targetHost : LexicalHost}
variable {sourceDecls : VariableDeclarations source} {targetDecls : VariableDeclarations target}
variable {sourceRead : SurfaceReading source} {targetRead : SurfaceReading target}
variable {sourceGoal : TypeReading old} {targetGoal : TypeReading new}

/-- A re-synthesized head can be checked again when the registry
selects the transported conversion at its actual two formations. -/
theorem recheck_substitution_conversion {term : LexicalTerm n source.dimensionCount}
    (initial : Synthesizes sourceHost source sourceDecls term sourceRead)
    (replayed : Synthesizes targetHost target targetDecls (term.subst written) targetRead)
    (principal : Comparison targetRead.type sourceRead.type geometry.map)
    (goal : Comparison targetGoal.expected.type sourceGoal.expected.type geometry.map)
    (agrees : Section.Compares principal sourceRead.member targetRead.member)
    (iso : FibrantIso sourceRead.type sourceGoal.expected.type)
    (oldQuery : sourceHost.conversions.query sourceRead.formation sourceGoal.expected.form = some iso)
    (newQuery : targetHost.conversions.query targetRead.formation targetGoal.expected.form =
      some (reindexCheckingIso geometry principal goal iso)) :
    ∃ (original : SurfaceAt source sourceGoal.expected.form) (result : SurfaceAt target targetGoal.expected.form),
      checkWithDeclarations sourceHost source sourceDecls term sourceGoal = some original ∧
      checkWithDeclarations targetHost target targetDecls (term.subst written) targetGoal = some result ∧
      Section.Compares goal original.member result.member := by
  let original := convertedAt sourceGoal.expected.form sourceRead iso
  let result := convertedAt targetGoal.expected.form targetRead (reindexCheckingIso geometry principal goal iso)
  exact ⟨original, result,
    (check_iff sourceHost _ _ _ _ _).mpr (Checks.convert (goal := sourceGoal) initial oldQuery),
    (check_iff targetHost _ _ _ _ _).mpr (Checks.convert (goal := targetGoal) replayed newQuery),
    reindexCheckingIso_compares geometry principal goal iso agrees⟩

/-- A named primitive keeps its written name under substitution.
The two actual host lookups and the stated Cartesian comparison
suffice for the checking conclusion. -/
theorem recheck_substitution_name (label : Nat)
    (initial : sourceHost.termName source label = some sourceRead)
    (replayed : targetHost.termName target label = some targetRead)
    (principal : Comparison targetRead.type sourceRead.type geometry.map)
    (goal : Comparison targetGoal.expected.type sourceGoal.expected.type geometry.map)
    (agrees : Section.Compares principal sourceRead.member targetRead.member)
    (iso : FibrantIso sourceRead.type sourceGoal.expected.type)
    (oldQuery : sourceHost.conversions.query sourceRead.formation sourceGoal.expected.form = some iso)
    (newQuery : targetHost.conversions.query targetRead.formation targetGoal.expected.form =
      some (reindexCheckingIso geometry principal goal iso)) :
    ∃ (original : SurfaceAt source sourceGoal.expected.form) (result : SurfaceAt target targetGoal.expected.form),
      checkWithDeclarations sourceHost source sourceDecls (.name label) sourceGoal = some original ∧
      checkWithDeclarations targetHost target targetDecls (.name label) targetGoal = some result ∧
      Section.Compares goal original.member result.member :=
  recheck_substitution_conversion geometry (.name initial) (.name replayed) principal goal agrees iso oldQuery newQuery

/-- Ordinary variable replacement uses the literal written image.
The ordinary variable's actual section is recovered from its binder,
and the replacement is checked using its target synthesis evidence. -/
theorem recheck_substitution_variable (index : Fin n)
    (replayed : Synthesizes targetHost target targetDecls (written.variable index) targetRead)
    (principal : Comparison targetRead.type (variableType source index) geometry.map)
    (goal : Comparison targetGoal.expected.type sourceGoal.expected.type geometry.map)
    (agrees : Section.Compares principal (variableSection source index) targetRead.member)
    (iso : FibrantIso (variableType source index) sourceGoal.expected.type)
    (oldQuery : sourceHost.conversions.query (sourceDecls.variableForm index) sourceGoal.expected.form = some iso)
    (newQuery : targetHost.conversions.query targetRead.formation targetGoal.expected.form =
      some (reindexCheckingIso geometry principal goal iso)) :
    ∃ (original : SurfaceAt source sourceGoal.expected.form) (result : SurfaceAt target targetGoal.expected.form),
      checkWithDeclarations sourceHost source sourceDecls (.variable index) sourceGoal = some original ∧
      checkWithDeclarations targetHost target targetDecls (written.variable index) targetGoal = some result ∧
      Section.Compares goal original.member result.member := by
  have exactOriginal : Section.Compares principal (sourceDecls.readVariable index).member targetRead.member := by
    rw [sourceDecls.readVariable_member]
    exact agrees
  exact recheck_substitution_conversion geometry (.variable sourceDecls index) replayed principal goal exactOriginal
    iso oldQuery newQuery

end ConversionReplay

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
