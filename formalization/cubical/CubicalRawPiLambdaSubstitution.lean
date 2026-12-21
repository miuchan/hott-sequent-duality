import CubicalRawSigmaEtaRegistry

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.PiLambdaSubstitution

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open MixedSubstitution (Code TermField)

variable {context next : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
variable {baseRegistry registry : Conversions}

private abbrev rebuilt (head : Derivation context domain) (change : Map next context) := head.rebuild change

/-- Extend the original written substitution with the actual dependent component in
the rebuilt binder. The prefix is the original code composed with the new projection. -/
def binderCode (head : Derivation context domain) {change : Map next context} (written : Code next scope change) :
    Code (rebuilt head change).value.family.total (.term scope domain) (rebuilt head change).comparison.map.value :=
  let localDomain := rebuilt head change
  let earlier := written.precompose localDomain.value.family.projection
  let entry : TermField domain (localDomain.value.family.projection.thenMap change) :=
    ⟨localDomain.comparison.map.value, localDomain.comparison.map.over⟩
  .term earlier entry

/-- Push the cut under the genuine written abstraction using its rebuilt domain. -/
def pushed (head : Derivation context domain) (target : Telescope next targetCount) {change : Map next context}
    (written : Code next scope change) (body : Raw (.term scope domain)) : Raw target :=
  .lambda (rebuilt head change).tree (.substitute (.term target (rebuilt head change).value) (binderCode head written) body)

def bodyReading (head : Derivation context domain) (target : Telescope next targetCount) {change : Map next context}
    (written : Code next scope change) (body : Typed (.term scope domain)) : Typed (.term target (rebuilt head change).value) :=
  Typed.substitute (.term target (rebuilt head change).value) (binderCode head written) body

def result (head : Derivation context domain) (target : Telescope next targetCount) {change : Map next context}
    (written : Code next scope change) (body : Typed (.term scope domain)) : Typed target :=
  Typed.lambda (rebuilt head change).tree (bodyReading head target written body)

/-- Inverting the original written λ check recovers its actual synthesized body. -/
theorem of_elaboration (head : Derivation context domain) {body : Raw (.term scope domain)} {value : Typed scope}
    (accepted : Elaborates baseRegistry (.lambda head body) value) :
    ∃ checked, Elaborates baseRegistry body checked ∧ Typed.lambda head checked = value := by
  cases accepted with
  | lambda _ read => exact ⟨_, read, rfl⟩

/-- The pushed body and the new λ check with the original registry, including its
actual synthesized codomain under the rebuilt binder. -/
theorem recheck_pushed (head : Derivation context domain) {body : Raw (.term scope domain)}
    {checked : Typed (.term scope domain)} (accepted : Elaborates registry body checked)
    (target : Telescope next targetCount) {change : Map next context} (written : Code next scope change) :
    Elaborates registry (pushed head target written body) (result head target written checked) :=
  .lambda (rebuilt head change).tree (.substitute (.term target (rebuilt head change).value) (binderCode head written) accepted)

/-- The operational checker replays a successful whole λ check under the pushed cut
using the same registry. Its body reading is recovered by inversion. -/
theorem infer_pushed (head : Derivation context domain) {body : Raw (.term scope domain)} {original : Typed scope}
    (accepted : (Raw.lambda head body).infer registry = some original) (target : Telescope next targetCount)
    {change : Map next context} (written : Code next scope change) :
    ∃ checked : Typed (.term scope domain), Typed.lambda head checked = original ∧
      (pushed head target written body).infer registry = some (result head target written checked) := by
  obtain ⟨checked, bodyRead, same⟩ := of_elaboration head (Raw.infer_sound accepted)
  exact ⟨checked, same, (Raw.infer_iff _ _ _).mpr (recheck_pushed head bodyRead target written)⟩

abbrev localFormation (head : Derivation context domain) (body : Typed (.term scope domain)) (change : Map next context) :=
  Derivation.pi (rebuilt head change).tree
    (.pull body.checked.derivation.formation (rebuilt head change).comparison.map.value)

def comparison (head : Derivation context domain) (body : Typed (.term scope domain)) (change : Map next context) :=
  let localDomain := rebuilt head change
  localDomain.comparison.pi (Comparison.canonical body.type localDomain.comparison.map.value)

/-- The actual moved abstraction compares at every argument of the reconstructed domain. -/
theorem comparison_reads (head : Derivation context domain) (body : Typed (.term scope domain))
    (target : Telescope next targetCount) {change : Map next context} (written : Code next scope change) :
    Section.Compares (comparison head body change) (Typed.lambda head body).checked.member
      (result head target written body).checked.member := by
  let domainComparison := (rebuilt head change).comparison
  let bodyComparison := Comparison.canonical body.type domainComparison.map.value
  intro d site
  exact pi_substitute_lambda domainComparison bodyComparison body.checked.member (bodyReading head target written body).checked.member
    (Section.recover_compares bodyComparison body.checked.member) site

/-- The only additional lookup aligns the pushed result to the literal outer-cut Π formation. -/
def restoration (head : Derivation context domain) (body : Typed (.term scope domain)) (change : Map next context) :
    ConversionRequirement :=
  ⟨⟨next, _, (Typed.lambda head body).type.reindex change, localFormation head body change,
    .pull (Typed.lambda head body).checked.derivation.formation change⟩, (comparison head body change).iso⟩

theorem recheck_routes (head : Derivation context domain) {body : Raw (.term scope domain)}
    {checked : Typed (.term scope domain)} (accepted : Elaborates registry body checked)
    (target : Telescope next targetCount) {change : Map next context} (written : Code next scope change)
    (offer : registry.readKey (restoration head checked change).key = some (restoration head checked change).answer) :
    ∃ outside inside,
      Elaborates registry (.substitute target written (.lambda head body)) outside ∧
      Elaborates registry (.ascribe (.pull (Typed.lambda head checked).checked.derivation.formation change)
        (pushed head target written body)) inside ∧ outside.inferredMember = inside.inferredMember := by
  let original := Typed.lambda head checked
  let moved := result head target written checked
  let form := Derivation.pull original.checked.derivation.formation change
  let iso := (comparison head checked change).iso
  let selected : TypedAt target (original.type.reindex change) :=
    ⟨convert iso moved.checked.member, .convert form iso moved.checked.derivation⟩
  have restored : moved.coerceTo registry form = some selected :=
    (moved.coerceTo_exact registry form selected).mpr ⟨iso, offer, rfl⟩
  refine ⟨_, _, .substitute target written (.lambda head accepted),
    .ascribe form (recheck_pushed head accepted target written) restored, ?_⟩
  exact congrArg (fun value => InferredMember.mk _ value form)
    (CutFreeJudgement.convert_to_pull (comparison head checked change) (comparison_reads head checked target written)).symm

/-- Install the literal restoration offer while retaining all successful old lookups,
then run the actual checker on both written substitution routes. -/
theorem install_replay (head : Derivation context domain) {body : Raw (.term scope domain)}
    {checked : Typed (.term scope domain)} (accepted : Elaborates baseRegistry body checked)
    (target : Telescope next targetCount) {change : Map next context} (written : Code next scope change)
    (prior : ConversionRequirement.OldAnswersAgree (fun _ : Unit => restoration head checked change) baseRegistry) :
    let registry := ConversionRequirement.install (fun _ : Unit => restoration head checked change) baseRegistry
    ∃ outside inside, (.substitute target written (.lambda head body) : Raw target).infer registry = some outside ∧
      (Raw.ascribe (.pull (Typed.lambda head checked).checked.derivation.formation change)
        (pushed head target written body)).infer registry = some inside ∧ outside.inferredMember = inside.inferredMember := by
  have coherent := ConversionRequirement.singleton_coherent (restoration head checked change)
  have keeps := ConversionRequirement.install_extends_of_agree _ baseRegistry coherent prior
  have offers := ConversionRequirement.install_satisfies _ baseRegistry coherent
  obtain ⟨outside, inside, outerRead, innerRead, same⟩ :=
    recheck_routes head (accepted.extendConversionRegistry keeps) target written (offers ())
  exact ⟨outside, inside, (Raw.infer_iff _ _ _).mpr outerRead, (Raw.infer_iff _ _ _).mpr innerRead, same⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.PiLambdaSubstitution
