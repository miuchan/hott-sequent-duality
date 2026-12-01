import CubicalLexicalDirectEmptyFormationDecision

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open DependentPaths (endpointSite)

/-- A native name records the exact formation returned by the host.
The ordinary formation rules propagate its certificate. -/
abbrev NamedFormationCertificates (host : Host) (origins : PullOrigins) :=
  ∀ {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count) (label : Nat)
    (expected : ExpectedType context), host.lexical.typeName scope label = some expected →
      EmptyFormationCertificate origins expected.form

structure CertifiedFormation (origins : PullOrigins) (kind : Kind) (context : Presheaf.{0}) where
  reading : kind.Result context
  certificate : EmptyFormationCertificate origins (kind.formed reading).expected.form

namespace CertifiedFormation

variable {origins : PullOrigins} {context : Presheaf.{0}} {kind : Kind}

def pi (head : CertifiedFormation origins kind context)
    (body : CertifiedFormation origins kind (kind.formed head.reading).expected.type.family.total) :
    CertifiedFormation origins kind context :=
  ⟨kind.pi head.reading body.reading, by cases kind <;> exact .pi head.certificate body.certificate⟩

def sigma (head : CertifiedFormation origins kind context)
    (body : CertifiedFormation origins kind (kind.formed head.reading).expected.type.family.total) :
    CertifiedFormation origins kind context :=
  ⟨kind.sigma head.reading body.reading, by cases kind <;> exact .sigma head.certificate body.certificate⟩

def path {scope : Telescope context count}
    (family : CertifiedFormation origins kind (Russell.UATransport.intervalProduct context))
    (lower : SurfaceAt scope (.pull (kind.formed family.reading).expected.form (endpointSite context false)))
    (upper : SurfaceAt scope (.pull (kind.formed family.reading).expected.form (endpointSite context true))) :
    CertifiedFormation origins kind context :=
  ⟨kind.path family.reading lower upper, by cases kind <;> exact .path family.certificate _⟩

def glue {scope : Telescope context count} {guard : Dimension scope.dimensionCount}
    (base : CertifiedFormation origins .formation context)
    (part : CertifiedFormation origins .formation (LexicalGlueSource.exterior scope guard).face.context)
    (reading : LexicalGlueSource.Reading scope guard)
    (baseExact : reading.base = base.reading) (partExact : reading.part = part.reading) :
    CertifiedFormation origins .formation context :=
  ⟨reading.asType, by
    cases reading
    cases baseExact
    cases partExact
    exact .glue base.certificate part.certificate _⟩

end CertifiedFormation

/-- The real formation reader with a certificate accumulated alongside
each accepted result. Only named native formations supply certificates. -/
def inferCertifiedFormation (host : Host) {origins : PullOrigins} (names : NamedFormationCertificates host origins)
    {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count) (declarations : VariableDeclarations scope)
    {kind : Kind} (written : Expr kind count scope.dimensionCount) :
    Option (CertifiedFormation origins kind context) :=
  match written with
  | .name label =>
    match kind with
    | .formation =>
      (host.lexical.typeName scope label).attach.map fun found =>
        ⟨⟨found.val, none⟩, names scope label found.val found.property⟩
    | .code => (host.name scope label).map fun code => ⟨Reading.fromCode code, .universeTerm code⟩
  | .pi domain body => do
    let first ← inferCertifiedFormation host names scope declarations domain
    let formatted := (kind.formed first.reading).expected
    let next ← inferCertifiedFormation host names (.term scope formatted.type)
      (declarations.termExtension formatted.form) body
    return first.pi next
  | .sigma domain body => do
    let first ← inferCertifiedFormation host names scope declarations domain
    let formatted := (kind.formed first.reading).expected
    let next ← inferCertifiedFormation host names (.term scope formatted.type)
      (declarations.termExtension formatted.form) body
    return first.sigma next
  | .path family lower upper => do
    let opened ← inferCertifiedFormation host names scope.dimension declarations.dimensionExtension family
    let form := (kind.formed opened.reading).expected.form
    let low ← Lexical.checkWithDeclarations host.lexical scope declarations lower
      ⟨⟨_, .pull form (endpointSite context false)⟩, none⟩
    let high ← Lexical.checkWithDeclarations host.lexical scope declarations upper
      ⟨⟨_, .pull form (endpointSite context true)⟩, none⟩
    return opened.path low high
  | .observe term label => do
    let read ← Lexical.synthesizeWithDeclarations host.lexical scope declarations term
    let meaning ← host.meaning scope read.type label
    let result := Reading.fromCarrier read.member meaning
    return ⟨result, .universeTerm result.code⟩
  | .quote type => (inferCertifiedFormation host names scope declarations type).map fun result =>
    ⟨Reading.fromFormation result.reading, result.certificate⟩
  | .decode code => (infer host scope declarations code).map fun result =>
    ⟨decoded result, .universeTerm result.code⟩
  | .glue guard base part forward label => do
    let formedBase ← inferCertifiedFormation host names scope declarations base
    let exterior := LexicalGlueSource.exterior scope guard
    let localScope := Telescope.face scope exterior.face
    let localDeclarations := declarations.faceExtension exterior.face
    let formedPart ← inferCertifiedFormation host names localScope localDeclarations part
    let checked ← Lexical.checkWithDeclarations host.lexical localScope localDeclarations forward
      (LexicalGlueSource.forwardGoal exterior formedBase.reading.expected formedPart.reading.expected)
    (host.extension localScope (LexicalGlueSource.forwardMap checked.member) label).map fun extension =>
      CertifiedFormation.glue formedBase formedPart ⟨formedBase.reading, formedPart.reading, checked, extension⟩ rfl rfl
termination_by written.weight
decreasing_by
  all_goals simp_wf
  all_goals try simp only [Telescope.dimensionCount, Expr.weight]
  all_goals omega

private theorem erase_attached {α β γ : Type u} (offer : Option α)
    (certify : {value // offer = some value} → β) (forget : β → γ) (read : α → γ)
    (exact : ∀ offered, forget (certify offered) = read offered.val) :
    (offer.attach.map certify).map forget = offer.map read := by
  cases offer with
  | none => rfl
  | some value => exact congrArg some (exact ⟨value, rfl⟩)

private theorem inferCertifiedFormation_erases_lt (host : Host) {origins : PullOrigins}
    (names : NamedFormationCertificates host origins) (fuel : Nat) :
    ∀ {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count) (declarations : VariableDeclarations scope)
      {kind : Kind} (written : Expr kind count scope.dimensionCount), written.weight < fuel →
      (inferCertifiedFormation host names scope declarations written).map CertifiedFormation.reading =
        infer host scope declarations written := by
  induction fuel with
  | zero => intro _ _ _ _ _ written bound; exact (Nat.not_lt_zero written.weight bound).elim
  | succ fuel prior =>
    intro context count scope declarations kind written bound
    cases written <;> simp only [Expr.weight] at bound
    case name label =>
      cases kind with
      | formation =>
        rw [inferCertifiedFormation, infer]
        exact erase_attached _ _ _ _ (fun _ => rfl)
      | code =>
        simp [inferCertifiedFormation, infer, Option.map_map, Function.comp_def]
    case pi domain body =>
      rw [inferCertifiedFormation, infer, ← prior scope declarations domain (by omega)]
      cases inferCertifiedFormation host names scope declarations domain with
      | none => rfl
      | some before =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        let type := (kind.formed before.reading).expected
        rw [← prior (.term scope type.type) (declarations.termExtension type.form) body (by
          change body.weight < fuel
          omega)]
        cases inferCertifiedFormation host names (.term scope type.type) (declarations.termExtension type.form) body <;> rfl
    case sigma domain body =>
      rw [inferCertifiedFormation, infer, ← prior scope declarations domain (by omega)]
      cases inferCertifiedFormation host names scope declarations domain with
      | none => rfl
      | some before =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        let type := (kind.formed before.reading).expected
        rw [← prior (.term scope type.type) (declarations.termExtension type.form) body (by
          change body.weight < fuel
          omega)]
        cases inferCertifiedFormation host names (.term scope type.type) (declarations.termExtension type.form) body <;> rfl
    case path lower upper family =>
      rw [inferCertifiedFormation, infer, ← prior scope.dimension declarations.dimensionExtension family (by
        change family.weight < fuel
        omega)]
      cases inferCertifiedFormation host names scope.dimension declarations.dimensionExtension family with
      | none => rfl
      | some line => simp [Option.map_bind, Function.comp_def, CertifiedFormation.path]
    case observe term meaning =>
      simp [inferCertifiedFormation, infer, Option.map_bind, Function.comp_def]
    case quote type =>
      rw [inferCertifiedFormation, infer, ← prior scope declarations type (by omega)]
      simp [Option.map_map, Function.comp_def]
    case decode code =>
      simp [inferCertifiedFormation, infer, Option.map_map, Function.comp_def]
    case glue label guard base part forward =>
      rw [inferCertifiedFormation, infer, ← prior scope declarations base (by omega)]
      cases inferCertifiedFormation host names scope declarations base with
      | none => rfl
      | some baseResult =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
        let face := (LexicalGlueSource.exterior scope guard).face
        rw [← prior (.face scope face) (declarations.faceExtension face) part (by
          change part.weight < fuel
          omega)]
        cases inferCertifiedFormation host names (.face scope face) (declarations.faceExtension face) part <;>
          simp [Option.map_bind, Option.map_map, Function.comp_def, CertifiedFormation.glue]

theorem inferCertifiedFormation_erases (host : Host) {origins : PullOrigins}
    (names : NamedFormationCertificates host origins)
    {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count) (declarations : VariableDeclarations scope)
    {kind : Kind} (written : Expr kind count scope.dimensionCount) :
    (inferCertifiedFormation host names scope declarations written).map CertifiedFormation.reading =
      infer host scope declarations written :=
  inferCertifiedFormation_erases_lt host names (written.weight + 1) scope declarations written (Nat.lt_succ_self _)

def certificateOfAcceptedFormation (host : Host) {origins : PullOrigins}
    (names : NamedFormationCertificates host origins)
    {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
    {kind : Kind} (written : Expr kind count scope.dimensionCount) (read : kind.Result context)
    (accepted : infer host scope decls written = some read) :
    EmptyFormationCertificate origins (kind.formed read).expected.form := by
  have exactReader := inferCertifiedFormation_erases host names scope decls written
  cases found : inferCertifiedFormation host names scope decls written with
  | none => simp [found, accepted] at exactReader
  | some value =>
    rw [found, Option.map_some, accepted] at exactReader
    have output := Option.some.inj exactReader
    subst read
    exact value.certificate

/-- For actual formation checks, the only external annotation is the
certificate on each primitive registered formation name. -/
abbrev formationGoalTestFromNames (host : Host) {origins : PullOrigins}
    (names : NamedFormationCertificates host origins)
    {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
    {goal : ExpectedType context} (empty : EmptyCubeContext context)
    (target : EmptyFormationCertificate origins goal.form) : FormationGoalTest host decls goal :=
  formationGoalTestFromCertificates empty target (certificateOfAcceptedFormation host names)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
