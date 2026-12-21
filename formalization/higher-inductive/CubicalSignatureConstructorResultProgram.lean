import CubicalSignatureIdentityCalls

namespace NatCubical.Glue.Sections.SignatureUnifiedSurface.ResultName

open SignatureIdentityCompiler (Context Expr Compilation Program)
open SignatureSurface
open ConstructorIdentityIntegration
open BoundSides (CubeSub)

universe u m

/-- The ordinary context paired with the parameter cube of an actual row. -/
def cubeContext (Γ : Context.{u}) (cube : Nat) : Context.{u} where
  At d := Γ.At d × (representable cube).At d
  restrict value sub := ⟨Γ.restrict value.1 sub, (representable cube).restrict value.2 sub⟩
  identity value := Prod.ext (Γ.identity value.1) ((representable cube).identity value.2)
  compose value first next := Prod.ext (Γ.compose value.1 first next) ((representable cube).compose value.2 first next)
  congruent := by
    intro d e value first next same
    exact Prod.ext (Γ.congruent value.1 same) ((representable cube).congruent value.2 same)

def parameters {Γ : Context.{u}} {cube : Nat} (source : Map Γ (representable cube)) : Map Γ (cubeContext Γ cube) :=
  ⟨fun entry => (entry, source.apply entry), fun entry sub => Prod.ext rfl (source.natural entry sub)⟩

private def cubeProjection (Γ : Context.{u}) (cube : Nat) : Map (cubeContext Γ cube) (representable cube) :=
  ⟨Prod.snd, fun _ _ => rfl⟩

private def memberHead {Γ : Context.{u}} {cube : Nat} {family : Presheaf.{m}}
    (ambient : Fibrant.{0,u} Russell.terminalContext) (interpret : Map family ambient.family.total)
    (value : family.At cube) : Map (cubeContext Γ cube) (MemberInput.memberDisplay (Γ := Γ) ambient).total where
  apply entry := (MemberInput.lifts ambient).lift entry.1
    (interpret.apply ((nameMap value).apply entry.2)) (Unit.ext _ _)
  natural entry sub := by
    let chosen := MemberInput.lifts (Γ := Γ) ambient
    let projection := MemberInput.realized (Γ := Γ) ambient
    let body := (nameMap value).thenMap interpret
    let selected := chosen.lift entry.1 (body.apply entry.2) (Unit.ext _ _)
    apply chosen.ext
    · exact (((MemberInput.memberDisplay ambient).projection.natural selected sub).symm.trans
        (congrArg (fun point => Γ.restrict point sub) (chosen.lift_parameter entry.1 _ _))).trans
        (chosen.lift_parameter (Γ.restrict entry.1 sub) _ _).symm
    · exact ((projection.value.natural selected sub).symm.trans
        (congrArg (fun value => ambient.family.total.restrict value sub) (chosen.lift_value entry.1 _ _))).trans
        ((body.natural entry.2 sub).trans (chosen.lift_value (Γ.restrict entry.1 sub) _ _).symm)

/-- The actual presheaf carrying a synthesized constructor result. -/
def outputContext {Γ : Context.{u}} (value : Synthesized Γ) : Context.{u} := by
  cases value with
  | code => exact russellUniverse.{u}
  | member code _ => exact (Russell.decodeFibrant code).family.total
  | codePath type _ => exact type.family.total

def outputName {Γ : Context.{u}} (value : Synthesized Γ) : Map Γ (outputContext value) := by
  cases value with
  | code term => exact term.name
  | member _ member => exact member.term.name
  | codePath _ proof => exact proof.term.name

variable {Γ : Context.{u}} {family : Presheaf.{m}} {cube : Nat}

def parameterMap : ResultName Γ family cube → Map Γ (representable cube)
  | .code parameter _ => parameter
  | .member parameter _ _ => parameter

/-- Compile the original constructor result as an explicit substitution
    at its actual cube parameters. In the member case the head uses the
    canonical lift into the original decoded family. -/
def expression : (source : ResultName Γ family cube) → (value : family.At cube) → Expr (outputName (source.read value))
  | .code parameter interpret, value =>
    .substitute (.named ((cubeProjection Γ cube).thenMap ((nameMap value).thenMap interpret)))
      (.named (parameters parameter))
  | .member parameter ambient interpret, value =>
    .substitute (.named (memberHead ambient interpret value)) (.named (parameters parameter))

/-- In each result sort the principal cut is retained, with the
    written parameter map as the whole incoming contextual argument. -/
theorem expression_is_cut (source : ResultName Γ family cube) (value : family.At cube) :
    ∃ head : Map (cubeContext Γ cube) (outputContext (source.read value)),
      (source.expression value).compile.code = .cut (.read head) (.read (parameters source.parameterMap)) := by
  cases source with
  | code parameter interpret => exact ⟨_, rfl⟩
  | member parameter ambient interpret => exact ⟨_, rfl⟩

theorem expression_cut_transport (source : ResultName Γ family cube) (value : family.At cube)
    {actual : Synthesized Γ} (same : source.read value = actual) :
    ∃ head : Map (cubeContext Γ cube) (outputContext actual),
      (cast (congrArg (fun result : Synthesized Γ => Expr (outputName result)) same) (source.expression value)).compile.code =
        .cut (.read head) (.read (parameters source.parameterMap)) := by
  cases same
  exact source.expression_is_cut value

theorem execute_exact (source : ResultName Γ family cube) (value : family.At cube) :
    (source.expression value).compile.code.execute = outputName (source.read value) :=
  (source.expression value).compile.exactName

theorem execute_signed (source : ResultName Γ family cube) (value : family.At cube)
    {d e : Nat} (entry : Γ.At d) (sub : CubeSub d e) :
    (outputContext (source.read value)).restrict ((source.expression value).compile.code.execute.apply entry) sub =
      (outputName (source.read value)).apply (Γ.restrict entry sub) := by
  rw [execute_exact]
  exact (outputName (source.read value)).natural entry sub

section Change

variable {Δ : Context.{u}} (change : Map Δ Γ) (parameter : Map Γ (representable cube))
  (value : family.At cube)

theorem execute_code_reindex (interpret : Map family russellUniverse.{u}) :
    ((ResultName.code (change.thenMap parameter) interpret).expression value).compile.code.execute =
      change.thenMap (((ResultName.code parameter interpret).expression value).compile.code.execute) := by
  rw [execute_exact, execute_exact]
  rfl

/-- Projection of the compiled member goes back to the original
    interpreted cube at every point of the parameter context. -/
theorem execute_member_projects (ambient : Fibrant.{0,u} Russell.terminalContext)
    (interpret : Map family ambient.family.total) :
    (((ResultName.member parameter ambient interpret).expression value).compile.code.execute).thenMap
      (MemberInput.realized (Γ := Γ) ambient).value = parameter.thenMap ((nameMap value).thenMap interpret) := by
  rw [execute_exact]
  exact Map.equal_of_apply_eq (MemberInput.memberTerm_reads ambient _)

theorem execute_member_reindex (ambient : Fibrant.{0,u} Russell.terminalContext)
    (interpret : Map family ambient.family.total) :
    (((ResultName.member (change.thenMap parameter) ambient interpret).expression value).compile.code.execute).thenMap
      (MemberInput.realized (Γ := Δ) ambient).value =
      change.thenMap ((((ResultName.member parameter ambient interpret).expression value).compile.code.execute).thenMap
        (MemberInput.realized (Γ := Γ) ambient).value) := by
  rw [execute_member_projects, execute_member_projects]
  rfl

end Change

end NatCubical.Glue.Sections.SignatureUnifiedSurface.ResultName

namespace NatCubical.Glue.Sections.SignatureIdentityCalls.Checked

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ConstructorOperands
open SignatureIdentityCompiler (Context Expr)
open SignatureSurface (Synthesized Term)
open SignatureUnifiedSurface (ResultName)
open ConstructorIdentityIntegration

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {written : signature.lower.Presentation} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y} {cell : written.Identity}
  {Token : Type v} {kernel : Kernel written.domains records Token} {raw : Kernel.Call Token}
  (accepted : Checked registry written records cell kernel raw)
  {Γ : Context.{u}}
  (interpretation : ResultName Γ (Y.carrier (signature.lower.head (written.cell cell)).sort) (written.dimension cell))

private abbrev faceValue (side : Bool) :=
  (Y.carrier (signature.lower.head (written.cell cell)).sort).restrict
    (records.output (accepted.row registry written records cell)) ((written.identity cell).face side)

/-- The face of the constructor proof is the ordinary result read from
    the corresponding signed restriction of the same selected row. -/
theorem endpoint_read (side : Bool) :
    (accepted.decode registry written records cell interpretation).endpoint side =
      interpretation.read (faceValue accepted side) := by
  have face (parameter : Map Γ (representable (written.dimension cell))) :
      (accepted.line registry written records cell parameter).endpoint side =
        parameter.thenMap (nameMap (faceValue accepted side)) :=
    NamedLine.endpoint_from_written _ parameter side (faceValue accepted side)
      ((written.identity cell).name_endpoint (records.output (accepted.row registry written records cell)) side)
  cases interpretation with
  | code parameter interpret =>
    change Synthesized.code (Term.named (((accepted.line registry written records cell parameter).endpoint side).thenMap interpret)) = _
    rw [face parameter]
    rfl
  | member parameter ambient interpret =>
    let endpoint := ((accepted.line registry written records cell parameter).endpoint side).thenMap interpret
    change Synthesized.member (MemberInput.typeCode ambient Γ)
      ⟨Term.named (MemberInput.memberTerm ambient endpoint), MemberInput.memberTerm_at ambient endpoint⟩ = _
    dsimp only [endpoint]
    rw [face parameter]
    rfl

/-- Compile either signed face into the same contextual cut used for an
    ordinary constructor output. The expression is indexed by the actual
    endpoint of the decoded whole constructor proof. -/
def endpointExpression (side : Bool) :
    Expr (ResultName.outputName ((accepted.decode registry written records cell interpretation).endpoint side)) :=
  cast (congrArg (fun value : Synthesized Γ => Expr (ResultName.outputName value))
    (endpoint_read accepted interpretation side).symm) (interpretation.expression (faceValue accepted side))

theorem endpointExpression_is_cut (side : Bool) :
    ∃ head : Map (ResultName.cubeContext Γ (written.dimension cell))
        (ResultName.outputContext ((accepted.decode registry written records cell interpretation).endpoint side)),
      (endpointExpression accepted interpretation side).compile.code =
        .cut (.read head) (.read (ResultName.parameters interpretation.parameterMap)) :=
  interpretation.expression_cut_transport (faceValue accepted side) (endpoint_read accepted interpretation side).symm

end NatCubical.Glue.Sections.SignatureIdentityCalls.Checked
