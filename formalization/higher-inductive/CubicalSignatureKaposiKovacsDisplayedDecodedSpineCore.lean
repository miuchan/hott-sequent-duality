import CubicalSignatureKaposiKovacsDisplayedDecodedSpine
import CubicalSignatureKaposiKovacsDisplayedTermIdentityRecursion

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDecodedSpine

open SignatureIdentityCompiler (Context Binder)
open SignatureBasedJReplay (KernelResult)
open SignatureSurface (Term SectionAt MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead BasedRead memberJ_replay codeJ_replay memberBeta_replay codeBeta_replay)
open SignatureKaposiKovacsDisplayedTermIdentityRecursion
  (CodeRead MemberRead memberReflIdentity nativeMemberRefl nativeMemberRefl_reads)

universe u

noncomputable section

/-- Native small computations return this member through the core
branch of the raw checker. The type code and term are computed, not
read separately from the signature. -/
structure CoreRead (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) where
  code : Map scope.total russellUniverse.{u}
  member : MemberAt code
  checked : RawTerm.elaborate host scope source = some (.core (.member code member))

namespace CoreRead

variable {host : Host.{u}} {scope : Scope.{u}} {source : RawTerm}
  {E : Context.{u}} {erase : Map E scope.total} (native : CoreRead host scope source)

/-- Select exactly the native core member rather than its bound
counterpart, retaining the output of the original lexical checker. -/
def check (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) : Option (CoreRead host scope source) := do
  let selected ← (RawTerm.elaborate host scope source).attach
  match selected with
  | ⟨.core (.member type member), accepted⟩ => some ⟨type, member, accepted⟩
  | _ => none

theorem check_replays : check host scope source = some native := by
  unfold check
  rw [Option.attach_eq_some _ ⟨_, native.checked⟩]
  cases native
  rfl

abbrev type := Term.named native.code

abbrev domain (witness : CodeWitness (erase.thenMap native.code)) :=
  Reading.coreDomain native.type witness native.member

/-- Install the native result and the displayed section obtained by
interpreting the same result at the chosen endpoint predicate. -/
def withDisplay (witness : CodeWitness (erase.thenMap native.code))
    (shown : Map E (native.domain witness).family.total)
    (projects : shown.thenMap (native.domain witness).family.projection = Map.identityMap E) :
    Reading host erase source :=
  Reading.ofCoreSection native.type witness native.member native.checked shown projects

theorem with_display_lexical (witness : CodeWitness (erase.thenMap native.code))
    (shown : Map E (native.domain witness).family.total)
    (projects : shown.thenMap (native.domain witness).family.projection = Map.identityMap E) :
    (native.withDisplay witness shown projects).lexical = .core (.member native.code native.member) := rfl

theorem with_display_member (witness : CodeWitness (erase.thenMap native.code))
    (shown : Map E (native.domain witness).family.total)
    (projects : shown.thenMap (native.domain witness).family.projection = Map.identityMap E) :
    (native.withDisplay witness shown projects).ordinaryMember = native.member := rfl

/-- Read native reflexivity from its two proper subterms. -/
def memberRefl {rawType rawPoint : RawTerm}
    (code : CodeRead host scope rawType) (point : MemberRead code rawPoint) :
    CoreRead host scope (.memberRefl rawType rawPoint) :=
  ⟨(memberReflIdentity code point).code, nativeMemberRefl code point, nativeMemberRefl_reads code point⟩

abbrev jCode {start : SignatureSurface.Synthesized scope.total}
    {motive method endpoint proof : RawTerm} (reading : JRead host scope start motive method endpoint proof) :=
  reading.premises.data.atArguments reading.result.arguments.identity

def jMember {start : SignatureSurface.Synthesized scope.total}
    {motive method endpoint proof : RawTerm} (reading : JRead host scope start motive method endpoint proof) :
    MemberAt (jCode reading) :=
  cast (congrArg SectionAt (SignatureIdentityCompiler.Expr.result_type reading.premises.data reading.result.arguments))
    reading.result.sectionAt

private theorem retag_decoded {A B : Context.{u}} (family : Fibrant.{u+1,u} A) (change : Map B A)
    {target : Fibrant.{u+1,u} B} (agrees : family.reindex change = target)
    (member : SectionAt (family.reindex change)) :
    (cast (congrArg SectionAt agrees) member).term.name.thenMap
        (family.family.realizedMap change (congrArg Fibrant.family agrees)).value =
      member.term.name.thenMap (family.family.reindexFamilyMap change).value := by
  cases agrees
  rfl

/-- The recovered native member still evaluates to the full original
kernel elimination when read in the motive. -/
theorem j_member_evaluates {start : SignatureSurface.Synthesized scope.total}
    {motive method endpoint proof : RawTerm} (reading : JRead host scope start motive method endpoint proof) :
    (jMember reading).term.name.thenMap
      (reading.premises.data.family.family.realizedMap reading.result.arguments.identity
        (congrArg Fibrant.family (SignatureIdentityCompiler.Expr.result_type reading.premises.data reading.result.arguments))).value =
      reading.result.expression.compile.code.execute := by
  refine (retag_decoded reading.premises.data.family reading.result.arguments.identity
    (SignatureIdentityCompiler.Expr.result_type reading.premises.data reading.result.arguments) reading.result.sectionAt).trans ?_
  exact Map.equal_of_apply_eq fun entry => reading.result.section_projects entry

/-- Preserve the original kernel call, including its actual endpoint
and entire proof argument, when exposing a native J result as a member. -/
def memberJ {rawCode rawPoint motive method endpoint proof : RawTerm}
    {code : Term scope.total russellUniverse.{u}} {point : MemberAt code.name}
    (codeAt : RawTerm.code host scope rawCode = some code)
    (pointAt : (RawTerm.elaborate host scope rawPoint).bind (host.atMember code) = some point)
    (reading : JRead host scope (.member code.name point) motive method endpoint proof) :
    CoreRead host scope (.memberJ rawCode rawPoint motive method endpoint proof) :=
  ⟨jCode reading, jMember reading, memberJ_replay codeAt pointAt reading⟩

def codeJ {rawPoint motive method endpoint proof : RawTerm}
    {point : Term scope.total russellUniverse.{u}}
    (pointAt : RawTerm.code host scope rawPoint = some point)
    (reading : JRead host scope (.code point) motive method endpoint proof) :
    CoreRead host scope (.codeJ rawPoint motive method endpoint proof) :=
  ⟨jCode reading, jMember reading, codeJ_replay pointAt reading⟩

private def betaMember {binder : Binder scope.total} {motive method : RawTerm}
    (reading : BasedRead host scope binder motive method) : MemberAt reading.data.betaCode :=
  cast (congrArg SectionAt reading.data.betaCode_decodes.symm)
    ⟨⟨reading.data.computation, SignatureIdentityCompiler.Expr.computation reading.data reading.body reading.converted⟩,
      reading.data.computation_at⟩

/-- The core beta result retains the native propositional path as a
small member, with precisely the kernel-generated beta code. -/
def memberBeta {rawCode rawPoint motive method : RawTerm}
    {code : Term scope.total russellUniverse.{u}} {point : MemberAt code.name}
    (codeAt : RawTerm.code host scope rawCode = some code)
    (pointAt : (RawTerm.elaborate host scope rawPoint).bind (host.atMember code) = some point)
    (reading : BasedRead host scope (.members code.name point.term.name point.atParameter) motive method) :
    CoreRead host scope (.memberBeta rawCode rawPoint motive method) :=
  ⟨reading.data.betaCode, betaMember reading, memberBeta_replay codeAt pointAt reading⟩

def codeBeta {rawPoint motive method : RawTerm} {point : Term scope.total russellUniverse.{u}}
    (pointAt : RawTerm.code host scope rawPoint = some point)
    (reading : BasedRead host scope (.codes point.name) motive method) :
    CoreRead host scope (.codeBeta rawPoint motive method) :=
  ⟨reading.data.betaCode, betaMember reading, codeBeta_replay pointAt reading⟩

end CoreRead

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDecodedSpine
