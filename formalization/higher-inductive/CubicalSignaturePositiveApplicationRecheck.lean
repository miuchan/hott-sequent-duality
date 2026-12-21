import CubicalSignatureLexicalChartReindex

namespace NatCubical.Glue.Sections.SignaturePositiveApplicationRecheck

open SignatureIdentityCompiler (Context)
open SignatureSurface (Host MemberAt Synthesized Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureLargeApplication (Over decodedArgument decodedArgument_at)
open SignatureLexicalChartReindex (BoundChart MemberChart apply_named decodedMap_observe observeMember)

universe m u

noncomputable section

variable {Γ Δ : Context.{u}}

/-- A successful host conversion retains the actual member in the
universal decoded chart. -/
theorem observed_conversion (host : Host.{u}) {first next : Map Γ russellUniverse.{u}}
    {old : MemberAt first} {converted : MemberAt next} (found : host.member old = some converted) :
    observeMember converted = observeMember old := by
  obtain ⟨admitted, same⟩ := (host.member_eq_some old converted).mp found
  rw [same]
  have sameName (code : Map Γ russellUniverse.{u}) (checked : first = code) :
      observeMember (show MemberAt code from checked ▸ old) = observeMember old := by
    cases checked
    rfl
  exact sameName next (host.sound admitted)

/-- The two actual converted arguments project to the same member of
the original historical domain, after changing the parameter. -/
theorem decodedArgument_named (change : Map Δ Γ) {X : Context.{u}} (domain : Term X russellUniverse.{u})
    {prior : Map Γ X} {later : Map Δ X} (parameters : later = change.thenMap prior)
    (old : MemberAt (prior.thenMap domain.name)) (next : MemberAt (later.thenMap domain.name))
    (observed : observeMember next = change.thenMap (observeMember old)) :
    (decodedArgument later domain next).name = change.thenMap (decodedArgument prior domain old).name := by
  apply Map.equal_of_apply_eq
  intro d sample
  apply (Russell.decoded.reindexLift domain.name).ext
  · exact (decodedArgument_at later domain next sample).trans
      ((congrArg (fun map => map.apply sample) parameters).trans
        (decodedArgument_at prior domain old (change.apply sample)).symm)
  · have first : (decodedArgument prior domain old).name.thenMap
        (Russell.decoded.reindexFamilyMap domain.name).value = observeMember old :=
      congrArg old.term.name.thenMap (decodedMap_observe prior domain.name)
    have last : (decodedArgument later domain next).name.thenMap
        (Russell.decoded.reindexFamilyMap domain.name).value = observeMember next :=
      congrArg next.term.name.thenMap (decodedMap_observe later domain.name)
    exact (congrArg (fun read => read.apply sample) last).trans
      ((congrArg (fun read => read.apply sample) observed).trans
        (congrArg (fun read => read.apply (change.apply sample)) first).symm)

section NativeProduct

variable {X : Context.{u}} (domain : Term X russellUniverse.{u})
  (body : TypeForm (Russell.decodeFibrant domain.name).family.total)
  {prior : Map Γ X} {later : Map Δ X}

set_option hygiene false in
local notation "Product" => (TypeForm.inductiveProduct domain body).formed

variable {oldFunction : Term Γ (Product).total} {nextFunction : Term Δ (Product).total}
  {oldWithin : Over (Product).projection prior oldFunction}
  {nextWithin : Over (Product).projection later nextFunction}

set_option hygiene false in
local notation "First" => Value.bound ⟨X, .inductiveProduct domain body, prior⟩ oldFunction oldWithin
set_option hygiene false in
local notation "Later" => Value.bound ⟨X, .inductiveProduct domain body, later⟩ nextFunction nextWithin

variable (change : Map Δ Γ) (linked : BoundChart change (First) (Later))
  (oldHost nextHost : Host.{u})
  {argument : Value Γ} {supplied : Value Δ} {oldResult : Value Γ}
  {argumentCode : Map Γ russellUniverse.{u}} {suppliedCode : Map Δ russellUniverse.{u}}
  {member : MemberAt argumentCode} {suppliedMember : MemberAt suppliedCode}

include linked in
/-- Replay the positive-product kernel at the actual target member
conversion. The same historical dependent body is opened over the
transported argument, and all output names agree at the new base. -/
theorem positiveApply_recheck
    (oldRead : argument.eraseCore = some (.member argumentCode member))
    (nextRead : supplied.eraseCore = some (.member suppliedCode suppliedMember))
    (chart : MemberChart change member suppliedMember)
    (admitted : nextHost.converts suppliedCode (later.thenMap domain.name))
    (found : Value.positiveApply oldHost (First) argument = some oldResult) :
    ∃ nextResult, Value.positiveApply nextHost (Later) supplied = some nextResult ∧
      BoundChart change oldResult nextResult := by
  obtain ⟨readCode, readMember, converted, erases, oldConversion, evaluated⟩ :=
    (Value.positiveApply_product_iff oldHost prior domain body oldFunction oldWithin argument oldResult).mp found
  have original : Synthesized.member readCode readMember = .member argumentCode member :=
    Option.some.inj (erases.symm.trans oldRead)
  cases original
  obtain ⟨nextConverted, nextConversion⟩ := (nextHost.member_exists suppliedMember).mpr admitted
  cases linked with
  | same parameters functionName =>
    let oldArg := decodedArgument prior domain converted
    let nextArg := decodedArgument later domain nextConverted
    let oldFits : Over (Russell.decodeFibrant domain.name).family.projection prior oldArg :=
      decodedArgument_at prior domain converted
    let nextFits : Over (Russell.decodeFibrant domain.name).family.projection later nextArg :=
      decodedArgument_at later domain nextConverted
    let nextResult := Value.applyAt later body nextFunction nextWithin nextArg nextFits
    have observations := (observed_conversion nextHost nextConversion).trans
      (chart.observed.trans (congrArg change.thenMap (observed_conversion oldHost oldConversion).symm))
    have named := decodedArgument_named change domain parameters converted nextConverted observations
    refine ⟨nextResult, ?_, ?_⟩
    · exact (Value.positiveApply_product_iff nextHost later domain body nextFunction nextWithin supplied nextResult).mpr
        ⟨suppliedCode, suppliedMember, nextConverted, nextRead, nextConversion, rfl⟩
    · rw [evaluated]
      exact .same
        (oldAt := SignatureLargeApplication.apply_at prior body.formed oldFunction oldWithin oldArg oldFits)
        (nextAt := SignatureLargeApplication.apply_at later body.formed nextFunction nextWithin nextArg nextFits)
        named (apply_named change body.formed oldFunction nextFunction oldWithin nextWithin oldArg nextArg
          oldFits nextFits functionName named)

section Source

open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "HostAt" => environment.localCompiler.identity
set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter HostAt external
set_option hygiene false in
local notation "Check" => SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier Adapter output

variable {F : Context.{u}} {locals : List (Value F)}
  {function operand : SignatureCompleteTerms.Raw registry} {fn arg : Value F}

/-- The successful child reads expose the exact native application
option, for any constructor output reader used by the elaborator. -/
theorem source_positive_option
    (functionRead : Check F locals function = some fn) (argumentRead : Check F locals operand = some arg) :
    Check F locals (.positiveApply function operand) = Value.positiveApply HostAt fn arg := by
  rw [SignatureCompleteTerms.elaborateWithOutput]
  change ((Check F locals function).bind fun fn =>
    (Check F locals operand).bind fun arg => Value.positiveApply HostAt fn arg) = _
  rw [functionRead, Option.bind_some, argumentRead, Option.bind_some]

variable {oldLocals : List (Value Γ)} {nextLocals : List (Value Δ)}

include linked in
/-- The actual written positive application rechecks at the same
source syntax. The result retains its historical dependent codomain
and the full output chart. -/
theorem positiveApply_source_recheck
    (oldFunctionRead : Check Γ oldLocals function = some (First))
    (nextFunctionRead : Check Δ nextLocals function = some (Later))
    (oldArgumentRead : Check Γ oldLocals operand = some argument)
    (nextArgumentRead : Check Δ nextLocals operand = some supplied)
    (oldMemberRead : argument.eraseCore = some (.member argumentCode member))
    (nextMemberRead : supplied.eraseCore = some (.member suppliedCode suppliedMember))
    (chart : MemberChart change member suppliedMember)
    (admitted : (HostAt).converts suppliedCode (later.thenMap domain.name))
    (found : Check Γ oldLocals (.positiveApply function operand) = some oldResult) :
    ∃ nextResult, Check Δ nextLocals (.positiveApply function operand) = some nextResult ∧
      BoundChart change oldResult nextResult := by
  have oldKernel := (source_positive_option oldFunctionRead oldArgumentRead).symm.trans found
  obtain ⟨nextResult, evaluated, resultChart⟩ := positiveApply_recheck domain body change linked HostAt HostAt
    oldMemberRead nextMemberRead chart admitted oldKernel
  exact ⟨nextResult, (source_positive_option nextFunctionRead nextArgumentRead).trans evaluated, resultChart⟩

end Source

end NativeProduct

end
end NatCubical.Glue.Sections.SignaturePositiveApplicationRecheck
