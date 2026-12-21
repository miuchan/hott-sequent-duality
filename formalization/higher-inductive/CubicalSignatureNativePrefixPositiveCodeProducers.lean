import CubicalSignatureNativePrefixCodeMeaningSubstitution
import CubicalSignatureKaposiKovacsDisplayedScopedApplications
import CubicalSignatureNativePrefixComputedJEndpoints

namespace NatCubical.Glue.Sections.SignatureNativePrefixPositiveCodeProducers

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLargeApplication (Over weakenTerm decodedArgument decodedArgument_at)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths readSame)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixCodeMeaningSubstitution (along along_endpoint along_paths earlierEndpoint)
open SignatureNativePrefixTermExpressions (Member Substitution)

universe u

noncomputable section

/-- A producer is an actually checked source at any retained positive
    product ending in the universe. Earlier cuts may already have been made. -/
structure Producer (host : Host.{u}) (scope : Scope.{u}) (written : RawTerm) where
  origin : Context.{u}
  change : Map scope.total origin
  domain : Term origin russellUniverse.{u}
  value : Term scope.total (TypeForm.inductiveProduct domain .universeType).formed.total
  over : Over (TypeForm.inductiveProduct domain .universeType).formed.projection change value
  checked : RawTerm.elaborate host scope written = some (.bound ⟨origin, .inductiveProduct domain .universeType, change⟩ value over)

namespace Producer

variable {host : Host.{u}} {scope : Scope.{u}} {function : RawTerm}
  (producer : Producer host scope function)

private def universeName {A : Context.{u}} : Map (TypeForm.universeType (Γ := A)).formed.total russellUniverse.{u} :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

private theorem readSame_parameter {A : Context.{u}} {old new : Fibrant.{u+1,u} A} (same : old = new)
    {d : Nat} (point : new.family.total.At d) :
    ((readSame same).apply point).1 = point.1 := by
  cases same
  rfl

variable (current : Term scope.total russellUniverse.{u})
  (fits : producer.change.thenMap producer.domain.name = current.name)

private abbrev names := SignatureLexical.decodedMap producer.change producer.domain.name
private abbrev retag := readSame (congrArg Russell.decodeFibrant fits)
private abbrev firstArgument := (retag producer current fits).thenMap (names producer).value
private abbrev prior := (Russell.decodeFibrant current.name).family.projection

private theorem firstOver : Over (Russell.decodeFibrant producer.domain.name).family.projection
    ((prior current).thenMap producer.change) (Term.named (firstArgument producer current fits)) :=
  fun point => ((names producer).over ((retag producer current fits).apply point)).trans
    (congrArg producer.change.apply (readSame_parameter (congrArg Russell.decodeFibrant fits) point))

/-- Evaluate the actual retained function at its generic current argument.
    Its domain originates at the native product's historical declaration. -/
def genericCode : Term (scope.decoded current).total russellUniverse.{u} :=
  (SignatureLargeApplication.apply ((prior current).thenMap producer.change)
    (TypeForm.universeType (Γ := (Russell.decodeFibrant producer.domain.name).family.total)).formed
    (weakenTerm (prior current) producer.value) (fun point => producer.over ((prior current).apply point))
    (Term.named (firstArgument producer current fits)) (firstOver producer current fits)).follow universeName

variable (arg : MemberAt current.name)

private def forOrigin : MemberAt (producer.change.thenMap producer.domain.name) :=
  fits.symm ▸ arg

private theorem cast_codeNames {A : Context.{u}} {first next : Map A russellUniverse.{u}}
    (same : first = next) (member : MemberAt next) :
    (show MemberAt first from same.symm ▸ member).term.name =
      member.term.name.thenMap (readSame (congrArg Russell.decodeFibrant same)) := by
  cases same
  rfl

private theorem forOrigin_names :
    (forOrigin producer current fits arg).term.name = arg.term.name.thenMap (retag producer current fits) :=
  cast_codeNames fits arg

private abbrev selected := decodedArgument producer.change producer.domain (forOrigin producer current fits arg)

private theorem selected_names :
    arg.term.name.thenMap (firstArgument producer current fits) = (selected producer current fits arg).name :=
  congrArg (fun map => map.thenMap (names producer).value) (forOrigin_names producer current fits arg).symm

/-- Exact terminal code returned by the original selected cut. -/
def resultCode : Term scope.total russellUniverse.{u} :=
  (SignatureLargeApplication.apply producer.change
    (TypeForm.universeType (Γ := (Russell.decodeFibrant producer.domain.name).family.total)).formed
    producer.value producer.over (selected producer current fits arg)
    (decodedArgument_at producer.change producer.domain (forOrigin producer current fits arg))).follow universeName

/-- The concrete code cut reads the generic declared chart at exactly the
    supplied member. This is an equality of complete Russell names. -/
theorem specializes :
    (resultCode producer current fits arg).name = arg.term.name.thenMap (genericCode producer current fits).name := by
  apply Map.equal_of_apply_eq
  intro d point
  let moved := arg.term.name.apply point
  have fnEq : producer.value.name.apply point = producer.value.name.apply ((prior current).apply moved) :=
    (congrArg producer.value.name.apply (arg.atParameter point)).symm
  have argEq : (selected producer current fits arg).name.apply point = (firstArgument producer current fits).apply moved :=
    (congrArg (fun map => map.apply point) (selected_names producer current fits arg)).symm
  exact congrArg (universeName (A := (Russell.decodeFibrant producer.domain.name).family.total)).apply
    (DependentProduct.evaluate_eq fnEq argEq
      ((decodedArgument_at producer.change producer.domain (forOrigin producer current fits arg) point).trans
        (producer.over point).symm)
      ((firstOver producer current fits moved).trans (producer.over ((prior current).apply moved)).symm))

private theorem retag_conversion {Γ : Context.{u}} (host : SignatureSurface.Host.{u})
    {original expected requested : Map Γ russellUniverse.{u}} (m : MemberAt original) (picked : MemberAt requested)
    (same : expected = requested) (found : host.member m = some picked) :
    host.member (expected := expected) m = some (same.symm ▸ picked) := by
  cases same
  exact found

variable {writtenArg : RawTerm} {lexical : Value scope.total} {code : Map scope.total russellUniverse.{u}}
  {member : MemberAt code}
  (argRead : RawTerm.elaborate host scope writtenArg = some lexical)
  (observed : lexical.eraseCore = some (.member code member))
  (converted : host.identity.member (expected := current.name) member = some arg)

include argRead observed converted in
/-- Reuse the actual positive kernel cut and its native universe projection. -/
theorem result_checked :
    RawTerm.code host scope (.positiveApply function writtenArg) = some (resultCode producer current fits arg) := by
  let chosen := forOrigin producer current fits arg
  let result := Value.applyAt producer.change .universeType producer.value producer.over
    (decodedArgument producer.change producer.domain chosen) (decodedArgument_at producer.change producer.domain chosen)
  have cut := (Value.positiveApply_product_iff host.identity producer.change producer.domain .universeType
    producer.value producer.over lexical result).mpr
      ⟨code, member, chosen, observed, retag_conversion host.identity member arg fits converted, rfl⟩
  have raw := (RawTerm.positive_apply_iff host scope function writtenArg result).mpr
    ⟨_, lexical, producer.checked, argRead, cut⟩
  change (RawTerm.elaborate host scope (.positiveApply function writtenArg)).bind Host.asCode = _
  rw [raw]
  rfl

end Producer

section Semantic

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {function domain : RawTerm} (producer : Producer host scope function) (read : CodeRead host site domain)

abbrev opened := site.positiveBinder read.code read.index read.agrees

/-- A generic code result that is already interpreted in the genuine
    opened argument site of the producer. This comparison is independent
    of the eventual source argument. -/
structure Body where
  domainFits : producer.change.thenMap producer.domain.name = read.code.name
  written : RawTerm
  meaning : Meaning host (opened read) written
  generic : meaning.code.name = (producer.genericCode read.code domainFits).name

namespace Body

variable {producer read} (body : Body producer read) {written : RawTerm} (argument : Member host site written)
  {arg : MemberAt read.code.name} (picked : host.atMember read.code argument.lexical = some arg)
  (atIndex : ∀ X, argument.index.map X = read.index.map X)

include picked in
private theorem selected_conversion : host.identity.member argument.member = some arg := by
  unfold Host.atMember at picked
  rw [argument.erased] at picked
  exact picked

private theorem cut_names :
    (producer.resultCode read.code body.domainFits arg).name =
      arg.term.name.thenMap body.meaning.code.name :=
  (producer.specializes read.code body.domainFits arg).trans (congrArg arg.term.name.thenMap body.generic.symm)

/-- Interpret the written positive application by evaluating the
    previously interpreted body along the derived native substitution. -/
def apply : Meaning host site (.positiveApply function written) :=
  along body.meaning (Substitution.positive read argument picked atIndex)
    (producer.result_checked read.code body.domainFits arg argument.checked argument.erased
      (selected_conversion argument picked)) (cut_names body)

theorem apply_endpoint :
    (body.apply argument picked atIndex).endpoint =
      earlierEndpoint body.meaning (Substitution.positive read argument picked atIndex) :=
  along_endpoint _ _ (producer.result_checked read.code body.domainFits arg argument.checked argument.erased
    (selected_conversion argument picked)) (cut_names body)

theorem apply_paths (paths : ExactPaths body.meaning.endpoint) :
    ExactPaths (body.apply argument picked atIndex).endpoint :=
  along_paths _ _ (producer.result_checked read.code body.domainFits arg argument.checked argument.erased
    (selected_conversion argument picked)) (cut_names body) paths

end Body
end Semantic

section Scoped

open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureKaposiKovacsDisplayedMixedSpine (Cursor Plan)
open SignatureKaposiKovacsDisplayedMixedSpine.Shape (positiveNext positiveArgument)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedRecursiveArgument (CodeStage Stage Source codePositiveSite)
open SignatureKaposiKovacsDisplayedScopedEvaluation (Reader evaluate readCode readMember readCode_positiveApply)
open SignatureNativePrefixComputedJEndpoints

section CursorSource

variable {host : Host.{u}} {origin scope : Scope.{u}} {P Q R : Context.{u}}
  {erase : Map R scope.total} {over : Map P origin.total}
  {function oldType : RawTerm} {domain : Term origin.total russellUniverse.{u}}
  {checkedDomain : RawTerm.code host origin oldType = some domain}
  {value : ValueOver (.inductiveProduct domain .universeType) over Q}
  {witness : CodeWitness (over.thenMap domain.name)}
  (cursor : Cursor (Plan.positive (read := checkedDomain) witness (.done (positiveNext value witness))) erase function)

/-- Recover a producer from the checked final positive stage of the
    actual evaluator. The entire accumulated raw head is retained. -/
def Producer.ofCursor : Producer host scope function :=
  ⟨origin.total, cursor.change, domain, cursor.term, cursor.atChange, cursor.sourceRead⟩

end CursorSource

section ScopedMeaning

variable {B : Context.{u}} {oldPrefix : Prefix B} {host : Host.{u}} {origin scope : Scope.{u}}
  {site : Site oldPrefix.paths scope} {X : oldPrefix.models.Obj} {P Q : Context.{u}} {over : Map P origin.total}
  {function written oldType typeSource : RawTerm} {domain : Term origin.total russellUniverse.{u}}
  {checkedDomain : RawTerm.code host origin oldType = some domain}
  {value : ValueOver (.inductiveProduct domain .universeType) over Q}
  {witness : CodeWitness (over.thenMap domain.name)}
  (cursor : Cursor (Plan.positive (read := checkedDomain) witness (.done (positiveNext value witness))) (site.chart X) function)
  {read : CodeRead host site typeSource} (body : Body (Producer.ofCursor cursor) read)
  (argument : Member host site written)
  {arg : MemberAt read.code.name} (picked : host.atMember read.code argument.lexical = some arg)
  (atIndex : ∀ Y, argument.index.map Y = read.index.map Y)
  (reader : Reader host (site.chart X)) (depth : Nat)
  (point : Reading host (site.chart X) written) (selected : Source point domain cursor.change)
  (compatible : (codePositiveSite cursor selected).thenMap (Domain.ofValue (positiveArgument value) witness).codeAt =
    point.displayedCode)

/-- The scoped evaluator obtains the concrete code at this actual positive
    stage, with its original selected displayed operand. That code names
    the exact interpreted family from the previously checked generic body. -/
theorem Body.apply_scoped
    (headRead : evaluate depth reader function = some (.stage (.code (CodeStage.ofCursor cursor))))
    (operandRead : readMember depth reader written = some point) :
    let checked := Tail.checked cursor point selected compatible
    readCode depth reader (.positiveApply function written) = some checked ∧
      ((body.apply argument picked atIndex).endpoint.family X) =
        Russell.decodeFibrant ((site.chart X).thenMap checked.code.name) := by
  have stepped :
      (Stage.code (CodeStage.ofCursor cursor)).positive point =
        some (.code (CodeStage.ofCursor (Tail.resultCursor cursor point selected compatible))) :=
    congrArg (fun read => read.map Stage.code)
      (CodeStage.positive_byCode_exact cursor point selected compatible)
  exact ⟨readCode_positiveApply reader depth headRead operandRead stepped rfl,
    (body.apply argument picked atIndex).selected_family (Tail.checked cursor point selected compatible)⟩

end ScopedMeaning
end Scoped
end
end NatCubical.Glue.Sections.SignatureNativePrefixPositiveCodeProducers
