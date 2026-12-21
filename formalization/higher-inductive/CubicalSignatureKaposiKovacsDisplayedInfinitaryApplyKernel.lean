import CubicalSignatureKaposiKovacsDisplayedCodeWeakening
import CubicalSignatureKaposiKovacsDisplayedDecodedSpine
import CubicalSignatureKaposiKovacsDisplayedDerivedJ
import CubicalSignatureKaposiKovacsDisplayedInfinitaryCodes

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt SectionAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedExternal
  (arguments changeArguments localArgument local_argument local_argument_change retain sourceArgument smallOrdinary smallProduct)
open SignatureKaposiKovacsDisplayedDerivedJ (realizedMember_universal)
open SignatureExternalProducts (Argument ProductHead)

universe u

noncomputable section

section Application

variable {host : Host.{u}} {scope : Scope.{u}} {E : Context.{u}} {erase : Map E scope.total}
  {functionSource : RawTerm} (function : Reading host erase functionSource)
  (domain : Fibrant.{u+1,u} scope.base) (body : Term (scope.underExternal domain).total russellUniverse.{u})
  (witness : CodeWitness (bodyCode erase domain body))
  (formed : (sourceCode domain body).name = function.ordinaryCode)
  (argument : Argument domain)

private def functionMember : MemberAt (sourceCode domain body).name :=
  formed.symm ▸ function.ordinaryMember

/-- The actual selected function in the original native decoded product over the displayed scope. -/
def selectedFunction : Map E (FunctionContext erase domain body) :=
  let value := functionMember function domain body formed
  (SignatureLexical.member erase (sourceCode domain body).name (erase.thenMap value.term.name)
    (fun point => value.atParameter (erase.apply point))).term.name

/-- The actual native result code of the pulled external argument. -/
def cutCode : Term scope.total russellUniverse.{u} :=
  Term.named ((sourceArgument scope domain argument).term.name.thenMap body.name)

private def cutMember : MemberAt (cutCode domain body argument).name :=
  (smallProduct body).apply (functionMember function domain body formed) (sourceArgument scope domain argument)

/-- The result predicate is the original body witness reindexed along the actual argument. -/
def cutWitness : CodeWitness (erase.thenMap (cutCode domain body argument).name) :=
  let previous := witness.reindex (localArgument scope domain erase argument).term.name
  ⟨previous.context, previous.code, previous.predicate, previous.over.trans
    (congrArg (fun map => map.thenMap body.name) (local_argument scope domain erase argument))⟩

private theorem native_cut_checks {token : Nat}
    (external : host.external.term scope.base token = some ⟨domain, argument⟩)
    (shape : host.smallProduct scope.total function.ordinaryCode = some ⟨smallProduct body, formed⟩) :
    RawTerm.elaborate host scope (.infinitaryApply functionSource token) =
      some (.core (.member (cutCode domain body argument).name (cutMember function domain body formed argument))) := by
  apply RawTerm.infinitary_apply_of_current host scope function.checked
  apply (host.smallApply_iff scope function.lexical token _).mpr
  exact ⟨domain, argument, function.ordinaryCode, function.ordinaryMember, ⟨smallProduct body, formed⟩,
    rfl, external, function.erases, shape, rfl⟩

private theorem cast_section_name {X : Context.{u}} {A B : Fibrant.{u+1,u} X} (same : A = B)
    (selected : SectionAt A) :
    selected.term.name.thenMap (show Map A.family.total B.family.total from by cases same; exact Map.identityMap _) =
      (cast (congrArg SectionAt same) selected).term.name := by
  cases same
  exact Map.equal_of_apply_eq fun _ => rfl

private theorem native_transport (selected : MemberAt (sourceCode domain body).name) :
    selected.term.name.thenMap (smallOrdinary body) =
      (cast (congrArg SectionAt (smallProduct body).form_decodes) selected).term.name.thenMap
          (SmallDisplayedProducts.encodeMap (smallProduct body).domain.family (smallProduct body).codomain.family) := by
  exact congrArg (fun map => map.thenMap (SmallDisplayedProducts.encodeMap
    (smallProduct body).domain.family (smallProduct body).codomain.family))
    (cast_section_name (smallProduct body).form_decodes selected)

private theorem selectedFunction_native :
    (selectedFunction function domain body formed).thenMap
      (SignatureLexical.decodedMap erase (sourceCode domain body).name).value =
      erase.thenMap (functionMember function domain body formed).term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  exact SignatureLexical.member_reads erase (sourceCode domain body).name
    (erase.thenMap (functionMember function domain body formed).term.name)
    (fun point => (functionMember function domain body formed).atParameter (erase.apply point)) point

private theorem selectedFunction_parameter :
    (selectedFunction function domain body formed).thenMap (functionParameter erase domain body) = Map.identityMap E := by
  let actual := functionMember function domain body formed
  exact Map.equal_of_apply_eq (SignatureLexical.member erase (sourceCode domain body).name
    (erase.thenMap actual.term.name) (fun point => actual.atParameter (erase.apply point))).atParameter

private abbrev appliedSite :=
  (selectedFunction function domain body formed).thenMap (applicationBase erase domain body argument)

private noncomputable def bodyCoordinate : Map (BodyContext erase domain body)
    (Russell.decodeFibrant body.name).family.total :=
  (Russell.decodeFibrant body.name).family.projection.pullbackForget
    (retain scope domain (sourceParameter erase domain body)).value

private noncomputable def appliedParameter : Map E (arguments scope domain erase).family.total :=
  (appliedSite function domain body formed argument).thenMap
    (((Russell.decodeFibrant body.name).family.projection.pullbackProjection
      (retain scope domain (sourceParameter erase domain body)).value).thenMap
      (changeArguments scope domain erase (functionParameter erase domain body)))

private theorem applied_parameter_exact : appliedParameter function domain body formed argument =
    (localArgument scope domain erase argument).term.name := by
  change (selectedFunction function domain body formed).thenMap
      (((localArgument scope domain (sourceParameter erase domain body) argument).term.name).thenMap
        (changeArguments scope domain erase (functionParameter erase domain body))) = _
  rw [local_argument_change]
  exact congrArg (fun map => map.thenMap (localArgument scope domain erase argument).term.name)
    (selectedFunction_parameter function domain body formed)

private theorem body_value_exact :
    (appliedSite function domain body formed argument).thenMap (bodyCoordinate (erase := erase) domain body) =
      erase.thenMap ((sourceArgument scope domain argument).term.name.thenMap
        ((smallProduct body).openBody (functionMember function domain body formed))) := by
  apply Map.equal_of_apply_eq
  intro d point
  let native := functionMember function domain body formed
  let atFunction := (selectedFunction function domain body formed).apply point
  let nativeArgument := (sourceArgument scope domain argument).term.name.apply (erase.apply point)
  have nativeAt : (sourceParameter erase domain body).apply atFunction = erase.apply point :=
    congrArg erase.apply (congrArg (fun map => map.apply point) (selectedFunction_parameter function domain body formed))
  have actualArgument : (retain scope domain (sourceParameter erase domain body)).value.apply
        ((localArgument scope domain (sourceParameter erase domain body) argument).term.name.apply atFunction) = nativeArgument :=
    (congrArg (fun map => map.apply atFunction) (local_argument scope domain (sourceParameter erase domain body) argument)).trans
      (congrArg (sourceArgument scope domain argument).term.name.apply nativeAt)
  have actualFunction : (smallOrdinary body).apply
        ((SignatureLexical.decodedMap erase (sourceCode domain body).name).value.apply atFunction) =
      (SmallDisplayedProducts.encodeMap (smallProduct body).domain.family (smallProduct body).codomain.family).apply
        ((cast (congrArg SectionAt (smallProduct body).form_decodes) native).term.name.apply (erase.apply point)) :=
    (congrArg (smallOrdinary body).apply (congrArg (fun map => map.apply point)
      (selectedFunction_native function domain body formed))).trans
      (congrArg (fun map => map.apply (erase.apply point)) (native_transport domain body native))
  let represented : SectionAt (SmallDisplayedProducts.fibrant (smallProduct body).domain (smallProduct body).codomain) :=
    cast (congrArg SectionAt (smallProduct body).form_decodes) native
  have atArgument : ((smallProduct body).domain.family.projection).apply nativeArgument = erase.apply point :=
    (sourceArgument scope domain argument).over (erase.apply point)
  have localFunction := actualFunction.trans
    (congrArg (represented.term.name.thenMap
      (SmallDisplayedProducts.encodeMap (smallProduct body).domain.family (smallProduct body).codomain.family)).apply atArgument.symm)
  let ordinaryProduct := smallProduct (domain := domain) body
  let actualValue := (retain scope domain (sourceParameter erase domain body)).value.apply
    ((localArgument scope domain (sourceParameter erase domain body) argument).term.name.apply atFunction)
  let pickedFunction := (smallOrdinary body).apply
    ((SignatureLexical.decodedMap erase (sourceCode domain body).name).value.apply atFunction)
  let encodedMember := represented.term.name.thenMap
    (SmallDisplayedProducts.encodeMap ordinaryProduct.domain.family ordinaryProduct.codomain.family)
  have fitsNative : ordinaryProduct.domain.family.projection.apply nativeArgument =
      (encodedMember.apply (ordinaryProduct.domain.family.projection.apply nativeArgument)).1 :=
    (represented.atParameter (ordinaryProduct.domain.family.projection.apply nativeArgument)).symm
  have fitsActual : ordinaryProduct.domain.family.projection.apply actualValue = pickedFunction.1 :=
    (congrArg ordinaryProduct.domain.family.projection.apply actualArgument).trans
      (fitsNative.trans (congrArg Sigma.fst localFunction).symm)
  have result := DependentProduct.evaluate_eq localFunction actualArgument fitsActual fitsNative
  change DependentProduct.evaluate pickedFunction actualValue fitsActual = _
  change _ = DependentProduct.evaluate (encodedMember.apply (ordinaryProduct.domain.family.projection.apply nativeArgument)) nativeArgument fitsNative
  exact result

private theorem universal_value_exact :
    ((appliedSite function domain body formed argument).thenMap (bodyCoordinate (erase := erase) domain body)).thenMap
      (Russell.decoded.reindexFamilyMap body.name).value =
    (Reading.coreDomain (cutCode domain body argument) (cutWitness domain body witness argument)
      (cutMember function domain body formed argument)).universal := by
  let product := smallProduct (domain := domain) body
  let actual := functionMember function domain body formed
  let external := sourceArgument scope domain argument
  let finalCode := cutCode domain body argument
  let finalMember := cutMember function domain body formed argument
  let readBody := (SignatureLexical.decodedMap external.term.name body.name).value
  let readFinal := (Russell.decoded.reindexFamilyMap finalCode.name).value
  have readsCut : finalMember.term.name.thenMap readBody = external.term.name.thenMap (product.openBody actual) := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (product.apply_reads actual external point).trans
      (congrArg (fun map => map.apply point) (product.cut_executes actual external))
  calc
    _ = (erase.thenMap (finalMember.term.name.thenMap readBody)).thenMap
            (Russell.decoded.reindexFamilyMap body.name).value :=
          congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap body.name).value)
            ((body_value_exact function domain body formed argument).trans (congrArg erase.thenMap readsCut.symm))
    _ = (erase.thenMap finalMember.term.name).thenMap readFinal :=
          congrArg (erase.thenMap finalMember.term.name).thenMap (realizedMember_universal external.term.name body.name)
    _ = _ :=
          (congrArg (erase.thenMap finalMember.term.name).thenMap (realizedMember_universal (Map.identityMap scope.total) finalCode.name)).symm

private theorem apply_code_congr {X Y : Context.{u}} {native : Map X russellUniverse.{u}} (chosen : CodeWitness native)
    {first next : Map Y X} {before after : Map Y Russell.decoded.{u}.total}
    (sameParameter : first = next) (sameValue : before = after)
    (old : before.thenMap Russell.decoded.projection = first.thenMap native)
    (new : after.thenMap Russell.decoded.projection = next.thenMap native) :
    chosen.apply first before old = chosen.apply next after new := by
  cases sameParameter
  cases sameValue
  rfl

/-- The computed displayed application reads the body predicate at the exact native small cut. -/
theorem canonicalApplication_code :
    applicationCode erase domain body witness (selectedFunction function domain body formed) argument =
      (Reading.coreDomain (cutCode domain body argument) (cutWitness domain body witness argument)
        (cutMember function domain body formed argument)).codeAt := by
  let native := Reading.coreDomain (cutCode domain body argument) (cutWitness domain body witness argument)
    (cutMember function domain body formed argument)
  let atArgument := (localArgument scope domain erase argument).term.name
  have expected : native.universal.thenMap Russell.decoded.projection = atArgument.thenMap (bodyCode erase domain body) :=
    native.universal_over.trans (congrArg (fun map => map.thenMap body.name) (local_argument scope domain erase argument)).symm
  refine (application_code_reads erase domain body witness (selectedFunction function domain body formed) argument).trans ?_
  exact (apply_code_congr witness (applied_parameter_exact function domain body formed argument)
    (universal_value_exact function domain body witness formed argument) _ expected).trans
    (Map.equal_of_apply_eq fun _ => rfl)

/-- The function's selected displayed code agrees with the canonical product at its actual native value. -/
abbrev functionDisplayMatches : Prop :=
  function.displayedCode = productPredicateAt erase domain body witness (selectedFunction function domain body formed)

/-- Evaluate a canonically displayed small product through the exact native rule (7), using the
    selected ordinary and displayed function arguments and retaining the actual recursive body witness. -/
def applyCanonical {token : Nat}
    (external : host.external.term scope.base token = some ⟨domain, argument⟩)
    (shape : host.smallProduct scope.total function.ordinaryCode = some ⟨smallProduct body, formed⟩)
    (displayed : functionDisplayMatches function domain body witness formed) :
    Reading host erase (.infinitaryApply functionSource token) :=
  let given : MemberAt (productPredicateAt erase domain body witness (selectedFunction function domain body formed)) :=
    displayed ▸ function.displayedMember
  let selected := apply erase domain body witness (selectedFunction function domain body formed) given argument
  let checked : MemberAt ((Reading.coreDomain (cutCode domain body argument) (cutWitness domain body witness argument)
      (cutMember function domain body formed argument)).codeAt) := canonicalApplication_code function domain body witness formed argument ▸ selected
  Reading.ofCoreSection (cutCode domain body argument) (cutWitness domain body witness argument)
    (cutMember function domain body formed argument) (native_cut_checks function domain body formed argument external shape)
    checked.term.name (Map.equal_of_apply_eq checked.atParameter)

end Application

section Dispatch

open SignatureKaposiKovacsDisplayedCodeWeakening (shift shift_compose)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities)
open SignatureKaposiKovacsDisplayedCompilationTrace (FieldSuffix)

/-- A written small product supplies the external type token and the actual raw body to recheck. -/
structure ProductSource where
  domainToken : Nat
  body : RawTerm

def ProductSource.ofFieldSuffix {host : Host.{u}} {other : OtherCodes host} {identities : CodeIdentities host}
    {last : Scope.{u}} {P : Context.{u}} {over : Map P last.total}
    (reference : FieldSuffix other identities last P over) (opened : Nat) : Option ProductSource :=
  match reference.field.written with
  | .decode (.infinitaryProduct token body) => some ⟨token, shift (reference.rest.length + 1 + opened) 0 body⟩
  | _ => none

/-- The declaration itself and its actual suffix determine the candidate source. -/
theorem ProductSource.ofFieldSuffix_replays {host : Host.{u}} {other : OtherCodes host} {identities : CodeIdentities host}
    {last : Scope.{u}} {P : Context.{u}} {over : Map P last.total}
    (reference : FieldSuffix other identities last P over) (opened : Nat) {token : Nat} {body : RawTerm}
    (written : reference.field.written = .decode (.infinitaryProduct token body)) :
    ofFieldSuffix reference opened = some ⟨token, shift (reference.rest.length + 1 + opened) 0 body⟩ := by
  unfold ofFieldSuffix
  rw [written]

/-- Shift the raw body through additional signature binders. The external token keeps its spelling. -/
def ProductSource.weaken (source : ProductSource) (amount : Nat) : ProductSource :=
  ⟨source.domainToken, shift amount 0 source.body⟩

theorem ProductSource.ofFieldSuffix_weaken {host : Host.{u}} {other : OtherCodes host} {identities : CodeIdentities host}
    {last : Scope.{u}} {P : Context.{u}} {over : Map P last.total}
    (reference : FieldSuffix other identities last P over) (opened amount : Nat) :
    (ofFieldSuffix reference opened).map (fun source => source.weaken amount) = ofFieldSuffix reference (opened + amount) := by
  unfold ofFieldSuffix
  cases reference.field.written with
  | decode code =>
    cases code <;> try rfl
    simp only [Option.map_some, weaken, shift_compose, Nat.add_assoc]
  | _ => rfl

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}

private structure ArgumentRead (domain : Fibrant.{u+1,u} scope.base) (token : Nat) where
  value : Argument domain
  checked : host.external.term scope.base token = some ⟨domain, value⟩

private def readArgument (domain : Fibrant.{u+1,u} scope.base) (token : Nat) : Option (ArgumentRead (host := host) domain token) := by
  classical
  exact do
    let found ← (host.external.term scope.base token).attach
    if same : found.val.1 = domain then
      let chosen : Argument domain := same ▸ found.val.2
      have equal : found.val = ⟨domain, chosen⟩ := by
        cases same
        rfl
      some ⟨chosen, found.property.trans (congrArg some equal)⟩
    else none

private theorem readArgument_replays (domain : Fibrant.{u+1,u} scope.base) (token : Nat)
    (value : Argument domain) (checked : host.external.term scope.base token = some ⟨domain, value⟩) :
    readArgument (host := host) domain token = some ⟨value, checked⟩ := by
  unfold readArgument
  rw [Option.attach_eq_some _ ⟨⟨domain, value⟩, checked⟩]
  simp

/-- A checked body supplied in the scope of the actual external type. -/
abbrev HistoricalBodyReader (host : Host.{u}) {scope : Scope.{u}} {P : Context.{u}} (over : Map P scope.total) :=
  (domain : Fibrant.{u+1,u} scope.base) → (body : RawTerm) →
    Option (CheckedCode host (scope := scope.underExternal domain) (retain scope domain over).value body)

variable (readBody : HistoricalBodyReader host over)
  {functionSource : RawTerm} (function : Reading host (current := scope) (E := P) over functionSource)

/-- Recheck the product body in its actual current external scope, then compare the written
    formation with the host's selected head and the function's actual displayed code. -/
def readCanonicalInfinitaryApplyFrom (product : ProductSource) (token : Nat) :
    Option (Reading host over (.infinitaryApply functionSource token)) := by
  classical
  exact (host.external.type scope.base product.domainToken).attach.bind fun external =>
    let domain := external.val
    (readBody domain product.body).bind fun body =>
      let constructed := compile over external.property body
      if formed : constructed.code.name = function.ordinaryCode then
        if selected : host.smallProduct scope.total function.ordinaryCode = some ⟨smallProduct (scope := scope) (domain := domain) body.code, formed⟩ then
          (readArgument (host := host) domain token).bind fun argument =>
            if shown : functionDisplayMatches function domain body.code body.witness formed then
              some (applyCanonical function domain body.code body.witness formed argument.value argument.checked selected shown)
            else none
        else none
      else none

theorem readCanonicalInfinitaryApplyFrom_noHead (product : ProductSource) (token : Nat)
    (missing : host.smallProduct scope.total function.ordinaryCode = none) :
    readCanonicalInfinitaryApplyFrom readBody function product token = none := by
  unfold readCanonicalInfinitaryApplyFrom
  cases (host.external.type scope.base product.domainToken).attach with
  | none => rfl
  | some external =>
    cases found : readBody external.val product.body with
    | none =>
      simp [found]
    | some body =>
      simp [missing]

/-- A checked external body and the two exact rechecks recover the displayed application. -/
theorem readCanonicalInfinitaryApplyFrom_replays (product : ProductSource) (token : Nat)
    {domain : Fibrant.{u+1,u} scope.base} (external : host.external.type scope.base product.domainToken = some domain)
    {body : CheckedCode host (scope := scope.underExternal domain) (retain scope domain over).value product.body}
    (bodyRead : readBody domain product.body = some body)
    (formed : (sourceCode (scope := scope) domain body.code).name = function.ordinaryCode)
    (selected : host.smallProduct scope.total function.ordinaryCode = some ⟨smallProduct (scope := scope) (domain := domain) body.code, formed⟩)
    (argument : Argument domain) (argumentRead : host.external.term scope.base token = some ⟨domain, argument⟩)
    (shown : functionDisplayMatches (scope := scope) (E := P) (erase := over) function domain body.code body.witness formed) :
    readCanonicalInfinitaryApplyFrom readBody function product token =
      some (applyCanonical (scope := scope) (E := P) (erase := over) function domain body.code body.witness formed argument (token := token) argumentRead selected shown) := by
  unfold readCanonicalInfinitaryApplyFrom
  rw [Option.attach_eq_some _ ⟨domain, external⟩]
  simp only [Option.bind_some, bodyRead]
  have exactForm : (compile over external body).code.name = function.ordinaryCode := formed
  rw (config := { transparency := .default }) [dite_eq_left exactForm, dite_eq_left selected,
    readArgument_replays domain token argument argumentRead]
  simp only [Option.bind_some, dite_eq_left shown]

end Dispatch

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes
