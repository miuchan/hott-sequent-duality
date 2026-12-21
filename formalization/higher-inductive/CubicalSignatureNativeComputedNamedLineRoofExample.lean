import CubicalSignatureNativeNamedCodeLineRoofCompilation

namespace NatCubical.Glue.Sections.SignatureNativeComputedNamedLineRoofExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm checkSignature)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativeRawCodeFrontend (Read CodeSlots)
open SignatureNativeRawNamedCodeIdentity (Checked)
open SignatureNativeRawTapeCompiler (Head readHead compile compile_after_head)
open SignatureNativeRawRoofInitiality (Model sortStep)
open SignatureNativeReachedRoofCompilation (ReachedPlan compiledModel)
open SignatureNativeNamedCodeLineRoofCompilation (emptyReached)
open SignatureNativePrefixCodeLineEmptyRoofInitiality (EmptyEnds)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning product product_endpoint)
open SignatureNativePrefixExternalEndpointArguments (opened lower upper readOpened)
open SignatureNativePrefixCodeMeaningSubstitution (freshUniverse freshUniverse_endpoint shiftVariable_endpoint)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeRawMemberSlotIdentityCompiler
  (initial readAtState codeIn nativeReader openTables native_external_product_replays guardCertificate guardCertificate_product
    readNamedLine_replays named_code_identity_head legacy_product_line_unavailable)
open SignatureNativeAutomaticPointQueries (native choices)
open SmallDisplayedProducts (encodeMap)
open BoundSides (CubeSub)

universe u

noncomputable section

section Product

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {token : Nat} {domain : Fibrant.{u+1,u} scope.base}
  {source : RawTerm} (selected : host.external.type scope.base token = some domain)
  (body : Meaning host (opened site domain) source) (X : P.models.Obj)

private theorem product_empty
    (inhabited : ∀ {d} (parameter : scope.base.At d), domain.family.fibre parameter)
    (empty : ∀ {d}, (body.endpoint.family X).family.total.At d → False)
    {d : Nat} (value : ((product selected body).endpoint.family X).family.total.At d) : False := by
  rw [product_endpoint] at value
  let argument := ((lower site domain).family X).family
  let result := ((upper site domain body.endpoint).family X).family
  let function := (encodeMap argument result).apply value
  let point : argument.total.At d := ⟨function.1, inhabited ((site.parameter.map X).apply function.1)⟩
  let answer := function.2.apply (CubeSub.identity : CubeSub d d) point ((site.input.space X).identity function.1).symm
  exact empty (((body.endpoint.family X).family.reindexFamilyMap (readOpened site domain X)).value.apply answer)

private theorem legacy_misses {last : RawTerm} (lower : Read host site (.infinitaryProduct token source))
    (upper : Read host site last) : (choices B host).line lower upper = none := by
  rcases lower with ⟨derivation, leaves⟩
  cases derivation <;> rfl

end Product

variable {B A : Context.{u}} {P : Prefix B} {host : Host.{u}} (site : Site P.paths (Scope.empty A))
  {Allowed : ∀ {target previous : Context.{u}}, Map target previous → Prop}
  (conversion : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
  (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

private abbrev driver := native (B := B) conversion external applications identity
private abbrev universeHead : Head host site .typeUniverse := .universe
private abbrev state := (driver conversion external applications identity).advance (initial site) (universeHead site)
private abbrev bound := (universeHead (host := host) site).bound
private abbrev next := (universeHead (host := host) site).next
private abbrev fresh : Read host (bound (host := host) site) (.variable 0) := ⟨.fresh site, PUnit.unit⟩

variable {token : Nat} {domain : Fibrant.{u+1,u} A}
  (selected : host.external.type A token = some domain) (admitted : Allowed domain.family.projection)

private abbrev opening : Substitution ((bound (host := host) site).externalBinder domain) (bound (host := host) site) :=
  ⟨oldInput (bound (host := host) site).parameter domain,
    (domain.reindex ((Scope.empty A).bind .universeType).parameters).family.projection,
    (bound (host := host) site).external_chart_old domain⟩

private abbrev weakening := ScopeWeakening.external ((Scope.empty A).bind .universeType) domain

private abbrev body : Read host ((bound (host := host) site).externalBinder domain) (.variable 0) :=
  Read.retain 0 (opening (host := host) site (domain := domain)) (weakening (domain := domain)) rfl (fresh site)

private abbrev first := RawTerm.infinitaryProduct token (.variable 0)
private abbrev low := Read.product selected (body (host := host) site (domain := domain))

private abbrev reached (prior : Model P) : Model (next (host := host) site) := (sortStep site.input).apply prior

private theorem high_empty (prior : Model P) {d : Nat}
    (point : ((fresh (host := host) site).tree.evaluate.endpoint.family (reached (host := host) site prior).object).family.total.At d) : False := by
  change ((freshUniverse host site).endpoint.family _).family.total.At d at point
  rw [freshUniverse_endpoint] at point
  exact point.2.elim

private theorem body_empty (prior : Model P) {d : Nat}
    (point : ((body (host := host) site (domain := domain)).tree.evaluate.endpoint.family
      (reached (host := host) site prior).object).family.total.At d) : False := by
  let X := (reached (host := host) site prior).object
  let source := (freshUniverse host site).endpoint.family X
  let sub := opening (host := host) site (domain := domain)
  have chosen : ((body (host := host) site (domain := domain)).tree.evaluate.endpoint.family X) = source.reindex (sub.arity.map X) :=
    congrArg (fun evaluated : Endpoint ((bound (host := host) site).externalBinder domain).input => evaluated.family X)
      (shiftVariable_endpoint sub 0 (freshUniverse host site) (weakening (domain := domain)) rfl)
  let lifted := cast (congrArg (fun (family : Fibrant.{u+1,u} _) => family.family.total.At d) chosen) point
  exact high_empty site prior ((source.family.reindexFamilyMap (sub.arity.map X)).value.apply lifted)

variable (pointed : ∀ {d} (parameter : A.At d), domain.family.fibre parameter)

include selected admitted pointed in
/-- The ordinary resolver chooses the named line between the computed
    external product and its retained universe. The original check and
    all outgoing cocycle contractions hold at the same final prefix. -/
theorem compile_initial (prior : Model P) :
    ∃ result, compile (driver conversion external applications identity) site (initial site)
      [.typeUniverse, .codeIdentity (first (token := token)) (.variable 0)] = some result ∧
      checkSignature host (Scope.empty A) [.typeUniverse, .codeIdentity (first (token := token)) (.variable 0)] = some result.finalScope ∧
      Nonempty (Model result.finalPrefix) := by
  let Driver := driver (B := B) conversion external applications identity
  let run := state site conversion external applications identity
  let reader := nativeReader (P := next (host := host) site) (choices B host) conversion external applications
  let productSource := first (token := token)
  have atBody : codeIn reader (openTables conversion external applications run.readTables admitted) (.variable 0) =
      some (body (host := host) site (domain := domain)) := rfl
  obtain ⟨bodyCert, bodyNamed⟩ : ∃ cert, guardCertificate (choices B host) (body (host := host) site (domain := domain)) =
      some cert := ⟨_, rfl⟩
  obtain ⟨upperCert, upperNamed⟩ : ∃ cert, guardCertificate (choices B host) (fresh site) = some cert := ⟨_, rfl⟩
  have lowRead := native_external_product_replays (choices B host) conversion external applications run.readTables selected admitted atBody
  have lowNamed := guardCertificate_product (choices B host) selected (body (host := host) site) bodyNamed
  have highRead : readAtState (choices B host) conversion external applications run (.variable 0) = some (fresh site) := rfl
  obtain ⟨lowerCert, lowerNamed⟩ : ∃ cert, guardCertificate (choices B host) (low site selected) = some cert := ⟨_, lowNamed⟩
  let checked : Checked host (bound (host := host) site) productSource (.variable 0) :=
    ⟨low site selected, fresh site, lowerCert, upperCert⟩
  have actual := readNamedLine_replays (choices B host) conversion external applications run lowRead highRead lowerNamed upperNamed
  have missing := legacy_product_line_unavailable (choices B host) conversion external applications identity run
    (token := token) (body := .variable 0) (last := .variable 0) legacy_misses
  have atLine : readHead Driver run (.codeIdentity productSource (.variable 0)) = some (.namedCodeLine checked) :=
    SignatureNativeAutomaticPointQueries.keeps_code_identity conversion external applications identity run
      (named_code_identity_head (choices B host) conversion external applications identity run
        (fun _ _ same => RawTerm.noConfusion same.1) missing actual)
  let old := reached (host := host) site prior
  have empty : EmptyEnds checked.ends old.object := by
    intro side d value
    cases side
    · exact product_empty selected (body (host := host) site).tree.evaluate old.object pointed
        (body_empty site prior) value
    · exact high_empty site prior value
  let tail := emptyReached checked Driver run atLine old empty (.finish _ _)
  let semantics : ReachedPlan Driver (initial site) prior [.typeUniverse, .codeIdentity productSource (.variable 0)] :=
    ReachedPlan.selected Driver (universeHead site) rfl old tail
  have compiled : (compile Driver site (initial site) [.typeUniverse, .codeIdentity productSource (.variable 0)]).isSome := by
    rw [compile_after_head Driver (initial site) (head := universeHead site) rfl [_],
      compile_after_head Driver run atLine []]
    rfl
  obtain ⟨result, accepted⟩ := Option.isSome_iff_exists.mp compiled
  exact ⟨result, accepted, result.tape.checks, ⟨compiledModel Driver accepted semantics⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeComputedNamedLineRoofExample
