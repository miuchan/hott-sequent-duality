import CubicalSignatureNativeSupportedExternalMotive
import CubicalSignatureNativeCommonArgumentSpine
import CubicalSignatureNativeSupportedLiteralCodeJ
import CubicalSignatureNativeSupportedCodeBeta
import CubicalSignatureNativeSupportedFixedMember
import CubicalSignatureNativeResolvedInfinitaryCodeJ
import CubicalSignatureNativeReboundInfinitaryBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeSupportedCompositeMotive

open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixExternalBindings (externalProjection)
open SignatureNativePrefixArityLimits (square)
open SignatureNativeSupportedBasedCodeMotive (Site Universe Center)
open SignatureNativeSupportedCodeJResolution (Body)
open SignatureNativeSupportedExternalMotive (Slots opened prior openSlots externalProduct)
open SignatureNativeCommonArgumentSpine (Cut LocalPayload)
open SignatureNativeReboundInfinitaryMember (Generic)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureNativePrefixCodeJSource (readCodeJ)
open SignatureNativePrefixRawCodeElimination (readCodeBeta)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {origin current : Scope.{u}}
  {root : SignatureNativePrefixLexicalSites.Site P.paths origin} {caller : Site P current}

/-- The supported motive keeps the actual original producer ancestry
    and external profile. Opening an external binder changes its base
    and old payloads along the same strict projection. -/
structure Environment (host : Host.{u}) (root : SignatureNativePrefixLexicalSites.Site P.paths origin)
    (caller : Site P current) where
  project : Morphism caller.input root.input
  base : Map current.base origin.base
  profile : ∀ X, (caller.parameter.map X).thenMap base = (project.map X).thenMap (root.parameter.map X)
  offset : Nat
  codes : Slots host caller
  members : RawTerm → Option (LocalPayload caller.input)
  products : Nat → Option (Generic caller) := fun _ => none

namespace Environment

variable (environment : Environment host root caller) (domain : Fibrant.{u+1,u} current.base)

def external : Environment host root (opened caller domain) where
  project := (prior caller domain).thenMap environment.project
  base := domain.family.projection.thenMap environment.base
  profile X := by
    have preservesBase :
        ((opened caller domain).parameter.map X).thenMap domain.family.projection =
          ((prior caller domain).map X).thenMap (caller.parameter.map X) :=
      (square caller.parameter (externalProjection domain) X).symm
    exact (congrArg (fun map => map.thenMap environment.base) preservesBase).trans
      (congrArg ((prior caller domain).map X).thenMap (environment.profile X))
  offset := environment.offset
  codes := openSlots caller domain environment.codes
  members source := (environment.members source).map (·.pull (prior caller domain))
  products address := (environment.products address).map fun packet =>
    SignatureNativeReboundInfinitaryBaseChange.Generic.underExternal packet domain

theorem external_base : (environment.external domain).base = domain.family.projection.thenMap environment.base := rfl

theorem external_member (source : RawTerm) :
    (environment.external domain).members source = (environment.members source).map (·.pull (prior caller domain)) := rfl

end Environment

section BasedOpening

open SignatureNativeSupportedBasedCodeMotive (opened prior chart_prior)

variable {U : Universe P} {start : Term current.total russellUniverse.{u}}
  (center : Center caller U start)

private def inheritedCode {slot : Nat} (old : Body host caller (.variable slot)) :
    Body host (opened center) (.variable (slot + 2)) :=
  let weakened := (ScopeWeakening.motive current (Binder.codes start.name)).variable_code old.checked
  let family := reindex old.endpoint (prior center)
  ⟨Classical.choose weakened, (Classical.choose_spec weakened).1, family, reindexMotions old.endpoint (prior center) old.motion,
    fun X => (SignatureNativeCodeLineGeometry.classify_reindex _ _).trans
      ((congrArg ((prior center).map X).thenMap (old.names X)).trans
        ((congrArg (fun map => map.thenMap old.code.name) (chart_prior center X).symm).trans
          (congrArg ((opened center).chart X).thenMap (Classical.choose_spec weakened).2.symm))),
    reindexSupport (prior center) old.endpoint (opened center).supported caller.supported old.matching⟩

/-- Carry the real environment into both based-motive binders. The
    endpoint code is the new interpreted variable; earlier arguments
    retain their complete native values along the actual prior map. -/
def Environment.underMotive (environment : Environment host root caller)
    (endpoint : Body host (opened center) (.variable 1)) :
    Environment host root (opened center) where
  project := (prior center).thenMap environment.project
  base := environment.base
  profile X := congrArg ((prior center).map X).thenMap (environment.profile X)
  offset := environment.offset + 2
  codes
    | 0 => none
    | 1 => some endpoint
    | old + 2 => (environment.codes old).map (inheritedCode center)
  members source := by
    classical
    let old := term (· - 2) source
    exact if term (· + 2) old = source then (environment.members old).map (·.pull (prior center)) else none
  products
    | old + 2 => (environment.products old).map (·.move (opened center) rfl (prior center) rfl)
    | _ => none

end BasedOpening

/-- These operations use checked families at the reached supported
    caller. The recursive reader supplies their actual proper children. -/
structure Operations (host : Host.{u}) (root : SignatureNativePrefixLexicalSites.Site P.paths origin) where
  identity : ∀ {current : Scope.{u}} {caller : Site P current} {domain first last : RawTerm},
    Body host caller domain → LocalPayload caller.input → LocalPayload caller.input →
      Option (Body host caller (.memberIdentity domain first last))
  reflexivity : ∀ {current : Scope.{u}} {caller : Site P current} {domain : RawTerm},
    (_point : RawTerm) → Body host caller domain → LocalPayload caller.input → Option (LocalPayload caller.input)
  application : ∀ {current : Scope.{u}} {caller : Site P current} (environment : Environment host root caller),
    (source : RawTerm) → List (Cut environment.project) → Option (Body host caller source)
  memberApplication : ∀ {current : Scope.{u}} {caller : Site P current} (environment : Environment host root caller),
    (_source : RawTerm) → List (Cut environment.project) → Option (LocalPayload caller.input)

private def checkedMember (source : RawTerm) (payload : LocalPayload caller.input) :
    Option (LocalPayload caller.input) := by
  classical
  exact ((RawTerm.elaborate host current source).bind Value.eraseCore).bind fun value =>
    match value with
    | .member _ member =>
      if observes : ∀ X, (payload.value.map X).thenMap (Russell.classifyTotal (payload.family.family X)).value =
        (caller.chart X).thenMap (observeMember member) then some payload else none
    | _ => none

private theorem checkedMember_replays {source : RawTerm} (payload : LocalPayload caller.input)
    {code : Map current.total russellUniverse.{u}} {value : SignatureSurface.MemberAt code}
    (accepted : (RawTerm.elaborate host current source).bind Value.eraseCore = some (.member code value))
    (observes : ∀ X, (payload.value.map X).thenMap (Russell.classifyTotal (payload.family.family X)).value =
      (caller.chart X).thenMap (observeMember value)) :
    checkedMember (host := host) (caller := caller) source payload = some payload := by
  classical
  simp only [checkedMember, accepted, Option.bind_some, dite_eq_left observes]

private def useMember (environment : Environment host root caller) (source : RawTerm)
    (computed : Option (LocalPayload caller.input)) : Option (LocalPayload caller.input) :=
  (computed.bind (checkedMember (host := host) (caller := caller) source)).orElse fun _ =>
    ((environment.members source).bind (checkedMember (host := host) (caller := caller) source)).orElse fun _ =>
      SignatureNativeSupportedFixedMember.read host caller source

private theorem useMember_fixed (environment : Environment host root caller) (source : RawTerm)
    (computed : Option (LocalPayload caller.input))
    (fixed : SignatureNativeSupportedCodeBeta.FixedChart caller)
    (chosen : SignatureNativeSupportedCodeBeta.detectFixed caller = some fixed)
    {code : Map current.total russellUniverse.{u}} {value : SignatureSurface.MemberAt code}
    (accepted : (RawTerm.elaborate host current source).bind Value.eraseCore = some (.member code value)) :
    (useMember environment source computed).isSome := by
  unfold useMember
  rw [SignatureNativeSupportedFixedMember.read_replays fixed value chosen accepted]
  cases computed.bind (checkedMember (host := host) (caller := caller) source) <;>
    cases (environment.members source).bind (checkedMember (host := host) (caller := caller) source) <;> rfl

variable (operations : Operations host root)

mutual

/-- Read the original motive structurally on its actual supported
    caller. External products recursively use the very opened caller. -/
def read : {current : Scope.{u}} → {caller : Site P current} →
    Environment host root caller → (source : RawTerm) → Option (Body host caller source)
  | _, _, environment, .variable slot => environment.codes slot
  | _, _, environment, .memberIdentity domain first last =>
    (read environment domain).bind fun code =>
      (member environment first).down.bind fun lower =>
        (member environment last).down.bind fun upper =>
          operations.identity (first := first) (last := last) code lower upper
  | current, caller, environment, .infinitaryProduct token source =>
    (host.external.type current.base token).attach.bind fun domain =>
      (read (environment.external domain.val) source).map fun inner =>
        externalProduct caller domain.val inner domain.property
  | _, _, environment, .positiveApply fn arg =>
    (cuts environment fn).down.bind fun before =>
      (member environment arg).down.bind fun argument =>
        operations.application environment (.positiveApply fn arg) (before ++ [.localPayload arg argument])
  | _, _, environment, .externalApply fn token =>
    (cuts environment fn).down.bind fun before =>
      operations.application environment (.externalApply fn token) (before ++ [.ordinary (.external token)])
  | _, _, _, _ => none
termination_by structural _ _ _ source => source

def member : {current : Scope.{u}} → {caller : Site P current} → Environment host root caller →
    (source : RawTerm) → ULift.{u+2} (Option (LocalPayload caller.input))
  | _, _, environment, .memberRefl domain point =>
    let reflected := (read environment domain).bind fun code =>
      (member environment point).down.bind fun found => operations.reflexivity point code found
    ⟨useMember environment (.memberRefl domain point) reflected⟩
  | _, _, environment, .positiveApply fn arg =>
    let source := RawTerm.positiveApply fn arg
    let computed := (cuts environment fn).down.bind fun before =>
      (member environment arg).down.bind fun argument =>
        operations.memberApplication environment source (before ++ [.localPayload arg argument])
    ⟨useMember environment source computed⟩
  | _, _, environment, .externalApply fn token =>
    let source := RawTerm.externalApply fn token
    let computed := (cuts environment fn).down.bind fun before =>
      operations.memberApplication environment source (before ++ [.ordinary (.external token)])
    ⟨useMember environment source computed⟩
  | current, _, environment, .infinitaryApply fn token =>
    let computed := match fn with
      | .variable address => (environment.products address).bind fun product => product.read host address token
      | .codeJ start (.infinitaryProduct typeToken bodySource) method reached proof =>
        if proof == .codeRefl start then
          let motive := RawTerm.infinitaryProduct typeToken bodySource
          let written := RawTerm.codeJ start motive method reached (.codeRefl start)
          (SignatureNativeRawSmallApplicationRead.read host current written token).bind fun selected =>
            (readCodeJ host current start motive method reached (.codeRefl start)).bind fun found =>
              (read environment start).bind fun code =>
                (member environment method).down.bind fun stored =>
                  let center := SignatureNativeSupportedLiteralCodeJ.center code found
                  let endpoint := SignatureNativeSupportedLiteralCodeJ.endpointBody code found
                  let based := environment.underMotive center endpoint
                  (host.external.type current.base typeToken).attach.bind fun domain =>
                    (read (based.external domain.val) bodySource).bind fun inner =>
                      SignatureNativeResolvedInfinitaryCodeJ.readSection code found inner domain.property selected stored
        else none
      | _ => none
    ⟨useMember environment (.infinitaryApply fn token) computed⟩
  | current, _, environment, .codeJ start motive method reached proof =>
    let source := RawTerm.codeJ start motive method reached proof
    let computed := if proof == .codeRefl start then
      (readCodeJ host current start motive method reached (.codeRefl start)).bind fun found =>
        (read environment start).bind fun code =>
          (member environment method).down.bind fun stored =>
            let center := SignatureNativeSupportedLiteralCodeJ.center code found
            let endpoint := SignatureNativeSupportedLiteralCodeJ.endpointBody code found
            (read (environment.underMotive center endpoint) motive).bind fun body =>
              (SignatureNativeSupportedLiteralCodeJ.prepare code found body stored).bind (·.strict)
    else none
    ⟨useMember environment source computed⟩
  | current, caller, environment, .codeBeta start motive method =>
    let source := RawTerm.codeBeta start motive method
    let computed := (readCodeBeta host current start motive method).bind fun accepted =>
      let moving := (read environment start).bind fun code =>
        (member environment method).down.bind fun stored =>
          let center := SignatureNativeSupportedCodeBeta.reachedCenter accepted code
          let endpoint := Body.endpointOf center code.endpoint code.motion (fun _ => rfl) code.matching
          (read (environment.underMotive center endpoint) motive).bind fun body =>
            (SignatureNativeSupportedCodeBeta.prepareFromLocal accepted center body stored).bind fun prepared =>
              prepared.read.map (·.payload)
      moving.orElse fun _ => (SignatureNativeSupportedCodeBeta.readFixed caller accepted).map (·.payload)
    ⟨useMember environment source computed⟩
  | _, _, environment, source =>
    ⟨useMember environment source none⟩
termination_by structural _ _ _ source => source

/-- Gather the represented operands on the original function spine.
    Recursive calls use only the proper subterms already written there. -/
def cuts : {current : Scope.{u}} → {caller : Site P current} →
    (environment : Environment host root caller) → RawTerm → ULift.{u+2} (Option (List (Cut environment.project)))
  | _, _, environment, .positiveApply fn arg =>
    ⟨(cuts environment fn).down.bind fun before =>
      (member environment arg).down.map fun value => before ++ [.localPayload arg value]⟩
  | _, _, environment, .externalApply fn token =>
    ⟨(cuts environment fn).down.map fun before => before ++ [.ordinary (.external token)]⟩
  | _, _, _, .variable _ => ⟨some []⟩
  | _, _, _, _ => ⟨none⟩
termination_by structural _ _ _ source => source

end

theorem read_product_replays (environment : Environment host root caller)
    {token : Nat} {domain : Fibrant.{u+1,u} current.base} {source : RawTerm}
    (selected : host.external.type current.base token = some domain)
    {inner : Body host (opened caller domain) source}
    (found : read operations (environment.external domain) source = some inner) :
    read operations environment (.infinitaryProduct token source) = some (externalProduct caller domain inner selected) := by
  simp only [read, Option.attach_eq_some _ ⟨domain, selected⟩, Option.bind_some, found, Option.map_some]

theorem read_identity_replays (environment : Environment host root caller)
    {domain first last : RawTerm} {code : Body host caller domain}
    (codeAt : read operations environment domain = some code)
    {a b : LocalPayload caller.input}
    (firstAt : (member operations environment first).down = some a)
    (lastAt : (member operations environment last).down = some b)
    {result : Body host caller (.memberIdentity domain first last)}
    (checked : operations.identity (first := first) (last := last) code a b = some result) :
    read operations environment (.memberIdentity domain first last) = some result := by
  simp only [read, codeAt, Option.bind_some, firstAt, lastAt, checked]

theorem read_positive_replays (environment : Environment host root caller)
    {fn arg : RawTerm} {before : List (Cut environment.project)}
    (prior : (cuts operations environment fn).down = some before)
    {actual : LocalPayload caller.input} (atArgument : (member operations environment arg).down = some actual)
    {result : Body host caller (.positiveApply fn arg)}
    (checked : operations.application environment (.positiveApply fn arg) (before ++ [.localPayload arg actual]) = some result) :
    read operations environment (.positiveApply fn arg) = some result := by
  simp only [read, prior, Option.bind_some, atArgument, checked]

theorem read_external_replays (environment : Environment host root caller)
    {fn : RawTerm} {token : Nat} {before : List (Cut environment.project)}
    (prior : (cuts operations environment fn).down = some before)
    {result : Body host caller (.externalApply fn token)}
    (checked : operations.application environment (.externalApply fn token) (before ++ [.ordinary (.external token)]) = some result) :
    read operations environment (.externalApply fn token) = some result := by
  simp only [read, prior, Option.bind_some, checked]

/-- A decoded application can be used as a member endpoint after its
    full native value has been compared with the actual lexical read. -/
theorem member_positive_replays (environment : Environment host root caller)
    {fn arg : RawTerm} {before : List (Cut environment.project)}
    (prior : (cuts operations environment fn).down = some before)
    {actual : LocalPayload caller.input} (atArgument : (member operations environment arg).down = some actual)
    {payload : LocalPayload caller.input}
    (computed : operations.memberApplication environment (.positiveApply fn arg) (before ++ [.localPayload arg actual]) = some payload)
    {code : Map current.total russellUniverse.{u}} {value : SignatureSurface.MemberAt code}
    (accepted : (RawTerm.elaborate host current (.positiveApply fn arg)).bind Value.eraseCore = some (.member code value))
    (observes : ∀ X, (payload.value.map X).thenMap (Russell.classifyTotal (payload.family.family X)).value =
      (caller.chart X).thenMap (observeMember value)) :
    (member operations environment (.positiveApply fn arg)).down = some payload := by
  simp only [member, useMember, prior, Option.bind_some, atArgument, computed,
    checkedMember_replays payload accepted observes, Option.orElse_some]

theorem member_external_replays (environment : Environment host root caller)
    {fn : RawTerm} {token : Nat} {before : List (Cut environment.project)}
    (prior : (cuts operations environment fn).down = some before)
    {payload : LocalPayload caller.input}
    (computed : operations.memberApplication environment (.externalApply fn token) (before ++ [.ordinary (.external token)]) = some payload)
    {code : Map current.total russellUniverse.{u}} {value : SignatureSurface.MemberAt code}
    (accepted : (RawTerm.elaborate host current (.externalApply fn token)).bind Value.eraseCore = some (.member code value))
    (observes : ∀ X, (payload.value.map X).thenMap (Russell.classifyTotal (payload.family.family X)).value =
      (caller.chart X).thenMap (observeMember value)) :
    (member operations environment (.externalApply fn token)).down = some payload := by
  simp only [member, useMember, prior, Option.bind_some, computed,
    checkedMember_replays payload accepted observes, Option.orElse_some]

/-- Every accepted lexical member is available on a fixed supported
    chart, including terms outside the structural native cases. -/
theorem member_infinitary_codeJ_replays (environment : Environment host root caller)
    {start method reached bodySource : RawTerm} {typeToken token : Nat}
    {found : SignatureNativePrefixCodeJSource.Elimination host current start
      (.infinitaryProduct typeToken bodySource) method reached (.codeRefl start)}
    (elimination : readCodeJ host current start (.infinitaryProduct typeToken bodySource) method reached (.codeRefl start) = some found)
    {selected : SignatureNativeRawSmallApplicationRead.Selected host current
      (.codeJ start (.infinitaryProduct typeToken bodySource) method reached (.codeRefl start)) token}
    (cut : SignatureNativeRawSmallApplicationRead.read host current
      (.codeJ start (.infinitaryProduct typeToken bodySource) method reached (.codeRefl start)) token = some selected)
    {code : Body host caller start} (starts : read operations environment start = some code)
    {stored : LocalPayload caller.input} (atMethod : (member operations environment method).down = some stored)
    {domain : Fibrant.{u+1,u} current.base} (domainAt : host.external.type current.base typeToken = some domain)
    {inner : Body host (opened (SignatureNativeSupportedBasedCodeMotive.opened
      (SignatureNativeSupportedLiteralCodeJ.center code found)) domain) bodySource}
    (atBody : read operations ((environment.underMotive (SignatureNativeSupportedLiteralCodeJ.center code found)
      (SignatureNativeSupportedLiteralCodeJ.endpointBody code found)).external domain) bodySource = some inner)
    {result : LocalPayload caller.input}
    (computed : SignatureNativeResolvedInfinitaryCodeJ.readSection code found inner domainAt selected stored = some result) :
    (member operations environment (.infinitaryApply
      (.codeJ start (.infinitaryProduct typeToken bodySource) method reached (.codeRefl start)) token)).down = some result := by
  have observes := SignatureNativeResolvedInfinitaryCodeJ.readSection_observes code found inner domainAt selected stored computed
  have accepted : (RawTerm.elaborate host current (.infinitaryApply
      (.codeJ start (.infinitaryProduct typeToken bodySource) method reached (.codeRefl start)) token)).bind Value.eraseCore =
    some (.member selected.code selected.member) := by rw [selected.checked]; rfl
  simp only [member, beq_self_eq_true, ite_true, cut, elimination, Option.bind_some, starts, atMethod,
    Option.attach_eq_some _ ⟨domain, domainAt⟩, atBody, computed, useMember,
    checkedMember_replays result accepted observes, Option.orElse_some]

theorem member_retained_product_replays (environment : Environment host root caller)
    {address token : Nat} {product : Generic caller} {result : LocalPayload caller.input}
    (retained : environment.products address = some product)
    (computed : product.read host address token = some result) :
    (member operations environment (.infinitaryApply (.variable address) token)).down = some result := by
  obtain ⟨selected, _, _, _, observes⟩ := product.read_exact computed
  have accepted : (RawTerm.elaborate host current (.infinitaryApply (.variable address) token)).bind Value.eraseCore =
      some (.member selected.code selected.member) := by rw [selected.checked]; rfl
  simp only [member, retained, Option.bind_some, computed, useMember,
    checkedMember_replays result accepted observes, Option.orElse_some]

theorem member_fixed_available (environment : Environment host root caller) {source : RawTerm}
    (fixed : SignatureNativeSupportedCodeBeta.FixedChart caller)
    (chosen : SignatureNativeSupportedCodeBeta.detectFixed caller = some fixed)
    {code : Map current.total russellUniverse.{u}} {value : SignatureSurface.MemberAt code}
    (accepted : (RawTerm.elaborate host current source).bind Value.eraseCore = some (.member code value)) :
    ((member operations environment source).down).isSome := by
  rw [member.eq_def]
  split <;> first
  | exact useMember_fixed environment _ none fixed chosen accepted
  | exact useMember_fixed environment _ _ fixed chosen accepted

end
end NatCubical.Glue.Sections.SignatureNativeSupportedCompositeMotive
