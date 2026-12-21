import CubicalSignatureNativeScopedCodeJClosure
import CubicalSignatureNativeResolvedInstalledMotiveInputs
import CubicalSignatureNativeResolvedInstalledCode
import CubicalSignatureNativeReboundCodeJSyntax
import CubicalSignatureNativeRawNestedCodeJ
import CubicalSignatureNativeSupportedApplicationMotive
import CubicalSignatureNativeSupportedExternalMotive
import CubicalSignatureNativeSupportedCompositeMotive
import CubicalSignatureNativeSupportedIdentityMotive
import CubicalSignatureNativeSupportedApplicationMember
import CubicalSignatureNativeScopedInfinitaryCodeJ
import CubicalSignatureNativeReboundInfinitaryMember
import CubicalSignatureNativeScopedReboundProductCut
import CubicalSignatureNativeScopedProductReachability
import CubicalSignatureNativeScopedHostRecheck

namespace NatCubical.Glue.Sections.SignatureNativeRawIteratedReboundCodeJ

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativeInstalledUniverseSpines (Functions Operands Operand parse)
open SignatureNativeCodeJArgumentSpine (occurrences)
open SignatureNativeScopedCodeJClosure (ScopedResult ofResolved ofMemberRead close next)
open SignatureNativeLocalLexicalFrame (Frame)
open SignatureNativeReboundCodeJSyntax (bindEarlier)
open SignatureNativeSupportedBasedCodeMotive (Site Universe Center CallPath opened prior)
open SignatureNativeSupportedCodeJResolution (Body Prepared)
open SignatureNativeSupportedCompositeMotive (Environment Operations)
open SignatureNativeSupportedIdentityMotive (selectLocal)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureNativePrefixRawCodeElimination (jCode jMember)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativeCommonArgumentSpine (Cut Payload LocalPayload)
open SignatureNativeReboundInfinitaryMember (Generic)
open SignatureNativeReboundProductLexical (Origin ofCodeJ)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureSurface (Term)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeScopedProductRegistrations (Table)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeRawNestedCodeJ (StrictReader)
open SignatureNativeResolvedCodeJMember (MotiveSearch)

universe u v

noncomputable section
set_option maxHeartbeats 2600000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : SignatureNativePrefixLexicalSites.Site P.paths scope}

/-- Keep a function's generic native section with the actual lexical
    occurrence that produced it. Older slots travel with the frame. -/
structure RetainedProduct {chosen : Selection site} (frame : Frame chosen)
    (code : Term frame.scope.total russellUniverse.{u}) where
  native : Generic frame.supportedSite
  written : RawTerm
  lexicalHost : Host.{u}
  origin : Origin lexicalHost frame.scope written code

structure RetainedResult (host : Host.{u}) (site : SignatureNativePrefixLexicalSites.Site P.paths scope)
    (source : RawTerm) extends ScopedResult host site source where
  product : Option (RetainedProduct localValue.frame localValue.code) := none
  olderProducts : Nat → Option (Generic localValue.frame.supportedSite) := fun _ => none
  registrations : Table localValue.frame.scope := Table.empty _

private def fromScoped {source : RawTerm} (result : ScopedResult host site source) : RetainedResult host site source :=
  { toScopedResult := result }

variable {methods start motive reached proof : RawTerm}
  (earlier : RetainedResult host site methods)
  (original : Elimination host scope start motive methods reached proof)

private abbrev frame := earlier.localValue.bind methods (bindEarlier earlier.localValue.frame.translate methods)

private def boundProducts : Nat → Option (Generic (frame earlier).supportedSite)
  | 0 => earlier.product.map fun stored => stored.native.bind methods (bindEarlier earlier.localValue.frame.translate methods)
  | old + 1 => (earlier.olderProducts old).map (·.bind methods (bindEarlier earlier.localValue.frame.translate methods))

private def boundRegistry : Table (frame earlier).scope :=
  match earlier.product with
  | some product => earlier.registrations.bindDecoded product.origin
  | none => earlier.registrations.weaken (ScopeWeakening.decoded _ earlier.localValue.code)

private def extendRetained {source : RawTerm} (result : ScopedResult host site source)
    (along : Morphism result.chosen.resolution.arity earlier.chosen.resolution.arity)
    (sameBase : result.localValue.frame.scope.base = (frame earlier).scope.base)
    (agrees : sameBase ▸ result.localValue.frame.parameter = along.thenMap (frame earlier).parameter)
    (product : Option (RetainedProduct result.localValue.frame result.localValue.code))
    (registrations : Table result.localValue.frame.scope) : RetainedResult host site source where
  toScopedResult := result
  product := product
  olderProducts address := (boundProducts earlier address).map fun packet =>
    packet.move result.localValue.frame.supportedSite sameBase along agrees
  registrations := registrations

private def applyRetained {token : Nat}
    (original : SignatureNativeRawSmallApplicationRead.Selected host scope methods token) :
    Option (RetainedResult host site (.infinitaryApply methods token)) :=
  earlier.product.bind fun stored =>
    (SignatureNativeScopedReboundProductCut.read earlier.localValue methods
      (bindEarlier earlier.localValue.frame.translate methods) stored.origin original stored.native).map fun applied =>
        { toScopedResult := applied.close, olderProducts := boundProducts earlier, registrations := boundRegistry earlier }

private def arguments (written : RawTerm) :
    Option (List (Cut earlier.chosen.resolution.toArgument)) :=
  if (occurrences written).any (fun part => ((frame earlier).lookup part.argument).isSome) then
    (parse written).map fun (_, args) =>
      args.map fun
        | .positive raw => match (frame earlier).lookup raw with
          | some value => .localPayload raw value
          | none => .ordinary (.positive raw)
        | .external token => .ordinary (.external token)
  else none

section Call

variable {U : Universe P} {lexicalHost : Host.{u}} {scopedStart scopedMotive scopedMethod scopedEnd scopedProof : RawTerm}
  (found : Elimination lexicalHost (frame earlier).scope scopedStart scopedMotive scopedMethod scopedEnd scopedProof)
  (center : Center (frame earlier).supportedSite U found.first) (path : CallPath found center)
  (body : Body lexicalHost (opened center) scopedMotive)

private def finish
    (product : ∀ prepared : Prepared found center body, Option
      (RetainedProduct ((frame earlier).reindex (next (frame earlier) prepared).selection prepared.resolution.toArgument)
        (Term.named (jCode found)))) :
    Option (RetainedResult host site (.codeJ start motive methods reached proof)) := by
  classical
  exact (SignatureNativeSupportedCodeJMethod.prepare found center body path earlier.localValue.value).bind fun prepared =>
    if same : ∀ X, (earlier.chosen.select X).thenMap (((frame earlier).chart X).thenMap (observeMember (jMember found))) =
        (site.chart X).thenMap (observeMember (jMember original)) then
      let result := close (frame earlier) prepared.native original prepared.path prepared.method same
      some (extendRetained earlier result prepared.native.resolution.toArgument rfl rfl (product prepared.native) (boundRegistry earlier))
    else none

end Call

variable (functions : Functions host site) (paths : SignatureNativeInstalledCodePathSpines.Functions host site)
  (decoded : SignatureNativeInstalledDecodedSpines.Functions host site) (operands : Operands host site)
  (oldCodes : SignatureNativeMotiveMatching.Slots host site)

section ApplicationMotive

variable {U : Universe P} {lexicalHost : Host.{u}} {scopedStart scopedMotive scopedMethod scopedEnd scopedProof : RawTerm}
  (found : Elimination lexicalHost (frame earlier).scope scopedStart scopedMotive scopedMethod scopedEnd scopedProof)
  (center : Center (frame earlier).supportedSite U found.first)

private abbrev motiveProject := (prior center).thenMap earlier.chosen.resolution.toArgument

private def retainedBody (address : Nat) :
    Option (Body lexicalHost (opened center) (.variable address)) := by
  classical
  let depth := (frame earlier).depth + 2
  let project := motiveProject earlier found center
  exact if depth ≤ address then
    (oldCodes (address - depth)).bind fun old =>
      let family := reindex old.code.tree.evaluate.endpoint project
      (RawTerm.code lexicalHost ((frame earlier).scope.underMotive (SignatureIdentityCompiler.Binder.codes found.first.name))
        (.variable address)).attach.bind fun newCode =>
        if names : ∀ X, (family.family X).classify = ((opened center).chart X).thenMap newCode.val.name then
          some ⟨newCode.val, newCode.property, family, reindexMotions old.code.tree.evaluate.endpoint project
            (old.code.tree.motions old.code.leaves), names,
            reindexSupport project old.code.tree.evaluate.endpoint (opened center).supported
              (P.generated_supported site.generated) old.matching⟩
        else none
  else none

private def oldMember (written : RawTerm) : Option (LocalPayload (opened center).input) := by
  classical
  let depth := (frame earlier).depth + 2
  let unshifted := term (fun index => index - depth) written
  exact if term (fun index => index + depth) unshifted = written then
      (operands unshifted).map fun value =>
        LocalPayload.ofPayload (motiveProject earlier found center)
          (Payload.ofMember (motiveProject earlier found center) value)
    else none

private def motiveMember : RawTerm → Option (LocalPayload (opened center).input)
  | .variable (address + 2) =>
    ((((frame earlier).locals[address]?).map fun (_, value) => value.pull (prior center))).orElse fun _ =>
      oldMember earlier operands found center (.variable (address + 2))
  | written => oldMember earlier operands found center written

private def motiveOperations (target : Host.{u}) : Operations target site where
  identity := fun {_ _ _ first last} body a b =>
    (selectLocal body a first).bind fun lower =>
      (selectLocal body b last).map (SignatureNativeSupportedIdentityMotive.identity body lower)
  reflexivity := fun {_ _ _} point body argument =>
    (selectLocal body argument point).map (SignatureNativeSupportedIdentityMotive.reflexivity body)
  application := fun {_ caller} environment written cuts =>
    (parse written).bind fun (address, _) =>
      if environment.offset ≤ address then
        (functions.atAddress (address - environment.offset)).bind fun entry =>
          SignatureNativeScopedHostRecheck.readInstalledUniverse caller environment.project environment.base
            operands written cuts target entry
      else none
  memberApplication := fun {_ caller} environment written cuts =>
    (parse written).bind fun (address, _) =>
      if environment.offset ≤ address then
        (decoded.atAddress (address - environment.offset)).bind fun entry =>
          SignatureNativeScopedHostRecheck.readInstalledDecoded caller environment.project environment.base
            operands written cuts target entry
      else none

private def motiveSlots (upper : Body lexicalHost (opened center) (.variable 1)) :
    SignatureNativeSupportedExternalMotive.Slots lexicalHost (opened center)
  | 1 => some upper
  | address => retainedBody (earlier := earlier) (oldCodes := oldCodes) (found := found) (center := center) address

private def motiveEnvironment (upper : Body lexicalHost (opened center) (.variable 1)) :
    Option (Environment lexicalHost site (opened center)) := by
  classical
  let project := motiveProject earlier found center
  exact if same : (frame earlier).scope.base = scope.base then
    let base := cast (congrArg (Map (frame earlier).scope.base) same) (Map.identityMap _)
    if profile : ∀ X, (((opened center).parameter.map X).thenMap base) = (project.map X).thenMap (site.parameter.map X) then
      some ⟨project, base, profile, (frame earlier).depth + 2, motiveSlots earlier oldCodes found center upper,
        motiveMember earlier operands found center, fun
          | old + 2 => (boundProducts earlier old).map (·.move (opened center) rfl (prior center) rfl)
          | _ => none⟩
    else none
  else none

/-- At an actual supported motive, a shifted installed operator can
    receive the freshly rebound local or an earlier strict argument. -/
def readMotive (upper : Body lexicalHost (opened center) (.variable 1)) :
    Option (Body lexicalHost (opened center) scopedMotive) :=
  (SignatureNativeSupportedExternalMotive.read (motiveSlots earlier oldCodes found center upper) scopedMotive).orElse fun _ =>
    (motiveEnvironment earlier operands oldCodes found center upper).bind fun environment =>
      SignatureNativeSupportedCompositeMotive.read
        (motiveOperations (functions := functions) (decoded := decoded) (operands := operands) lexicalHost) environment scopedMotive

private def readProductMotive (upper : Body lexicalHost (opened center) (.variable 1))
    (domain : Fibrant.{u+1,u} (frame earlier).scope.base) (source : RawTerm) :
    Option (Body lexicalHost (SignatureNativeSupportedExternalMotive.opened (opened center) domain) source) :=
  (motiveEnvironment earlier operands oldCodes found center upper).bind fun environment =>
    SignatureNativeSupportedCompositeMotive.read
      (motiveOperations (functions := functions) (decoded := decoded) (operands := operands) lexicalHost)
      (environment.external domain) source

end ApplicationMotive

private structure ReachedCall {lexicalHost : Host.{u}} {current : Scope.{u}} (caller : Site P current)
    {start motive method reached proof : RawTerm}
    (found : Elimination lexicalHost current start motive method reached proof) where
  codes : Universe P
  center : Center caller codes found.first
  path : CallPath found center
  endpoint : Body lexicalHost (opened center) (.variable 1)

private def originalCuts (written : RawTerm) : Option (List (Cut earlier.chosen.resolution.toArgument)) :=
  (arguments earlier written).orElse fun _ => (parse written).map fun (_, cuts) => cuts.map Cut.ordinary

/-- Follow the checked start or the complete installed line on the
    accumulated method resolution. -/
private def reachedCall {lexicalHost : Host.{u}} {scopedStart scopedMotive scopedMethod scopedEnd : RawTerm} :
    (scopedProof : RawTerm) → (found : Elimination lexicalHost (frame earlier).scope scopedStart scopedMotive scopedMethod
      scopedEnd scopedProof) → Option (ReachedCall (frame earlier).supportedSite found)
  | .codeRefl reflected, found => by
    classical
    exact if same : reflected = scopedStart then by
      subst reflected
      exact (originalCuts earlier start).bind fun args =>
        (SignatureNativeResolvedInstalledCode.readWithCuts earlier.chosen functions operands start args).bind fun saved =>
          (SignatureNativeResolvedInstalledMotiveInputs.readCode (host := lexicalHost) (frame earlier).supportedSite
            saved.native scopedStart).map fun accepted =>
            let code : Body lexicalHost (frame earlier).supportedSite scopedStart :=
              ⟨accepted.code, accepted.checked, accepted.native.endpoint, accepted.native.motion, accepted.observes,
                accepted.native.certificate.support⟩
            let center := SignatureNativeSupportedLiteralCodeJ.center code found
            ⟨SignatureNativeSupportedLiteralCodeJ.codes code, center, SignatureNativeSupportedLiteralCodeJ.proofPath code found,
              SignatureNativeSupportedLiteralCodeJ.endpointBody code found⟩
    else none
  | written, found =>
    (originalCuts earlier proof).bind fun args =>
      (SignatureNativeResolvedInstalledCodePath.readWithCuts earlier.chosen paths operands proof args).bind fun saved =>
        (SignatureNativeResolvedInstalledMotiveInputs.readPath (host := lexicalHost) (frame earlier).supportedSite
          saved.geometry written).map fun accepted =>
          let center := accepted.center found
          ⟨accepted.codes, center, accepted.callPath found,
            Body.upperEndpoint found center accepted.geometry.display accepted.geometry.motion (fun _ => rfl)
              accepted.geometry.matching⟩

private def finishMotive {lexicalHost : Host.{u}} {scopedStart scopedMethod scopedEnd scopedProof : RawTerm} :
    (scopedMotive : RawTerm) →
    (found : Elimination lexicalHost (frame earlier).scope scopedStart scopedMotive scopedMethod scopedEnd scopedProof) →
    ReachedCall (frame earlier).supportedSite found →
    Option (RetainedResult host site (.codeJ start motive methods reached proof))
  | .infinitaryProduct token source, found, call =>
    ((lexicalHost.external.type (frame earlier).scope.base token).attach.bind fun domain =>
      (readProductMotive earlier functions decoded operands oldCodes found call.center call.endpoint domain.val source).bind fun inner =>
        let body : Body lexicalHost (opened call.center) (.infinitaryProduct token source) :=
          SignatureNativeSupportedExternalMotive.externalProduct (opened call.center) domain.val inner (token := token) domain.property
        finish earlier original found call.center call.path body fun prepared =>
          some ⟨SignatureNativeReboundInfinitaryMember.ofPrepared (frame earlier) found call.center inner domain.property prepared,
            _, lexicalHost, ofCodeJ found domain.property inner.checked⟩).orElse fun _ =>
      (readMotive earlier functions decoded operands oldCodes found call.center call.endpoint).bind fun body =>
        finish earlier original found call.center call.path body fun _ => none
  | _, found, call =>
    (readMotive earlier functions decoded operands oldCodes found call.center call.endpoint).bind fun body =>
      finish earlier original found call.center call.path body fun _ => none

/-- Try the unchanged compiler first. The second attempt uses only
    exact retained registrations at contexts reached by the written call. -/
private def withScopedProducts {α : Type v} (written : RawTerm) (compile : Host.{u} → Option α) : Option α :=
  (compile host).orElse fun _ =>
    let registry := boundRegistry earlier
    if registry.locals.isEmpty then none
    else compile ((registry.extendFor host written).scopedHost host)

private def rebound : Option (RetainedResult host site (.codeJ start motive methods reached proof)) :=
  let written := (frame earlier).translate (.codeJ start motive methods reached proof)
  withScopedProducts earlier written fun target =>
    match written with
    | .codeJ scopedStart scopedMotive (.variable 0) scopedEnd scopedProof =>
      (readCodeJ target (frame earlier).scope scopedStart scopedMotive (.variable 0) scopedEnd scopedProof).bind fun found =>
        (reachedCall (start := start) (proof := proof) earlier functions paths operands scopedProof found).bind fun call =>
          finishMotive earlier original functions decoded operands oldCodes scopedMotive found call
    | _ => none

private def reboundInfinitary {bodySource : RawTerm} {typeToken token : Nat}
    (original : SignatureNativeRawSmallApplicationRead.Selected host scope
      (.codeJ start (.infinitaryProduct typeToken bodySource) methods reached proof) token) :
    Option (RetainedResult host site (.infinitaryApply
      (.codeJ start (.infinitaryProduct typeToken bodySource) methods reached proof) token)) :=
  let written := (frame earlier).translate (.infinitaryApply
    (.codeJ start (.infinitaryProduct typeToken bodySource) methods reached proof) token)
  withScopedProducts earlier written fun target =>
    match written with
    | .infinitaryApply (.codeJ scopedStart (.infinitaryProduct scopedType scopedBody) (.variable 0)
        scopedEnd scopedProof) scopedToken =>
      let motive := RawTerm.infinitaryProduct scopedType scopedBody
      let function := RawTerm.codeJ scopedStart motive (.variable 0) scopedEnd scopedProof
      (SignatureNativeRawSmallApplicationRead.read target (frame earlier).scope function scopedToken).bind fun selected =>
        (readCodeJ target (frame earlier).scope scopedStart motive (.variable 0) scopedEnd scopedProof).bind fun found =>
          (reachedCall (start := start) (proof := proof) earlier functions paths operands scopedProof found).bind fun call =>
            (target.external.type (frame earlier).scope.base scopedType).attach.bind fun domain =>
              (readProductMotive earlier functions decoded operands oldCodes found call.center call.endpoint domain.val scopedBody).bind fun inner =>
                SignatureNativeScopedInfinitaryCodeJ.readWith (frame earlier) (body := inner) (domainAt := domain.property)
                  (selected := selected) original call.path earlier.localValue.value fun prepared applied same =>
                    let result := SignatureNativeScopedInfinitaryCodeJ.close (frame earlier) applied original same
                    extendRetained earlier result prepared.resolution.toArgument rfl rfl none (boundRegistry earlier)
    | _ => none

private def productMotive : RawTerm → Bool
  | .infinitaryProduct _ _ => true
  | _ => false

/-- Read nested methods at their real successive lexical scopes. A
    later local family remains available as a new variable even when
    its type varies with all the preceding choices. -/
private def readRetained (strict : StrictReader host site) (motives : MotiveSearch host site) :
    (source : RawTerm) → Option (RetainedResult host site source)
  | .codeJ start motive method endpoint proof =>
    let first := (SignatureNativeRawNestedCodeJ.read strict motives (.codeJ start motive method endpoint proof)).map
      fun result => fromScoped (ofResolved result)
    let earlier := readRetained strict motives method
    let follow (earlier : RetainedResult host site method) :=
        (readCodeJ host scope start motive method endpoint proof).bind fun original =>
          rebound (earlier := earlier) (original := original) (functions := functions) (paths := paths)
            (decoded := decoded) (operands := operands)
            (oldCodes := oldCodes)
    if productMotive motive then
      ((earlier.orElse fun _ => (operands method).map (fun result => fromScoped (ofMemberRead result))).bind follow).orElse fun _ => first
    else first.orElse fun _ => earlier.bind follow
  | .infinitaryApply fn token =>
    (SignatureNativeRawSmallApplicationRead.read host scope fn token).bind fun original =>
      ((readRetained strict motives fn).bind fun earlier => applyRetained earlier original).orElse fun _ =>
        match fn, original with
        | .codeJ _ (.infinitaryProduct _ _) method _ _, original =>
          ((readRetained strict motives method).orElse fun _ => (operands method).map
            (fun result => fromScoped (ofMemberRead result))).bind fun earlier =>
              reboundInfinitary earlier functions paths decoded operands oldCodes original
        | _, _ => none
  | _ => none
termination_by structural source => source

def read (strict : StrictReader host site) (motives : MotiveSearch host site)
    (source : RawTerm) : Option (ScopedResult host site source) :=
  (readRetained functions paths decoded operands oldCodes strict motives source).map RetainedResult.toScopedResult

end
end NatCubical.Glue.Sections.SignatureNativeRawIteratedReboundCodeJ
