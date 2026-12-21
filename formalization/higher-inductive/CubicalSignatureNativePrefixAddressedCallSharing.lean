import CubicalSignatureKaposiKovacsScopedOccurrences
import CubicalSignatureNativePrefixResolvedCallSubstitution

namespace NatCubical.Glue.Sections.SignatureNativePrefixAddressedCallSharing

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsScopedOccurrences (StoredJ)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixExpressions (Shape Morphism indices totals projection)
open SignatureNativePrefixArityLimits (pathMorphism)
open SignatureNativePrefixResolvedMemberJCall (center RepresentedProof name)
open SignatureNativePrefixResolvedCallSubstitution (HeadAlong ChildrenAlong liftBased restrictProof name_square)
open SignatureNativePrefixTermExpressions (Substitution nativeObservation)
open SignatureNativeDependentSortDisplays (fibrant pack unpack pack_projection unpack_pack)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {source term motive method endpoint path : RawTerm} (read : CodeRead host site source) (start : Endpoint read term)
  (call : JRead host scope (center read start).start motive method endpoint path)

/-- The lexical proof observation and the original projected index
    determine an entire represented native cube in every dimension. -/
theorem native_proof_unique (first next : RepresentedProof read start call) : first.native = next.native := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d sample
  let model := P.carrier.obj X
  let left := (first.native.map X).apply sample
  let right := (next.native.map X).apply sample
  have projections := first.index.trans next.index.symm
  have over := congrArg (fun move => (move.map X).apply sample) projections
  have witness : (pack model).apply left = (pack model).apply right :=
    (Russell.classifyLift (fibrant model)).ext
      ((congrArg (fun move => move.apply left) (pack_projection model)).trans
        (over.trans (congrArg (fun move => move.apply right) (pack_projection model)).symm))
      ((first.reads X sample).trans (next.reads X sample).symm)
  exact (unpack_pack model left).symm.trans ((congrArg (unpack model).apply witness).trans (unpack_pack model right))

theorem proof_unique (first next : RepresentedProof read start call) : first = next := by
  have same := native_proof_unique read start call first next
  cases first
  cases next
  cases same
  rfl

/-- At a retained typed source address, independently supplied path
    representations therefore keep the same original native proof. -/
theorem stored_proof_unique {origin : Scope.{u}} (stored : StoredJ host origin)
    {atSite : Site P.paths stored.1.scope} (read : CodeRead host atSite stored.2.domain) (start : Endpoint read stored.2.point)
    (first next : RepresentedProof read start (stored.2.atCenter (center read start))) : first = next :=
  proof_unique read start (stored.2.atCenter (center read start)) first next

section Corner

variable {localHost otherHost : Host.{u}} {localScope otherScope : Scope.{u}}
  {localSite : Site P.paths localScope} {otherSite : Site P.paths otherScope}
  {localSource localTerm localMotive localMethod localEndpoint localPath : RawTerm}
  {otherSource otherTerm otherMotive otherMethod otherEndpoint otherPath : RawTerm}
  {localRead : CodeRead localHost localSite localSource} {localStart : Endpoint localRead localTerm}
  {otherRead : CodeRead otherHost otherSite otherSource} {otherStart : Endpoint otherRead otherTerm}
  {localSub : Substitution localSite site} {otherSub : Substitution otherSite site}
  (localHead : HeadAlong read start localRead localStart localSub)
  (otherHead : HeadAlong read start otherRead otherStart otherSub)
  {localCall : JRead localHost localScope (center localRead localStart).start localMotive localMethod localEndpoint localPath}
  {otherCall : JRead otherHost otherScope (center otherRead otherStart).start otherMotive otherMethod otherEndpoint otherPath}
  (localChildren : ChildrenAlong (sub := localSub) call localCall)
  (otherChildren : ChildrenAlong (sub := otherSub) call otherCall)
  {T : Shape P.paths} (left : Morphism T localSite.input) (right : Morphism T otherSite.input)

/-- Both restrictions of one retained call name the same full argument
    whenever the two corner maps read the same original parameter. -/
theorem corner_name (first next : RepresentedProof read start call)
    (sameParameter : left.thenMap localSub.arity = right.thenMap otherSub.arity) :
    (left.thenMap (name localRead localStart localCall (restrictProof localHead localChildren first))).thenMap
        (liftBased localHead) =
      (right.thenMap (name otherRead otherStart otherCall (restrictProof otherHead otherChildren next))).thenMap
        (liftBased otherHead) := by
  have sameProof := proof_unique read start call first next
  have leftNames := congrArg left.thenMap (name_square localHead localChildren first)
  have rightNames := congrArg right.thenMap (name_square otherHead otherChildren next)
  have common := congrArg (fun parameter => parameter.thenMap (name read start call first)) sameParameter
  exact leftNames.trans (common.trans
    ((congrArg (fun proof => (right.thenMap otherSub.arity).thenMap (name read start call proof)) sameProof).trans rightNames.symm))

end Corner

end
end NatCubical.Glue.Sections.SignatureNativePrefixAddressedCallSharing
