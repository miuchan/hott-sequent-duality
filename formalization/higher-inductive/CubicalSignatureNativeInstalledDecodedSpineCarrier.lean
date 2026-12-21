import CubicalSignatureNativeInstalledDecodedSpines

namespace NatCubical.Glue.Sections.SignatureNativeInstalledDecodedSpineCarrier

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism totals)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativeRawTapeCompiler (Head)
open SignatureNativeInstalledUniverseSpines (Cursor Operand Operands apply parse parse_exact parse_apply)
open SignatureNativeFreshPositiveUniverseTape (Route)
open SignatureNativePrefixTermExpressions (Member nativeObservation)
open SignatureNativeDependentSortDisplays (pack fibrant)
open SignatureNativeMixedHeadInstallation (freshGraph)
open SignatureNativeInstalledDecodedSpines
  (Program Entry Functions reachedRestriction finalArity LexicalMember Observes result_payload ResultName ResultNames PreservesCarrier
    specializeProgram checkApplication checkApplication_replays)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixNativePullbackDisplays (meaning meaningPullback)
open SignatureNativePrefixEvaluatedFibreLifts (lift lift_parameter lift_payload)
open SignatureNativePrefixEndpointTotals (projection)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawMemberCarrierBridge (Fits MatchingDomain selectDomain selectDomain_complete)
open SignatureNativeRawAutomaticDomains (domainsAtIndices domainsAtIndices_complete)

universe u

noncomputable section

variable {B : Context.{u}} {P Q R : Prefix B}

private theorem move_morphism_map {S A D : Shape Q.paths} (same : A = D) (move : Morphism S A) (X : Q.models.Obj) :
    (show Morphism S D from same ▸ move).map X = (congrArg (fun shape => shape.space X) same) ▸ move.map X := by
  cases same
  rfl

private def observeCarrier (model : (SignatureNativeDependentSorts.category B).Obj) :
    Map model.total.family.total Russell.decoded.total :=
  (pack model).thenMap (Russell.classifyTotal (fibrant model)).value

private theorem observe_transport {D : Context.{u}} {first last : (SignatureNativeDependentSorts.category B).Obj}
    (same : first = last) (move : Map D first.total.family.total) :
    (show Map D last.total.family.total from (congrArg (fun model => model.total.family.total) same) ▸ move).thenMap
      (observeCarrier last) = move.thenMap (observeCarrier first) := by
  cases same
  rfl

/-- Moving the strict native term along this ancestry leaves its
    observation in the universal decoded family unchanged. -/
theorem observes_restriction {restriction : Restriction P Q} (coordinates : restriction.Coordinates)
    (carrier : PreservesCarrier restriction) {S : Shape Q.paths}
    (old : Morphism S (restriction.shape (totals P.paths))) (X : Q.models.Obj) :
    ((show Morphism S (totals Q.paths) from coordinates.total ▸ old).map X).thenMap (nativeObservation (P := Q) X) =
      (old.map X).thenMap (nativeObservation (P := P) (restriction.functor.obj X)) := by
  rw [move_morphism_map coordinates.total old X]
  exact observe_transport (carrier X) (old.map X)

section Applied

variable {host : Host.{u}} {scope current : Scope.{u}} {site : Site P.paths scope} {finish : Site Q.paths current}
  {written : RawType} (program : Program host site written) (route : Route program.head.bound finish)
  (reached : Cursor (reachedRestriction program route) program.terminal finish)

def carrierResult : Morphism finish.input (totals Q.paths) :=
  route.coordinates.total ▸ (finalArity program route reached).thenMap (route.restriction.morphism program.nativeResult)

theorem carrierResult_observes (carrier : PreservesCarrier route.restriction) (X : Q.models.Obj) :
    ((carrierResult program route reached).map X).thenMap (nativeObservation (P := Q) X) =
      ((finalArity program route reached).map X).thenMap
        (((SignatureNativePrefixProductSpineSections.applyGraph program.steps (route.restriction.functor.obj X).old
          (freshGraph program.lowered (route.restriction.functor.obj X))).value).thenMap
            (Russell.decoded.reindexFamilyMap program.code.code.name).value) :=
  (observes_restriction route.coordinates carrier _ X).trans
    (congrArg ((finalArity program route reached).map X).thenMap
      (program.generic_payload (route.restriction.functor.obj X)).symm)

variable {source : RawTerm} (lexical : LexicalMember host current source)

/-- The same checked result has a full native carrier reading. This form
    can serve as an operand of another installed positive application. -/
def toCarrier (carrier : PreservesCarrier route.restriction)
    (agrees : Observes program route reached lexical) : Member host finish source where
  lexical := lexical.inferred
  checked := lexical.checked
  code := lexical.code
  member := lexical.member
  erased := lexical.erased
  native := carrierResult program route reached
  reads X := (agrees X).trans ((result_payload program route reached X).trans
    (carrierResult_observes program route reached carrier X).symm)

end Applied

section MemberSection

open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixNativePullbackDisplays (NativePullback endpoint motion)

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}
  (member : Member host site source) (named : ResultName host scope member.code)

private theorem code_names (X : P.models.Obj) :
    (site.chart X).thenMap named.code.name =
      (member.index.map X).thenMap (SignatureNativeDependentSortDisplays.classify (P.carrier.obj X)) :=
  (congrArg (site.chart X).thenMap named.exactName).trans (member.reads_code X)

private abbrev display := meaningPullback site named.code named.checked member.index (code_names member named)

private def carrierSection := lift (display member named).cartesian (Morphism.id _) member.native (Morphism.ext rfl)

/-- Interpret a checked native carrier member by the canonical display at
    its actual index and retain the complete section. -/
def memberRead : MemberRead host site source where
  typeSource := named.source
  type := meaning site named.code named.checked member.index (code_names member named)
  paths := (display member named).motion
  sectionRead := ⟨⟨member.lexical, member.checked, member.code, member.member, member.erased, carrierSection member named,
    fun X => by
      have kept := congrArg (fun map => map.map X)
        (lift_payload (display member named).cartesian (Morphism.id _) member.native (Morphism.ext rfl))
      exact (member.reads X).trans
        ((congrArg (fun map => map.thenMap (nativeObservation (P := P) X)) kept.symm).trans
          (congrArg ((carrierSection member named).map X).thenMap ((display member named).payload X)))⟩,
    lift_parameter (display member named).cartesian _ _ _⟩

def resultCode : CodeRead host site named.source :=
  ⟨named.code, named.checked, member.index, code_names member named⟩

private theorem motion_retag {E F : SignatureNativePrefixCodeLineModels.Endpoint site.input}
    (same : E = F) (display : NativePullback member.index E) :
    HEq (NativePullback.retag member.index same display).motion display.motion := by
  cases same
  rfl

/-- The canonical result matches the exact active carrier index required
    by the positive-spine operand reader. -/
theorem memberRead_fits : Fits (memberRead member named) (resultCode member named) := by
  let names := code_names member named
  let classifies := fun X =>
    (SignatureNativeCodeLineGeometry.classify_reindex (fibrant (P.carrier.obj X)) (member.index.map X)).trans (names X).symm
  let same := Action.ofEndpoint_exact site (endpoint member.index) classifies
  exact ⟨same, motion_retag member same.symm (SignatureNativePrefixNativePullbackDisplays.actual member.index)⟩

/-- The automatic positive operand selector finds this result at the
    exact dependent index carried by the native member. -/
theorem memberRead_selects : ∃ selected : MatchingDomain (memberRead member named),
    selectDomain (memberRead member named)
      (domainsAtIndices (memberRead member named).type [member.index]) = some selected := by
  have candidate : (⟨named.source, resultCode member named⟩ : (raw : RawTerm) × CodeRead host site raw) ∈
      domainsAtIndices (memberRead member named).type [member.index] :=
    domainsAtIndices_complete (memberRead member named).type (List.mem_singleton_self _) (code_names member named)
  exact selectDomain_complete _ candidate (memberRead_fits member named)

end MemberSection

section Read

variable {host : Host.{u}} {scope current : Scope.{u}} {site : Site P.paths scope} {finish : Site Q.paths current}
  {written : RawType} (program : Program host site written) (route : Route program.head.bound finish)
  (carrier : PreservesCarrier route.restriction) (base : Map current.base scope.base)
  (operands : Operands host finish) (names : ResultNames host current) (slot : Nat) (arguments : List Operand)

/-- Read a decoded call into the canonical display of its selected
    active carrier index, for use by a subsequent positive call. -/
def readStrictProgram : Option (MemberRead host finish (apply (.variable slot) arguments)) :=
  (checkApplication program route base operands slot arguments).bind fun ⟨reached, lexical, observed⟩ =>
    (names lexical.code).map fun named => memberRead (toCarrier program route reached lexical carrier observed) named

theorem readStrictProgram_replays {reached : Cursor (reachedRestriction program route) program.terminal finish}
    {lexical : LexicalMember host current (apply (.variable slot) arguments)}
    (selected : specializeProgram program route base operands arguments = some reached)
    (observed : Observes program route reached lexical) (named : ResultName host current lexical.code)
    (resultNamed : names lexical.code = some named) :
    readStrictProgram program route carrier base operands names slot arguments =
      some (memberRead (toCarrier program route reached lexical carrier observed) named) := by
  rw [readStrictProgram, checkApplication_replays program route reached base operands slot arguments selected observed,
    Option.bind_some]
  change (names lexical.code).map (fun name => memberRead (toCarrier program route reached lexical carrier observed) name) = _
  rw [resultNamed]
  rfl

theorem readStrictProgram_certifies {accepted : MemberRead host finish (apply (.variable slot) arguments)}
    (found : readStrictProgram program route carrier base operands names slot arguments = some accepted) :
    ∃ (member : Member host finish (apply (.variable slot) arguments)) (named : ResultName host current member.code),
      accepted = memberRead member named ∧ Fits accepted (resultCode member named) := by
  unfold readStrictProgram at found
  obtain ⟨⟨reached, lexical, observed⟩, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨named, _, same⟩ := Option.map_eq_some_iff.mp found
  subst accepted
  exact ⟨_, named, rfl, memberRead_fits _ named⟩

end Read

end
end NatCubical.Glue.Sections.SignatureNativeInstalledDecodedSpineCarrier

namespace NatCubical.Glue.Sections.SignatureNativeInstalledDecodedSpines

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeInstalledUniverseSpines (Operand Operands apply parse parse_exact parse_apply)
open SignatureNativeInstalledDecodedSpineCarrier (readStrictProgram memberRead resultCode readStrictProgram_certifies)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativeRawMemberCarrierBridge (Fits)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

def Entry.readStrict (entry : Entry host site) (operands : Operands host site) (names : ResultNames host scope)
    (slot : Nat) (arguments : List Operand) : Option (MemberRead host site (apply (.variable slot) arguments)) :=
  readStrictProgram entry.program entry.route entry.carrier entry.base operands names slot arguments

/-- The existing decoded table reads the checked result in the active
    carrier coordinates used by the positive operand selector. -/
def Functions.readStrictWith (functions : Functions host site) (operands : Operands host site) (names : ResultNames host scope)
    (source : RawTerm) : Option (MemberRead host site source) :=
  (parse source).attach.bind fun chosen =>
    match chosen.val.2 with
    | [] => none
    | _ :: _ =>
      (functions.atAddress chosen.val.1).bind fun entry =>
        (entry.readStrict operands names chosen.val.1 chosen.val.2).map fun accepted =>
          (parse_exact chosen.property) ▸ accepted

theorem Functions.readStrictWith_empty (operands : Operands host site) (names : ResultNames host scope) (source : RawTerm) :
    (Functions.empty host site).readStrictWith operands names source = none := by
  unfold Functions.readStrictWith
  cases (parse source).attach with
  | none => rfl
  | some selected =>
    obtain ⟨⟨slot, arguments⟩, parsed⟩ := selected
    cases arguments <;> rfl

theorem Functions.readStrictWith_replays (functions : Functions host site) (operands : Operands host site)
    (names : ResultNames host scope) (slot : Nat) (first : Operand) (rest : List Operand) {entry : Entry host site}
    (stored : functions.atAddress slot = some entry)
    {accepted : MemberRead host site (apply (.variable slot) (first :: rest))}
    (selected : entry.readStrict operands names slot (first :: rest) = some accepted) :
    functions.readStrictWith operands names (apply (.variable slot) (first :: rest)) = some accepted := by
  unfold Functions.readStrictWith
  rw [Option.attach_eq_some _ ⟨(slot, first :: rest), parse_apply slot (first :: rest)⟩, Option.bind_some]
  change ((functions.atAddress slot).bind fun found => (found.readStrict operands names slot (first :: rest)).map
    (fun value => (parse_exact (parse_apply slot (first :: rest))) ▸ value)) = some accepted
  rw [stored, Option.bind_some, selected, Option.map_some]

theorem Functions.readStrictWith_certifies (functions : Functions host site) (operands : Operands host site)
    (names : ResultNames host scope) {source : RawTerm} {accepted : MemberRead host site source}
    (selected : functions.readStrictWith operands names source = some accepted) :
    ∃ (member : Member host site source) (named : ResultName host scope member.code),
      accepted = memberRead member named ∧ Fits accepted (resultCode member named) := by
  unfold Functions.readStrictWith at selected
  obtain ⟨⟨⟨slot, arguments⟩, parsed⟩, _, selected⟩ := Option.bind_eq_some_iff.mp selected
  cases arguments with
  | nil => cases selected
  | cons first rest =>
    obtain ⟨entry, _, selected⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨applied, read, exactSource⟩ := Option.map_eq_some_iff.mp selected
    have agrees := parse_exact parsed
    cases agrees
    subst accepted
    exact readStrictProgram_certifies entry.program entry.route entry.carrier entry.base operands names slot (first :: rest) read

end
end NatCubical.Glue.Sections.SignatureNativeInstalledDecodedSpines
