import CubicalSignatureNativeRawMemberCarrierBridge

namespace NatCubical.Glue.Sections.SignatureNativeRawAutomaticDomains

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism indices projection)
open SignatureNativePrefixArityLimits (endpointMorphism productProjection left right)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeDependentSortDisplays (classify)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawMemberSlotEnvironment (Slots)
open SignatureNativeRawMemberCarrierBridge (Domains MatchingDomain selectDomain toMember)
open SignatureNativeRawCapturedApplications (Operands)
open SignatureNativeCheckedTapeBoundaryReplay (Replay)
open SignatureNativeRawTapeCompiler (Tape)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

private def finiteCoordinates (J : Type u) : List J := by
  classical
  exact if covered : ∃ order : List J, ∀ j, j ∈ order then Classical.choose covered else []

theorem finiteCoordinates_mem {J : Type u} (order : List J) (covers : ∀ j, j ∈ order) (j : J) :
    j ∈ finiteCoordinates J := by
  classical
  let existsOrder : ∃ names : List J, ∀ coord, coord ∈ names := ⟨order, covers⟩
  simpa only [finiteCoordinates, dite_eq_left existsOrder] using (Classical.choose_spec existsOrder j)

/-- Read native index maps directly from the derivation of the current
    arity. They are genuine morphisms of evaluated shapes, including
    their action on the original model paths. -/
def indexCandidates {S : Shape P.paths} (generated : Generated P.paths S) :
    List (Morphism S (indices P.paths)) := by
  induction generated with
  | index => exact [Morphism.id _]
  | total => exact [projection P.paths]
  | fixed _ => exact []
  | @paths S _ body =>
    exact body.map (endpointMorphism S false).thenMap ++ body.map (endpointMorphism S true).thenMap
  | @products J part _ entries =>
    exact (finiteCoordinates J).flatMap fun slot => (entries slot).map (productProjection part slot).thenMap
  | @compatible A D E l r _ _ _ first last common =>
    exact first.map (left l r).thenMap ++ last.map (right l r).thenMap ++
      common.map ((left l r).thenMap l).thenMap
  | table _ _ _ _ => exact []
  | @guard S _ parameter face _ body => exact body.map (guardInclusion S parameter face).thenMap

/-- A finitely covered product contributes each actual coordinate's
    native index candidates, including dependent lexical arities. -/
theorem product_index {J : Type u} {part : J → Shape P.paths}
    (entries : ∀ j, Generated P.paths (part j))
    (order : List J) (covers : ∀ j, j ∈ order) (slot : J)
    {index : Morphism (part slot) (indices P.paths)} (present : index ∈ indexCandidates (entries slot)) :
    (productProjection part slot).thenMap index ∈ indexCandidates (.products part entries) := by
  exact List.mem_flatMap.mpr ⟨slot, finiteCoordinates_mem order covers slot, List.mem_map.mpr ⟨index, present, rfl⟩⟩

/-- The actual external opening retains every old candidate by its
    evaluated first projection. -/
theorem external_index (domain : Fibrant.{u+1,u} scope.base)
    {index : Morphism site.input (indices P.paths)} (present : index ∈ indexCandidates site.generated) :
    (SignatureNativePrefixExternalBindings.oldInput site.parameter domain).thenMap index ∈
      indexCandidates (site.externalBinder domain).generated :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨index, present, rfl⟩))

/-- The actual recursive opening retains every earlier candidate and
    includes the index of the selected bound member. -/
theorem positive_index {written : RawTerm} (domain : CodeRead host site written)
    {index : Morphism site.input (indices P.paths)} (present : index ∈ indexCandidates site.generated) :
    (site.selectedOld domain.index).thenMap index ∈
      indexCandidates (site.positiveBinder domain.code domain.index domain.agrees).generated :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨index, present, rfl⟩))

private def atIndex {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope source = some code)
    (index : Morphism site.input (indices P.paths)) : Option (CodeRead host site source) := by
  classical
  exact if agrees : ∀ X, (site.chart X).thenMap code.name = (index.map X).thenMap (classify (P.carrier.obj X)) then
    some ⟨code, checked, index, agrees⟩
  else none

/-- Read the original checked code at every matching native index.
    Consumers can continue past an index whose operand geometry fails. -/
def checkedDomainsAtIndices {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope source = some code) (candidates : List (Morphism site.input (indices P.paths))) :
    List (CodeRead host site source) :=
  candidates.filterMap (atIndex checked)

theorem mem_checkedDomainsAtIndices {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope source = some code) (candidates : List (Morphism site.input (indices P.paths)))
    (found : CodeRead host site source) : found ∈ checkedDomainsAtIndices checked candidates ↔ found.index ∈ candidates := by
  classical
  constructor
  · intro read
    obtain ⟨index, present, selected⟩ := List.mem_filterMap.mp read
    unfold atIndex at selected
    split at selected
    · exact (congrArg CodeRead.index (Option.some.inj selected)) ▸ present
    · cases selected
  · intro present
    have exactCode := Option.some.inj (checked.symm.trans found.checked)
    subst code
    apply List.mem_filterMap.mpr
    refine ⟨found.index, present, ?_⟩
    simp only [atIndex, dite_eq_left found.agrees]

/-- The actual checked code supplies the source term. A candidate native
    index is retained only if the entire interpreted classifier agrees. -/
def domainsAtIndices {source : RawTerm} (meaning : Meaning host site source)
    (candidates : List (Morphism site.input (indices P.paths))) : Domains host site :=
  (checkedDomainsAtIndices meaning.checked candidates).map fun read => ⟨source, read⟩

abbrev domainsFor {source : RawTerm} (meaning : Meaning host site source) : Domains host site :=
  domainsAtIndices meaning (indexCandidates site.generated)

theorem domainsAtIndices_complete {source : RawTerm} (meaning : Meaning host site source)
    {candidates : List (Morphism site.input (indices P.paths))}
    {index : Morphism site.input (indices P.paths)} (candidate : index ∈ candidates)
    (agrees : ∀ X, (site.chart X).thenMap meaning.code.name = (index.map X).thenMap (classify (P.carrier.obj X))) :
    ⟨source, meaning.code, meaning.checked, index, agrees⟩ ∈ domainsAtIndices meaning candidates :=
  List.mem_map.mpr ⟨⟨meaning.code, meaning.checked, index, agrees⟩,
    (mem_checkedDomainsAtIndices meaning.checked candidates _).mpr candidate, rfl⟩

theorem domainsFor_complete {source : RawTerm} (meaning : Meaning host site source)
    {index : Morphism site.input (indices P.paths)} (candidate : index ∈ indexCandidates site.generated)
    (agrees : ∀ X, (site.chart X).thenMap meaning.code.name = (index.map X).thenMap (classify (P.carrier.obj X))) :
    ⟨source, meaning.code, meaning.checked, index, agrees⟩ ∈ domainsFor meaning :=
  domainsAtIndices_complete meaning candidate agrees

/-- Assemble the known domains directly from all current checked code
    slots and retained declared member types. -/
def automaticDomains (codes : CodeSlots host site) (members : Slots host site) : Domains host site :=
  (List.range scope.locals.length).flatMap fun address =>
    ((codes.variableAt address).map (fun read => domainsFor read.tree.evaluate)).getD [] ++
      ((members.memberAt address).map (fun old => domainsFor old.type)).getD []

/-- No explicit domain table is needed at a reached variable site. Its
    original code is checked against the typed indices of that arity,
    and the bridge then checks the whole stored section geometry. -/
def variableAtIndices (slots : Slots host site) (candidates : List (Morphism site.input (indices P.paths))) :
    (source : RawTerm) → Option (Member host site source)
  | .variable address =>
    (slots.memberAt address).bind fun old =>
      (selectDomain old (domainsAtIndices old.type candidates)).map fun found => toMember old found.code found.fits
  | _ => none

abbrev automaticVariable (slots : Slots host site) :=
  variableAtIndices slots (indexCandidates site.generated)

theorem variableAtIndices_replays (slots : Slots host site) {address : Nat}
    {old : MemberRead host site (.variable address)} (stored : slots.memberAt address = some old)
    {candidates : List (Morphism site.input (indices P.paths))}
    {selected : MatchingDomain old} (matched : selectDomain old (domainsAtIndices old.type candidates) = some selected) :
    variableAtIndices slots candidates (.variable address) = some (toMember old selected.code selected.fits) := by
  rw [variableAtIndices, stored, Option.bind_some, matched, Option.map_some]

theorem automaticVariable_replays (slots : Slots host site) {address : Nat}
    {old : MemberRead host site (.variable address)} (stored : slots.memberAt address = some old)
    {selected : MatchingDomain old} (matched : selectDomain old (domainsFor old.type) = some selected) :
    automaticVariable slots (.variable address) = some (toMember old selected.code selected.fits) :=
  variableAtIndices_replays slots stored matched

theorem automaticVariable_complete (slots : Slots host site) {address : Nat}
    {old : MemberRead host site (.variable address)} (stored : slots.memberAt address = some old)
    {index : Morphism site.input (indices P.paths)} (candidate : index ∈ indexCandidates site.generated)
    (agrees : ∀ X, (site.chart X).thenMap old.type.code.name = (index.map X).thenMap (classify (P.carrier.obj X)))
    (fits : SignatureNativeRawMemberCarrierBridge.Fits old
      (⟨old.type.code, old.type.checked, index, agrees⟩ : CodeRead host site old.typeSource)) :
    ∃ selected : MatchingDomain old,
      automaticVariable slots (.variable address) = some (toMember old selected.code selected.fits) := by
  obtain ⟨selected, found⟩ := SignatureNativeRawMemberCarrierBridge.selectDomain_complete old
    (domainsFor_complete old.type candidate agrees) fits
  exact ⟨selected, automaticVariable_replays slots stored found⟩

/-- Reuse the actual member state and synthesize the domain locally. -/
def operands (atSite : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope},
    CodeSlots host site → Slots host site) : Operands B host :=
  fun codes => automaticVariable (atSite codes)

section Replay

variable {Q : Prefix B} {final : Scope.{u}} {finish : Site Q.paths final}

/-- Transport an earlier index expression by the actual evaluated arity
    of the installed suffix and the original native index of that suffix. -/
def transportedIndex (replay : Replay site finish) (index : Morphism site.input (indices P.paths)) :
    Morphism finish.input (indices Q.paths) :=
  replay.comparison.arity.thenMap (replay.coordinates.index ▸ replay.restriction.morphism index)

private theorem castMap {S T U V : Shape Q.paths} (alignment : U = V)
    (prior : Morphism S T) (next : Morphism T U) (X : Q.models.Obj) :
    HEq ((prior.thenMap (alignment ▸ next)).map X) ((prior.map X).thenMap (next.map X)) := by
  cases alignment
  rfl

/-- A transported index first reads the installed arity and then the
    actual old index. The transport only identifies the native sorts. -/
theorem transportedIndex_reads (replay : Replay site finish)
    (index : Morphism site.input (indices P.paths)) (X : Q.models.Obj) :
    HEq ((transportedIndex replay index).map X)
      ((replay.comparison.arity.map X).thenMap (index.map (replay.restriction.functor.obj X))) :=
  castMap replay.coordinates.index replay.comparison.arity (replay.restriction.morphism index) X

def carriedIndices (replay : Replay site finish) : List (Morphism finish.input (indices Q.paths)) :=
  (indexCandidates finish.generated) ++ (indexCandidates site.generated).map (transportedIndex replay)

theorem carriedIndices_mem (replay : Replay site finish)
    {index : Morphism site.input (indices P.paths)} (present : index ∈ indexCandidates site.generated) :
    transportedIndex replay index ∈ carriedIndices replay :=
  List.mem_append_right _ (List.mem_map.mpr ⟨index, present, rfl⟩)

/-- Check the reached code itself against both new and retained indices.
    No relation between classifiers is inferred from shape transport. -/
def carriedDomains (replay : Replay site finish) {source : RawTerm} (meaning : Meaning host finish source) :
    Domains host finish :=
  domainsAtIndices meaning (carriedIndices replay)

theorem carriedDomains_complete (replay : Replay site finish) {source : RawTerm} (meaning : Meaning host finish source)
    {index : Morphism site.input (indices P.paths)} (present : index ∈ indexCandidates site.generated)
    (agrees : ∀ X, (finish.chart X).thenMap meaning.code.name =
      ((transportedIndex replay index).map X).thenMap (classify (Q.carrier.obj X))) :
    ⟨source, meaning.code, meaning.checked, transportedIndex replay index, agrees⟩ ∈ carriedDomains replay meaning :=
  domainsAtIndices_complete meaning (carriedIndices_mem replay present) agrees

/-- The fixed reached scope can recover variable operands from its
    installed tape, including the structurally visible earlier indices. -/
abbrev variableAfterTape {written : List SignatureKaposiKovacsSyntax.RawType}
    (tape : Tape host site written finish) (slots : Slots host finish) :=
  variableAtIndices slots (carriedIndices tape.replay)

theorem variableAfterTape_complete {written : List SignatureKaposiKovacsSyntax.RawType}
    (tape : Tape host site written finish) (slots : Slots host finish)
    {address : Nat} {old : MemberRead host finish (.variable address)}
    (stored : slots.memberAt address = some old)
    {index : Morphism site.input (indices P.paths)} (present : index ∈ indexCandidates site.generated)
    (agrees : ∀ X, (finish.chart X).thenMap old.type.code.name =
      ((transportedIndex tape.replay index).map X).thenMap (classify (Q.carrier.obj X)))
    (fits : SignatureNativeRawMemberCarrierBridge.Fits old
      (⟨old.type.code, old.type.checked, transportedIndex tape.replay index, agrees⟩ :
        CodeRead host finish old.typeSource)) :
    ∃ selected : MatchingDomain old,
      variableAfterTape tape slots (.variable address) = some (toMember old selected.code selected.fits) := by
  obtain ⟨selected, found⟩ := SignatureNativeRawMemberCarrierBridge.selectDomain_complete old
    (carriedDomains_complete tape.replay old.type present agrees) fits
  exact ⟨selected, variableAtIndices_replays slots stored found⟩

end Replay

end
end NatCubical.Glue.Sections.SignatureNativeRawAutomaticDomains
