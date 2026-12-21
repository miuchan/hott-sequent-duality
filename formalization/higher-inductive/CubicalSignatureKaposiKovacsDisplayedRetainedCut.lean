import CubicalSignatureKaposiKovacsDisplayedComputedProductOrigin

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope RawTerm Host ExternalTheory)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedExternal (retain smallProduct sourceArgument)
open SignatureKaposiKovacsDisplayedVaryingJ (promoteWitness)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {E : Context.{u}}
  {over : Map E scope.total} {function : RawTerm} {token : Nat} {origin : ProductOrigin host}
  {selected : Reading host over function} (keep : CoreProductResidual selected origin)
  {external : Fibrant.{u+1,u} scope.base} (supplied : Argument external)
  (fits : external.reindex scope.parameters = (smallProduct origin.body.code).domain.reindex keep.native)

namespace RetainedCut

abbrev original := smallProduct (domain := origin.domain) origin.body.code

abbrev head : Host.ComputedProductHead scope :=
  ⟨origin.scope.total, original (origin := origin), keep.native⟩

def argument : Argument ((original (origin := origin)).domain.reindex keep.native) :=
  fits ▸ ExternalTheory.pullArgument scope.parameters supplied

abbrev bodySite := (original (origin := origin)).originalArgument keep.native (argument keep supplied fits)

abbrev code := (argument keep supplied fits).term.name.thenMap ((original (origin := origin)).reindex keep.native).body.name

abbrev member := (original (origin := origin)).applyAlong keep.native keep.originalMember (argument keep supplied fits)

variable (chosen : Argument origin.domain)
  (nativeRead : bodySite keep supplied fits =
    keep.native.thenMap (sourceArgument origin.scope origin.domain chosen).term.name)

include nativeRead in
theorem selectedArgument :
    (keep.selection.bodyParameter chosen).thenMap (retain origin.scope origin.domain origin.over).value =
      over.thenMap (bodySite keep supplied fits) :=
  (keep.argument_reads chosen).trans (congrArg over.thenMap nativeRead.symm)

include nativeRead in
theorem result_code :
    keep.selection.resultName chosen = over.thenMap (code keep supplied fits) :=
  congrArg (fun map => map.thenMap origin.body.code.name) (selectedArgument keep supplied fits chosen nativeRead)

include nativeRead in
theorem result_member :
    keep.selection.bodyValue chosen =
      (keep.selection.resultDomain chosen (member keep supplied fits)
        (result_code keep supplied fits chosen nativeRead)).universal :=
  retained_native_universal origin.over origin.domain origin.body.code origin.body.witness keep.selection.value
    keep.selection.displayed chosen over keep.native keep.originalMember (argument keep supplied fits)
    (selectedArgument keep supplied fits chosen nativeRead) keep.function_reads

theorem checked_native
    (retained : RawTerm.readComputedProduct host scope function = some (head keep))
    (first : RawTerm.elaborate host scope function = some (.core (.member selected.ordinaryCode selected.ordinaryMember)))
    (missing : host.smallApplyWithOrigin scope (.core (.member selected.ordinaryCode selected.ordinaryMember)) token = none)
    (chosenRead : host.external.term scope.base token = some ⟨external, supplied⟩) :
    RawTerm.elaborate host scope (.infinitaryApply function token) =
      some (.core (.member (code keep supplied fits) (member keep supplied fits))) :=
  RawTerm.infinitary_apply_of_computed host scope first missing
    (host.smallApplyComputed_replays scope selected.ordinaryMember (fun _ => RawTerm.readComputedProduct host scope function)
      (head keep) retained keep.code_exact.symm supplied chosenRead fits)

variable (checked : RawTerm.elaborate host scope (.infinitaryApply function token) =
    some (.core (.member (code keep supplied fits) (member keep supplied fits))))

def displayed : Reading host over (.infinitaryApply function token) :=
  keep.selection.result chosen (member keep supplied fits) (result_code keep supplied fits chosen nativeRead)
    checked (result_member keep supplied fits chosen nativeRead)

theorem displayed_reads (chosenRead : host.external.term origin.scope.base token = some ⟨origin.domain, chosen⟩) :
    keep.selection.readApplication token = some (displayed keep supplied fits chosen nativeRead checked) :=
  keep.selection.readApplication_replays chosen chosenRead (member keep supplied fits) checked
    (result_code keep supplied fits chosen nativeRead) (result_member keep supplied fits chosen nativeRead)

theorem displayed_selected :
    selectedPredicate (displayed keep supplied fits chosen nativeRead checked) =
      (keep.selection.bodyParameter chosen).thenMap (promoteWitness origin.body.witness) :=
  Selection.result_selectedPredicate keep.selection chosen (member keep supplied fits)
    (result_code keep supplied fits chosen nativeRead) checked (result_member keep supplied fits chosen nativeRead)

end RetainedCut

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedInfinitaryCodes
