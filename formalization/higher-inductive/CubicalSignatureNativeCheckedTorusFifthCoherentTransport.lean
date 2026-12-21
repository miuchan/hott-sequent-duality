import CubicalSignatureNativeCheckedTorusFifthModels
import CubicalSignatureNativeCheckedTorusFifthLocal
import CubicalSignatureNativeTorusDeclaredRelationCoherence

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthCoherentTransport

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term MemberAt)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive squareCode)
open SignatureNativeCheckedTorusFifthLocal (localScope prefixAt interpret Fifth)
open SignatureNativeTorusCheckedFillers (data)
open SignatureNativeTorusJTransport (loopName OriginalReads)
open SignatureNativeCheckedTorusProofNames (RawSectionAt)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeTorusActualMotive (checked_composition)
open SignatureNativeTorusSquareDecode (code_reads)
open SignatureNativeTorusJComposition (Site)
open SignatureNativeTorusDeclaredRelationCoherence (uniformProof declaredCylinder declaredCylinder_original_proof
  declaredCylinder_uniform_proof declaredCylinder_natural)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths)

universe u

noncomputable section

/-- The original two whole loops share the chosen relative display
    and its declared point. -/
structure Boundary (A : Context.{u}) where
  family : Fibrant.{u+1,u} A
  point : Map A family.family.total
  loop : Bool → Map A (paths family.family.total)

variable {A D : Context.{u}} {first : Boundary A} {last : Boundary D}

variable (geometry : Boundary A) {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)
  (chart : Map A scope.total)
  (family : (Russell.decodeFibrant reader.domain.name).reindex chart = geometry.family)

include family in
/-- The independently read code at the evaluated arity names the
    same chosen native display as the original Russell chart. -/
theorem family_exact :
    Russell.decodeFibrant (prefixAt chart reader).after.domain.name = geometry.family :=
  (congrArg Russell.decodeFibrant (prefixAt chart reader).code).trans
    ((Russell.decodeFibrant_reindex _ _).symm.trans family)

/-- Synchronize the three original operands with their geometric
    observations in an evaluated model. -/
structure Synchronous : Prop where
  point : (data (prefixAt chart reader).after).point.thenMap
    (readSame (family_exact geometry reader chart family).symm) = geometry.point
  loops : ∀ side, (loopName (prefixAt chart reader).after side).thenMap
    (applyPaths (readSame (family_exact geometry reader chart family).symm)) = geometry.loop side

/-- A strict geometric arrow with exact original operand reads. -/
structure Move (first : Boundary A) (last : Boundary D) where
  base : Map A D
  value : FamilyMap first.family.family.projection last.family.family.projection base
  point : first.point.thenMap value.value = base.thenMap last.point
  loops : ∀ side, (first.loop side).thenMap (applyPaths value.value) = base.thenMap (last.loop side)

private def retag {F F' : Fibrant.{u+1,u} A} {G G' : Fibrant.{u+1,u} D}
    (same : F = F') (next : G = G') {change : Map A D}
    (move : FamilyMap F'.family.projection G'.family.projection change) :
    FamilyMap F.family.projection G.family.projection change where
  value := ((readSame same.symm).thenMap move.value).thenMap (readSame next)
  over probe := by
    cases same
    cases next
    exact move.over probe

private theorem retag_retract {S : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G)
    (value : Map S F.family.total) :
    (value.thenMap (readSame same.symm)).thenMap (readSame same) = value := by
  cases same
  rfl

private theorem retag_path_retract {S : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G)
    (value : Map S (paths F.family.total)) :
    (value.thenMap (applyPaths (readSame same.symm))).thenMap (applyPaths (readSame same)) = value := by
  cases same
  rfl

private theorem transport_read {E F G H : Context.{u}}
    (start : Map A E) (finish : Map D F) (enter : Map E G) (into : Map F H) (leave : Map H F)
    (before : Map A G) (after : Map D H) (change : Map A D) (move : Map G H)
    (startReads : start.thenMap enter = before) (finishReads : finish.thenMap into = after)
    (reads : before.thenMap move = change.thenMap after)
    (retracts : (finish.thenMap into).thenMap leave = finish) :
    start.thenMap ((enter.thenMap move).thenMap leave) = change.thenMap finish :=
  (congrArg (fun name => name.thenMap (move.thenMap leave)) startReads).trans
    ((congrArg (fun name => name.thenMap leave) reads).trans
      ((congrArg (fun name => (change.thenMap name).thenMap leave) finishReads.symm).trans
        (congrArg change.thenMap retracts)))

section Transport

variable (f : Move first last) {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)
  (sourceChart : Map A scope.total) (targetChart : Map D scope.total)
  (sourceFamily : (Russell.decodeFibrant reader.domain.name).reindex sourceChart = first.family)
  (targetFamily : (Russell.decodeFibrant reader.domain.name).reindex targetChart = last.family)
  (source : Synchronous first reader sourceChart sourceFamily) (target : Synchronous last reader targetChart targetFamily)

private abbrev sourceRead := (prefixAt sourceChart reader).after
private abbrev targetRead := (prefixAt targetChart reader).after
private abbrev sourceEq := family_exact first reader sourceChart sourceFamily
private abbrev targetEq := family_exact last reader targetChart targetFamily

abbrev localArrow := retag (sourceEq reader sourceChart sourceFamily) (targetEq reader targetChart targetFamily) f.value

include source target in
theorem original_reads :
    OriginalReads (sourceRead reader sourceChart) (targetRead reader targetChart)
      (Map.identityMap A) f.base (localArrow f reader sourceChart targetChart sourceFamily targetFamily) where
  index := rfl
  point := transport_read _ _ _ _ _ first.point last.point f.base f.value.value source.point target.point f.point
    (retag_retract (targetEq reader targetChart targetFamily) (data (targetRead reader targetChart)).point)
  loops side := transport_read _ _ _ _ _ (first.loop side) (last.loop side) f.base (applyPaths f.value.value)
    (source.loops side) (target.loops side) (f.loops side)
    (retag_path_retract (targetEq reader targetChart targetFamily) (loopName (targetRead reader targetChart) side))

variable (converts : Reflexive host)

private def checkedAt {S E : Context.{u}} (chart : Map E scope.total) (loc : Map S E) :
    Site S where
  host := host
  scope := localScope chart
  reader := (prefixAt chart reader).after
  parameter := loc
  converts := converts
  checked side := Classical.choice (checked_composition _ side converts)

/-- Strict geometric preservation induces a map between the two
    actual checked J problems at the same exterior variable. -/
def checkedArrow :
    SignatureNativeTorusJComposition.Arrow
      (checkedAt reader converts sourceChart (Map.identityMap A))
      (checkedAt reader converts targetChart f.base) where
  base := f.base
  value := localArrow f reader sourceChart targetChart sourceFamily targetFamily
  reads := original_reads f reader sourceChart targetChart sourceFamily targetFamily source target

private def checkedProof {chart : Map A scope.total} (selected : Fifth chart host)
    {name : Term A russellUniverse.{u}} (checked : RawTerm.code host (localScope chart) squareCode = some name) :
    MemberAt name.name :=
  (congrArg Term.name (Option.some.inj (selected.local_checked.symm.trans checked))) ▸ selected.proof

abbrev sourceProof (raw : RawSectionAt reader sourceChart) :=
  let start := checkedAt reader converts sourceChart (Map.identityMap A)
  checkedProof (interpret sourceChart reader converts raw)
    (code_reads start.reader converts (start.checked false) (start.checked true))

abbrev target_checked :=
  let finish := checkedAt reader converts targetChart f.base
  code_reads finish.reader converts (finish.checked false) (finish.checked true)

/-- The two complete protected endpoint comparisons transport the
    actual checker-named proof to the selected target relation. -/
abbrev forward (raw : RawSectionAt reader sourceChart) :=
  uniformProof (checkedArrow f reader sourceChart targetChart sourceFamily targetFamily source target converts)
    (sourceProof reader sourceChart converts raw)

abbrev forwardComparison (raw : RawSectionAt reader sourceChart) {d : Nat} (probe : A.At d) :=
  declaredCylinder (checkedArrow f reader sourceChart targetChart sourceFamily targetFamily source target converts)
    (sourceProof reader sourceChart converts raw) probe

abbrev comparison_lower (raw : RawSectionAt reader sourceChart) {d : Nat} (probe : A.At d) :=
  declaredCylinder_original_proof
    (checkedArrow f reader sourceChart targetChart sourceFamily targetFamily source target converts)
    (sourceProof reader sourceChart converts raw) probe

abbrev comparison_upper (raw : RawSectionAt reader sourceChart) {d : Nat} (probe : A.At d) :=
  declaredCylinder_uniform_proof
    (checkedArrow f reader sourceChart targetChart sourceFamily targetFamily source target converts)
    (sourceProof reader sourceChart converts raw) probe

abbrev comparison_natural (raw : RawSectionAt reader sourceChart) {d e : Nat} (probe : A.At d)
    (sub : BoundSides.CubeSub d e) :=
  declaredCylinder_natural
    (checkedArrow f reader sourceChart targetChart sourceFamily targetFamily source target converts)
    (sourceProof reader sourceChart converts raw) probe sub

end Transport

section Native

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (display familyArrow firstLoop secondLoop point_natural firstLoop_natural
  secondLoop_path secondPath_natural)
open SignatureNativeCheckedPointedDisplays (point)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader chosen_family)
open SignatureNativeCodeLinePullbacks (readLine)
open BoundSides (CubeSub)

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : SignatureNativePrefixLexicalSites.Site P.paths scope) (host : Host.{u}) (converts : Reflexive host)

private abbrev Models := (installed site host converts).models.Obj

set_option maxHeartbeats 750000

private abbrev arguments (X : Models site host converts) := site.input.space (display site host converts X).old

private abbrev nativeLoop (X : Models site host converts) (side : Bool) :
    Map (arguments site host converts X) (paths (display site host converts X).total) :=
  if side then (secondLoop site host converts X).pathMap else (firstLoop site host converts X).pathMap

/-- The first four actual declarations give the common native
    display, point and complete signed loops. -/
def nativeBoundary (X : Models site host converts) : Boundary (arguments site host converts X) where
  family := (display site host converts X).family
  point := point site host X.old.old
  loop := nativeLoop site host converts X

variable {X Y : Models site host converts}
  (f : (installed site host converts).models.Hom X Y)

private abbrev nativeChange := site.input.change (familyArrow site host converts f).old

private theorem native_loop (side : Bool) :
    (nativeLoop site host converts X side).thenMap (applyPaths (familyArrow site host converts f).value.value) =
      (nativeChange site host converts f).thenMap (nativeLoop site host converts Y side) := by
  cases side
  · apply Map.equal_of_apply_eq
    intro d probe
    exact (congrArg (fun name => (readLine name).value probe) (firstLoop_natural site host converts f)).trans
      (congrArg (fun base => (firstLoop site host converts Y).line.apply
        (base, Quot.mk CubeEquivalent (fun _ => .literal 0 true)))
        ((nativeChange site host converts f).natural probe CubeSub.weaken).symm)
  · exact (congrArg (fun name => name.thenMap (applyPaths (familyArrow site host converts f).value.value))
      (secondLoop_path site host converts X)).trans
      ((secondPath_natural site host converts f).trans
        (congrArg (nativeChange site host converts f).thenMap (secondLoop_path site host converts Y).symm))

/-- A strict four-model arrow acts by the real model map and changes
    the exterior variables by its evaluated arity map. -/
def nativeMove : Move (nativeBoundary site host converts X) (nativeBoundary site host converts Y) where
  base := nativeChange site host converts f
  value := (familyArrow site host converts f).value
  point := point_natural site host converts f
  loops := native_loop site host converts f

abbrev nativeSynchronous (X : Models site host converts) :=
  Synchronous (nativeBoundary site host converts X) (checkedReader site host converts)
    (actualChart site host converts X) (chosen_family site host converts X)

variable (source : nativeSynchronous site host converts X) (target : nativeSynchronous site host converts Y)
  (raw : RawSectionAt (checkedReader site host converts) (actualChart site host converts X))

/-- Transport the actual fifth checker result along a strict arrow
    once the original point and two loop reads have synchronized. -/
abbrev nativeForward :=
  forward (nativeMove site host converts f) (checkedReader site host converts)
    (actualChart site host converts X) (actualChart site host converts Y)
    (chosen_family site host converts X) (chosen_family site host converts Y)
    source target converts raw

abbrev nativeForwardComparison {d : Nat} (probe : (arguments site host converts X).At d) :=
  forwardComparison (nativeMove site host converts f) (checkedReader site host converts)
    (actualChart site host converts X) (actualChart site host converts Y)
    (chosen_family site host converts X) (chosen_family site host converts Y)
    source target converts raw probe

end Native

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthCoherentTransport
