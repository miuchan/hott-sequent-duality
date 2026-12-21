import CubicalSignatureNativeCheckedPathInputProofBridge

namespace NatCubical.Glue.Sections.SignatureNativeCheckedPathInputBridge

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawTerm)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDecodedFields (Decoded Field)
open SignatureNativeMemberPathTraceMaps (Realization beforePath pathDomain pathCode)
open SignatureNativeCheckedPathInputSyntax (resultCode resultCode_name)
open SignatureNativeRecursiveLoopCell (Index Total)
open SignatureNativeDependentSorts (Model)
open SignatureNativeDependentSortDisplays (fibrant classify decode_classify pack unpack pack_unpack unpack_pack pack_projection)
open SignatureNativePathInputRule (input evaluatedModel evaluateCube evaluateCube_map nameInput)
open SignatureNativeCheckedPathInputProofBridge (realized_cast_apply line_reads sample_parameter)
open SignatureNativeCheckedPathInputRule (decodedProof operand operands line)
open SignatureNativeCheckedPathInputApplication
  (proofLine evaluate evaluate_at resultMember body result result_reads checked callScope writtenCall)

universe u

noncomputable section

private abbrev pathProjection (B : Context.{u}) := (Decoded (pathCode B)).projection

private theorem reindex_code {A P : Context.{u}} (change : Map P A) (code : Map A russellUniverse.{u}) :
    (Russell.decodeFibrant code).family.reindex change = (Russell.decodeFibrant (change.thenMap code)).family :=
  congrArg Fibrant.family
    ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose code change)

private theorem lexical_reindex (B : Context.{u}) :
    (Decoded (pathDomain B)).reindex (pathProjection B) = Decoded (resultCode B) :=
  (reindex_code (pathProjection B) (pathDomain B).name).trans
    (congrArg (fun code => (Russell.decodeFibrant code).family) (resultCode_name B).symm)

/-- Read the checked result family in the original declared universe, without discarding its cube. -/
def lexicalChart (B : Context.{u}) : Map (Decoded (resultCode B)).total (Decoded (pathDomain B)).total :=
  ((Decoded (pathDomain B)).realizedMap (pathProjection B) (lexical_reindex B)).value

theorem body_chart {B : Context.{u}} (clock : Map B (representable 1)) :
    (body clock).name.thenMap (lexicalChart B) = evaluate clock := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (realized_cast_apply (pathDomain B).name (pathProjection B) (resultCode_name B).symm (lexical_reindex B)
    (SignatureLexical.member (pathProjection B) (pathDomain B).name (evaluate clock) (evaluate_at clock)) point).trans
    (SignatureLexical.member_reads (pathProjection B) (pathDomain B).name (evaluate clock) (evaluate_at clock) point)

private def retagPath {A : Context.{u}} {D E : Fibrant.{u+1,u} A} (same : D = E)
    (line : RelativeMapHomotopy (Map.identityMap A) D.family.projection) :
    RelativeMapHomotopy (Map.identityMap A) E.family.projection :=
  cast (congrArg (fun family => RelativeMapHomotopy (Map.identityMap A) family.family.projection) same) line

private theorem realized_path_cast {A P : Context.{u}} (D : Fibrant.{u+1,u} A) (change : Map P A)
    {fromDisplay toDisplay : Fibrant.{u+1,u} P} (same : fromDisplay = toDisplay)
    (fromChart : D.family.reindex change = fromDisplay.family)
    (toChart : D.family.reindex change = toDisplay.family)
    (line : RelativeMapHomotopy (Map.identityMap P) fromDisplay.family.projection) {d : Nat} (point : P.At d) :
    (D.family.realizedMap change toChart).value.apply ((retagPath same line).line point) =
      (D.family.realizedMap change fromChart).value.apply (line.line point) := by
  cases same
  rfl

variable {B : Context.{u}} (X : Model B) (host : Host.{u})
  (reflexive : host.identity.converts (pathDomain (Index X)).name (pathDomain (Index X)).name)
  (source : Realization (Index X))
  (chart : source.binders.upper.lift.thenMap (pathDomain (Index X)).name = classify X)

private abbrev sample := source.binders.upper.lift

include chart in
private theorem native_family_eq : (source.model host reflexive).family = fibrant X :=
  (congrArg Russell.decodeFibrant chart).trans (decode_classify X)

include chart in
private theorem original_chart :
    (Decoded (pathDomain (Index X))).reindex (sample X source) = (fibrant X).family :=
  (reindex_code (sample X source) (pathDomain (Index X)).name).trans
    ((congrArg (fun code => (Russell.decodeFibrant code).family) chart).trans (congrArg Fibrant.family (decode_classify X)))

/-- The native output chart is the actual projection from the chosen Russell pullback. -/
def nativeFamilyMap : FamilyMap (fibrant X).family.projection (Decoded (pathDomain (Index X))).projection (sample X source) :=
  (Decoded (pathDomain (Index X))).realizedMap (sample X source) (original_chart X source chart)

def nativeChart : Map (Total X) (Decoded (pathDomain (Index X))).total :=
  (pack X).thenMap (nativeFamilyMap X source chart).value

theorem nativeChart_injective_at {d : Nat} {value next : (Total X).At d}
    (sameIndex : X.projection.value.apply value = X.projection.value.apply next)
    (sameCube : (nativeChart X source chart).apply value = (nativeChart X source chart).apply next) : value = next := by
  let lift := (Decoded (pathDomain (Index X))).realizedLift (sample X source) (original_chart X source chart)
  have packed := lift.ext
    ((congrArg (fun map => map.apply value) (pack_projection X)).trans
      (sameIndex.trans (congrArg (fun map => map.apply next) (pack_projection X)).symm)) sameCube
  exact (unpack_pack X value).symm.trans ((congrArg (unpack X).apply packed).trans (unpack_pack X next))

theorem line_chart {d : Nat} (point : (Index X).At d) :
    (nativeChart X source chart).apply ((line X host reflexive source chart).line point) =
      proofLine (source.path.value.apply point) := by
  let named := (decodedProof X host reflexive source chart).line point
  have roundtrip := congrArg (nativeFamilyMap X source chart).value.apply (pack_unpack X named)
  have project := realized_path_cast (Russell.decodeFibrant (pathDomain (Index X)).name) (sample X source)
    (native_family_eq X host reflexive source chart) (reindex_code (sample X source) (pathDomain (Index X)).name)
    (original_chart X source chart) (source.model host reflexive).path point
  exact roundtrip.trans (project.trans (line_reads host reflexive source point).symm)

variable (clock : Map (Index X) (representable 1))

/-- The checked proof and its clock form one natural argument of the generated native rule. -/
def nativeArguments : Map (Index X) ((input B).space X) where
  apply point := nameInput (operand X host reflexive source chart point) (clock.apply point)
  natural point sub := by
    funext part
    cases part with
    | identity => exact (operands X host reflexive source chart).natural point sub
    | clock => exact congrArg ULift.up (clock.natural point sub)

private theorem evaluate_clock {d : Nat} (point : (Index X).At d) :
    (evaluate clock).apply (source.path.value.apply point) =
      evaluateCube (Decoded (pathDomain (Index X))).total (proofLine (source.path.value.apply point)) (clock.apply point) := by
  change evaluateCube _ _ (clock.apply ((beforePath (Index X)).parameters.apply
    ((pathProjection (Index X)).apply (source.path.value.apply point)))) = _
  have atSource := Field.atParameter source.path point
  have atBase := congrArg (fun map => map.apply point) (sample_parameter source)
  exact congrArg (evaluateCube _ _)
    (congrArg clock.apply ((congrArg (beforePath (Index X)).parameters.apply atSource).trans atBase))

/-- The whole native value, at any external clock, is read as the complete lexical proof cube in the chosen chart. -/
theorem native_output_chart {d : Nat} (point : (Index X).At d) :
    (nativeChart X source chart).apply ((evaluatedModel X).value.apply
      (nameInput (operand X host reflexive source chart point) (clock.apply point))) =
      (evaluate clock).apply (source.path.value.apply point) :=
  (evaluateCube_map (nativeChart X source chart) ((line X host reflexive source chart).line point) (clock.apply point)).trans
    ((congrArg (fun cube => evaluateCube (Decoded (pathDomain (Index X))).total cube (clock.apply point))
      (line_chart X host reflexive source chart point)).trans (evaluate_clock X source clock point).symm)

variable (converts : host.identity.converts ((sample X source).thenMap (pathCode (Index X)).name)
  ((sample X source).thenMap (pathCode (Index X)).name))

set_option maxHeartbeats 1200000 in
include converts in
/-- A successful written application has exactly the native output at every probe in the chosen decoded chart. -/
theorem application_eq_native :
    ∃ (term : Term (Index X) (Decoded (resultCode (Index X))).total)
      (over : SignatureLargeApplication.Over (Decoded (resultCode (Index X))).projection source.path.value term),
      RawTerm.elaborate host (callScope clock source) writtenCall =
        some (.bound ⟨(Decoded (pathCode (Index X))).total, .decoded (resultCode (Index X)), source.path.value⟩ term over) ∧
      ∀ {d : Nat} (point : (Index X).At d),
        (lexicalChart (Index X)).apply (term.name.apply point) =
        (nativeChart X source chart).apply ((evaluatedModel X).value.apply
          (nameInput (operand X host reflexive source chart point) (clock.apply point))) := by
  obtain ⟨term, over, resultValue, name⟩ := result_reads clock host source converts
  refine ⟨term, over, (checked clock host source converts).trans (congrArg some resultValue), ?_⟩
  intro d point
  have evaluated : (lexicalChart (Index X)).apply ((source.path.value.thenMap (body clock).name).apply point) =
      (evaluate clock).apply (source.path.value.apply point) :=
    congrArg (fun map => map.apply (source.path.value.apply point)) (body_chart clock)
  have namedAt := congrArg (fun map : Map (Index X) (Decoded (resultCode (Index X))).total => map.apply point) name
  exact (congrArg (lexicalChart (Index X)).apply namedAt).trans
    (evaluated.trans (native_output_chart X host reflexive source chart clock point).symm)

set_option maxHeartbeats 1200000 in
include converts in
/-- The two readers represent one natural result map, so the equality commutes with every exterior substitution. -/
theorem application_map_eq_native :
    ∃ (term : Term (Index X) (Decoded (resultCode (Index X))).total)
      (over : SignatureLargeApplication.Over (Decoded (resultCode (Index X))).projection source.path.value term),
      RawTerm.elaborate host (callScope clock source) writtenCall =
        some (.bound ⟨(Decoded (pathCode (Index X))).total, .decoded (resultCode (Index X)), source.path.value⟩ term over) ∧
      term.name.thenMap (lexicalChart (Index X)) =
        (nativeArguments X host reflexive source chart clock).thenMap
          ((evaluatedModel X).value.thenMap (nativeChart X source chart)) := by
  obtain ⟨term, over, accepted, pointwise⟩ := application_eq_native X host reflexive source chart clock converts
  exact ⟨term, over, accepted, Map.equal_of_apply_eq pointwise⟩

end
end NatCubical.Glue.Sections.SignatureNativeCheckedPathInputBridge
