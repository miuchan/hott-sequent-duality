import CubicalSignatureKaposiKovacsDisplayedPathOverChange
import CubicalSignatureKaposiKovacsDisplayedConstantMotiveChart
import CubicalSignatureKaposiKovacsDisplayedBetaReadingDerived
import CubicalSignatureKaposiKovacsDisplayedMemberPayload
import CubicalSignatureKaposiKovacsDisplayedCodeJNativeSpecialization

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathOverChange

universe u v w x y

noncomputable section

variable {Old : Presheaf.{v}} {New : Presheaf.{w}} {B : Presheaf.{x}} {C : Presheaf.{y}}
  (old : Fibrant.{v,u} Old) (next : Fibrant.{w,u} New)
  (oldLine : PathLine B old.family.projection) (nextLine : PathLine C next.family.projection)
  (change : Map C B) (ambient : Map New Old)
  (chosen : old.reindex ambient = next)
  (whole : ∀ {n} (parameter : C.At n), ambient.apply (nextLine.line parameter) = oldLine.line (change.apply parameter))
  (ends : ∀ {n} (parameter : C.At n) (side : Bool),
    (ambientMap old next ambient chosen).value.apply ((nextLine.endpoint side).apply parameter) =
      (oldLine.endpoint side).apply (change.apply parameter))

/-- The strict chosen reindexing equation sends an actual compact
proof to the underlying full ambient cube, with no selection of a new proof. -/
theorem encoded_reindex_coordinates {d : Nat}
    (value : (SmallDisplayedPaths.fibrant next nextLine).family.total.At d) :
    let compact := SmallDisplayedPaths.fibrant old oldLine
    let related := reindex_fibrant old next oldLine nextLine change ambient chosen whole ends
    let projection := compact.family.realizedMap change (congrArg Fibrant.family related)
    ((SmallDisplayedPaths.encodeMap old oldLine).apply (projection.value.apply value)).2.value =
      (ambientMap old next ambient chosen).value.apply
        (((SmallDisplayedPaths.encodeMap next nextLine).apply value).2.value) := by
  let form := shape old next oldLine nextLine change ambient whole
  let named := StrictSmallDisplayedPaths.namedLine old oldLine change ambient form chosen
  let baseEq := StrictSmallDisplayedPaths.reindex_named_fibrant old oldLine change ambient form chosen
  have candidate (actual : PathLine C next.family.projection) (agrees : named = actual)
      (value : (SmallDisplayedPaths.fibrant next actual).family.total.At d) :
      let first := SmallDisplayedPaths.fibrant old oldLine
      let strict := baseEq.trans (congrArg (SmallDisplayedPaths.fibrant next) agrees)
      let project := first.family.realizedMap change (congrArg Fibrant.family strict)
      ((SmallDisplayedPaths.encodeMap old oldLine).apply (project.value.apply value)).2.value =
        (ambientMap old next ambient chosen).value.apply
          (((SmallDisplayedPaths.encodeMap next actual).apply value).2.value) := by
    subst actual
    exact congrArg (fun (cube : oldLine.displayed.total.At d) => cube.2.value)
      (StrictSmallDisplayedPaths.reindex_named_path_encoding old oldLine change ambient form chosen value)
  exact candidate nextLine (named_line_eq old next oldLine nextLine change ambient chosen whole ends) value

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathOverChange
namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedJ

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedSmallIdentity
open SignatureKaposiKovacsDisplayedBetaReading (localMember nativeBeta nativeWhole from_motive_projects)
open SignatureKaposiKovacsDisplayedTermIdentity (memberBeta_replay)
open SignatureKaposiKovacsDisplayedRecursiveJ (ConstantCall)
open SignatureKaposiKovacsDisplayedRecursiveArgument (tryLiftAt try_lift_payload)
open SignatureKaposiKovacsDisplayedCodeJNativeSpecialization (displayedValue_reads)
open BoundSides (CubeSub)
open BasedIdentity (PointedFamily)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {type pointSource methodSource : RawTerm} {index : Nat}
  (domain : CheckedCode host over type)
  (point : LiftedMember over domain.code domain.witness host pointSource)
  (result : CheckedCode host over (.variable index))
  (method : LiftedMember over result.code result.witness host methodSource)
  (reading : Native domain point result method)

private abbrev found := reading.reading
private abbrev display := displayedMotive domain point result method reading
private abbrev computation := display domain point result method reading |>.totalMotive
private abbrev frame := SignatureKaposiKovacsDisplayedBetaReading.ConstantMember.frame domain point result method reading
private abbrev nativeRead := memberBeta_replay domain.checked point.reads (found domain point result method reading)
private abbrev rawNative := nativeBeta (found domain point result method reading).data
  (found domain point result method reading).body (found domain point result method reading).converted
  (nativeRead domain point result method reading)

/-- Select the frame at the actual native method proof. -/
abbrev selectedBetaLine :=
  (frame domain point result method reading).line.precompose
    (localMember (rawNative domain point result method reading) over).term.name

theorem selected_beta_line_value {d : Nat} (entry : P.At d) :
    (selectedBetaLine domain point result method reading).line entry =
      (motivePredicate domain point result method reading).family.projection.apply
        (((frame domain point result method reading).encoded.apply entry).2.value) := by
  let framed := frame domain point result method reading
  have projects := congrArg (fun map => map.apply entry) framed.encoded_native
  exact (congrArg (fun value => framed.line.line value) projects.symm).trans
    ((framed.encoded.apply entry).2.atLine).symm

theorem selected_beta_base {d : Nat} (entry : P.At d) :
    (relativeAmbient over result.code).family.projection.apply
      ((jointChart domain point result method reading).apply ((selectedBetaLine domain point result method reading).line entry)) =
        P.restrict entry CubeSub.weaken := by
  let framed := frame domain point result method reading
  let premise := localMember (rawNative domain point result method reading) over
  have parameter := congrArg (fun map => map.apply ((selectedBetaLine domain point result method reading).line entry))
    (joint_chart_at domain point result method reading)
  exact parameter.trans (congrArg (fun value => P.restrict value CubeSub.weaken) (premise.atParameter entry))

/-- Chart projection reads every coordinate of the native path used by
the actual constant-motive beta computation. -/
theorem selected_beta_reads {d : Nat} (entry : P.At d) :
    (readRelativeMember over result.code).apply
      ((jointChart domain point result method reading).apply ((selectedBetaLine domain point result method reading).line entry)) =
        (Russell.decoded.reindexFamilyMap (found domain point result method reading).data.code).value.apply
          (((nativeWhole (found domain point result method reading).data (found domain point result method reading).body
            (found domain point result method reading).converted (nativeRead domain point result method reading)).apply
            (over.apply entry)).2.value) := by
  let chosen := found domain point result method reading
  let pointed := relativePointedMap domain point
  let motive := relativeMotiveMap domain point result method reading
  let lift := chosen.data.decoded.motive.over.pullbackLift pointed.basedMap
  let core := ((frame domain point result method reading).encoded.apply entry).2.value
  let selected := (selectedBetaLine domain point result method reading).line entry
  let view := (Russell.decoded.reindexFamilyMap chosen.data.code).value
  have path := from_motive_projects chosen.data over pointed motive lift chosen.body chosen.converted
    (nativeRead domain point result method reading) (display domain point result method reading) entry
  have route := congrArg (fun map => map.apply selected) (joint_chart_reads domain point result method reading)
  have canonical : (jointNativeValue domain point result method reading).apply selected =
        (((nativeWhole chosen.data chosen.body chosen.converted (nativeRead domain point result method reading)).apply
            (over.apply entry)).2.value) := by
    exact (congrArg (jointNativeValue domain point result method reading).apply
      (selected_beta_line_value domain point result method reading entry)).trans path
  exact route.trans (congrArg view.apply canonical)

theorem selected_beta_endpoint {d : Nat} (entry : P.At d) (side : Bool) :
    ((selectedBetaLine domain point result method reading).endpoint side).apply entry =
      ((computation domain point result method reading).betaLine.endpoint side).apply entry :=
  congrArg ((computation domain point result method reading).betaLine.endpoint side).apply
    ((localMember (rawNative domain point result method reading) over).atParameter entry)

universe v w

private theorem selected_payload {A : Type v} {F : A → Type w} {before after : Sigma F} (same : before = after) :
    HEq before.2 after.2 := by cases same; rfl

/-- The upper displayed endpoint has exactly the original lifted method payload. -/
theorem selected_beta_upper_payload {d : Nat} (entry : P.At d) :
    HEq (((selectedBetaLine domain point result method reading).endpoint true).apply entry).2
      (method.lift.apply entry).2 :=
  (selected_payload (selected_beta_endpoint domain point result method reading entry true)).trans
    (methodWitness_payload domain point result method reading entry)

/-- The lower displayed endpoint is the actual displayed elimination at
reflexivity, with the same payload as its successful lift. -/
theorem selected_beta_lower_payload {d : Nat} (entry : P.At d)
    (call : ConstantCall domain point result method pointSource (.memberRefl type pointSource))
    (reflexive : call.argument = (displayedPointed domain point).reflexivity)
    {lifted : LiftedMember over result.code result.witness host
      (.memberJ type pointSource (.variable (index+2)) methodSource pointSource (.memberRefl type pointSource))}
    (liftedRead : tryLiftAt result call.reading = some lifted) :
    HEq (((selectedBetaLine domain point result method (native domain point result method)).endpoint false).apply entry).2
      (lifted.lift.apply entry).2 := by
  let ordinary := native domain point result method
  let computed := computation domain point result method ordinary
  have atRoot : (computed.betaLine.endpoint false).apply entry =
      computed.eliminateMap.apply ((displayedPointed domain point).reflexivity.apply entry) := rfl
  have moved : computed.eliminateMap.apply ((displayedPointed domain point).reflexivity.apply entry) =
      computed.eliminateMap.apply (call.argument.apply entry) :=
    congrArg (fun (value : Map P (displayedPointed domain point).based) =>
      computed.eliminateMap.apply (value.apply entry)) reflexive.symm
  have aligns : ((selectedBetaLine domain point result method ordinary).endpoint false).apply entry =
      call.output.apply entry :=
    (selected_beta_endpoint domain point result method ordinary entry false).trans (atRoot.trans moved)
  have shown := congrArg (fun map => map.apply entry) call.reading_displayed_value
  have payload := congrArg (fun map => map.apply entry) (displayedValue_reads call.reading)
  exact (selected_payload aligns).trans ((selected_payload shown).symm.trans
    ((selected_payload payload).trans (try_lift_payload call.reading result liftedRead entry).symm))

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedJ
