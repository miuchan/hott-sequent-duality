import CubicalSignatureNativeResolvedCodeIdentityVaryingCharts
import CubicalSignatureNativePathArityRealization

namespace NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityAnchoredJ

open BasedIdentity (PointedFamily)
open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Binder Context MotiveJudgement)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixCodeLineModels (Model)
open SignatureNativeResolvedCodeIdentityInstallation (bound ends header)
open SignatureNativeResolvedCodeIdentityPathGeometry (arity)
open SignatureNativeResolvedCodeIdentityVaryingCharts (arguments arguments_lexical arguments_end binder old specialize varying)
open SignatureNativeRelativeSectionCubes (evaluate evaluate_end)
open SignatureNativePathArityRealization (toPoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap relativeEndsKan)
open BrownMappingPaths (paths endpoint relativeLower relativeLowerUniform)

universe u

noncomputable section

section Lift

variable {A G : Context.{u}} {code : Map G russellUniverse.{u}} (previous : Map A G)
  (cap : Map A (Binder.codes code).scope)
  (capOver : cap.thenMap (Binder.codes code).forget = previous)
  (upper : NamedLine A russellUniverse.{u})
  (capUpper : ∀ {d} (p : A.At d), ((Binder.codes code).endpoint.apply (cap.apply p)).2 = (upper.endpoint false).apply p)

private def forgetTerminal {d : Nat} (box : Box (toPoint russellUniverse.{u}) d) : Box Russell.universeProjection.{u} d where
  parameter := ()
  extent := box.extent
  cap := box.cap
  side := box.side
  capAt := rfl
  sideAt _ _ := rfl
  lower := box.lower

private def universeKan : Kan Cofibrations.original (toPoint russellUniverse.{u}) where
  compose box allowed := Russell.universeKan.compose (forgetTerminal box) allowed
  atUpper _ _ := rfl
  natural box allowed sub := Russell.universeKan.natural (forgetTerminal box) allowed sub
  full box allowed active := Russell.universeKan.full (forgetTerminal box) allowed active

abbrev targetEnds := relativeEnds (toPoint russellUniverse.{u})
abbrev targetMap := relativeEndsMap (toPoint russellUniverse.{u})
def endpointKan := relativeEndsKan (toPoint russellUniverse.{u}) universeKan.{u}

private theorem fill_congr {d : Nat} {before after : targetEnds.{u}.At (d+1)}
    {first last : (paths russellUniverse.{u}).At d} (base : before = after) (cap : first = last)
    (firstFits : targetMap.{u}.apply first = targetEnds.{u}.restrict before (CubeSub.close false))
    (lastFits : targetMap.{u}.apply last = targetEnds.{u}.restrict after (CubeSub.close false)) :
    endpointKan.lineForwardFill before first firstFits = endpointKan.lineForwardFill after last lastFits := by
  subst after
  subst last
  rfl

/-- The requested lower endpoint is fixed at the original start. The upper endpoint follows the actual varying face. -/
private def request {d : Nat} (p : A.At d) : targetEnds.{u}.At (d+1) :=
  ⟨PUnit.unit, fun side => if side then upper.value p else russellUniverse.restrict (code.apply (previous.apply p)) CubeSub.weaken,
    fun _ => rfl⟩

include capOver capUpper in
private theorem request_cap {d : Nat} (p : A.At d) :
    targetMap.{u}.apply (cap.apply p).path.2 = targetEnds.{u}.restrict (request (code := code) previous upper p) (CubeSub.close false) := by
  apply RelativeEnds.ext (toPoint russellUniverse.{u})
  · rfl
  · funext side
    cases side with
    | false =>
      change russellUniverse.restrict (cap.apply p).path.2 (CubeSub.close false) =
        russellUniverse.restrict (russellUniverse.restrict (code.apply (previous.apply p)) CubeSub.weaken) (CubeSub.close false)
      exact (congrArg Sigma.snd (cap.apply p).starts).trans
        ((congrArg code.apply (congrArg (fun m => m.apply p) capOver)).trans
          (restrict_weaken_close russellUniverse (code.apply (previous.apply p)) false).symm)
    | true => exact (capUpper p).trans (upper.end_at p false).symm

private theorem request_natural {d e : Nat} (p : A.At d) (sub : CubeSub d e) :
    targetEnds.{u}.restrict (request (code := code) previous upper p) sub.lift = request (code := code) previous upper (A.restrict p sub) := by
  apply RelativeEnds.ext (toPoint russellUniverse.{u})
  · rfl
  · funext side
    cases side with
    | false =>
      exact (restrict_weaken_lift russellUniverse (code.apply (previous.apply p)) sub).trans
        (congrArg (fun name => russellUniverse.restrict name CubeSub.weaken)
          ((code.natural (previous.apply p) sub).trans (congrArg code.apply (previous.natural p sub))))
    | true => exact upper.natural p sub

private def filled {d : Nat} (p : A.At d) : (paths russellUniverse.{u}).At (d+1) :=
  endpointKan.lineForwardFill (request (code := code) previous upper p) (cap.apply p).path.2 (request_cap previous cap capOver upper capUpper p)

private theorem filled_end {d : Nat} (p : A.At d) (side : Bool) :
    russellUniverse.restrict (filled previous cap capOver upper capUpper p) (CubeSub.close side) =
      (request (code := code) previous upper p).point side :=
  congrArg (fun x => x.point side) (endpointKan.lineForwardFill_at (request (code := code) previous upper p)
    (cap.apply p).path.2 (request_cap previous cap capOver upper capUpper p))

/-- Lift the upper-code comparison through the joint endpoint fibration, with the original proof as its lower cap. -/
def anchored : RelativeMapHomotopy previous (Binder.codes code).forget where
  line p := PointedFamily.constantPath code (G.restrict (previous.apply p) CubeSub.weaken)
    (filled previous cap capOver upper capUpper p)
    ((filled_end previous cap capOver upper capUpper p false).trans (code.natural (previous.apply p) CubeSub.weaken))
  lineAt _ := rfl
  natural p sub := by
    refine PointedFamily.Based.equal ((restrict_weaken_lift G (previous.apply p) sub).trans
      (congrArg (fun x => G.restrict x CubeSub.weaken) (previous.natural p sub))) (Sigma.ext ?_ ?_)
    · refine (restrict_weaken_lift G (G.restrict (previous.apply p) CubeSub.weaken) sub.lift).trans ?_
      exact congrArg (fun x => G.restrict x CubeSub.weaken)
        ((restrict_weaken_lift G (previous.apply p) sub).trans
          (congrArg (fun x => G.restrict x CubeSub.weaken) (previous.natural p sub)))
    · have sameCap := congrArg (fun x : (Binder.codes code).scope.At _ => x.path.2) (cap.natural p sub)
      change (paths russellUniverse.{u}).restrict (cap.apply p).path.2 sub = (cap.apply (A.restrict p sub)).path.2 at sameCap
      have step := request_natural (code := code) previous upper p sub
      have fits : targetMap.{u}.apply ((paths russellUniverse.{u}).restrict (cap.apply p).path.2 sub) =
          targetEnds.{u}.restrict (targetEnds.{u}.restrict (request (code := code) previous upper p) sub.lift)
            (CubeSub.close false) := by
        rw [sameCap, step]
        exact request_cap previous cap capOver upper capUpper _
      exact heq_of_eq ((endpointKan.lineForwardFill_natural _ _ _ sub fits).trans
        (fill_congr step sameCap fits (request_cap previous cap capOver upper capUpper _)))

theorem anchored_cap : ((anchored previous cap capOver upper capUpper).atEnd false).value = cap := by
  apply Map.equal_of_apply_eq
  intro d p
  have over := congrArg (fun m => m.apply p) capOver
  refine PointedFamily.Based.equal ((restrict_weaken_close G (previous.apply p) false).trans over.symm) (Sigma.ext ?_ ?_)
  · refine (restrict_weaken_lift G (G.restrict (previous.apply p) CubeSub.weaken) (CubeSub.close false)).trans ?_
    exact (congrArg (fun x => G.restrict x CubeSub.weaken)
      ((restrict_weaken_close G (previous.apply p) false).trans over.symm)).trans (cap.apply p).along.symm
  · have reaches := endpointKan.lineForwardFill_lower (request (code := code) previous upper p) (cap.apply p).path.2
      (request_cap previous cap capOver upper capUpper p)
    exact heq_of_eq reaches

theorem anchored_upper {d : Nat} (p : A.At d) :
    ((Binder.codes code).endpoint.apply ((anchored previous cap capOver upper capUpper).line p)).2 = upper.value p :=
  filled_end previous cap capOver upper capUpper p true

/-- The lifting problem retains the written proof and the entire required pair of endpoint tracks. -/
def liftRequest : Map A ((endpoint targetEnds.{u} false).pullback targetMap.{u}) where
  apply p := ⟨((cap.apply p).path.2, request (code := code) previous upper p),
    (request_cap previous cap capOver upper capUpper p).symm⟩
  natural p sub := Subtype.ext (Prod.ext
    (congrArg (fun q : (Binder.codes code).scope.At _ => q.path.2) (cap.natural p sub))
    (request_natural (code := code) previous upper p sub))

theorem liftRequest_cap {d : Nat} (p : A.At d) :
    ((liftRequest previous cap capOver upper capUpper).apply p).val.1 = (cap.apply p).path.2 := rfl

theorem liftRequest_face {d : Nat} (p : A.At d) (side : Bool) :
    ((liftRequest previous cap capOver upper capUpper).apply p).val.2.point side =
      if side then upper.value p else russellUniverse.restrict (code.apply (previous.apply p)) CubeSub.weaken := rfl

abbrev anchoredWhole {d : Nat} (p : A.At d) := ((anchored previous cap capOver upper capUpper).line p).path.2

theorem anchored_lifts {d : Nat} (p : A.At d) :
    (relativeLower targetMap.{u}).apply (anchoredWhole previous cap capOver upper capUpper p) =
      (liftRequest previous cap capOver upper capUpper).apply p :=
  Subtype.ext (Prod.ext
    (endpointKan.lineForwardFill_lower _ _ (request_cap previous cap capOver upper capUpper p))
    (endpointKan.lineForwardFill_at _ _ (request_cap previous cap capOver upper capUpper p)))

/-- Every original written dependent motive and method act on the transported proof, with no extension of the motive. -/
def result (motive : MotiveJudgement (Binder.codes code)) :
    RelativeMapHomotopy previous (motive.family.family.projection.thenMap (Binder.codes code).forget) :=
  evaluate previous (anchored previous cap capOver upper capUpper) motive.decoded.motive.eliminateMap (Map.identityMap _)
    (Map.equal_of_apply_eq fun p => congrArg (Binder.codes code).forget.apply (motive.decoded.motive.eliminate_at p))

theorem result_cap (motive : MotiveJudgement (Binder.codes code)) :
    ((result previous cap capOver upper capUpper motive).atEnd false).value = cap.thenMap motive.decoded.motive.eliminateMap :=
  (evaluate_end (overV := motive.family.family.projection.thenMap (Binder.codes code).forget)
    previous (anchored previous cap capOver upper capUpper) motive.decoded.motive.eliminateMap (Map.identityMap _)
    (Map.equal_of_apply_eq fun p => congrArg (Binder.codes code).forget.apply (motive.decoded.motive.eliminate_at p)) false).trans
    (congrArg (fun read => read.thenMap motive.decoded.motive.eliminateMap) (anchored_cap previous cap capOver upper capUpper))

end Lift

section ResolvedCall

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)
  (X : Model (ends lower upper))

private abbrev current := (scope.bind (header lower upper).type).total
private abbrev argumentsAt := (arity lower upper).space X

private def upperCode (G : Context.{u}) : Map (binder G).scope russellUniverse.{u} :=
  ⟨fun q => ((binder G).endpoint.apply q).2,
    fun q sub => congrArg Sigma.snd ((binder G).endpoint.natural q sub)⟩

/-- The signed upper face of the entire varying proof comparison. -/
def upperLine : NamedLine (argumentsAt lower upper X) russellUniverse.{u} where
  value p := (upperCode (current lower upper)).apply ((arguments lower upper X).line p)
  natural p sub := ((upperCode (current lower upper)).natural _ sub.lift).trans
    (congrArg (upperCode (current lower upper)).apply ((arguments lower upper X).natural p sub))
  endpoint side := ((arguments lower upper X).atEnd side).value.thenMap (upperCode (current lower upper))
  end_at p side := (upperCode (current lower upper)).natural ((arguments lower upper X).line p) (CubeSub.close side)

theorem upperLine_actual : (upperLine lower upper X).endpoint true =
    (varying lower upper X).thenMap (upperCode (current lower upper)) :=
  congrArg (fun read => read.thenMap (upperCode (current lower upper))) (arguments_end lower upper X true)

variable {start motive method endpoint : RawTerm}
  (found : Elimination host (scope.bind (header lower upper).type) start motive method endpoint (.variable 0))

private abbrev writtenCap := (old lower upper X).thenMap found.selected.arguments.identity

private theorem writtenCap_over :
    (writtenCap lower upper X found).thenMap (Binder.codes found.first.name).forget = old lower upper X :=
  Map.equal_of_apply_eq fun p => found.selected.arguments.parameter_at ((old lower upper X).apply p)

private theorem writtenCap_upper {d : Nat} (p : (argumentsAt lower upper X).At d) :
    ((Binder.codes found.first.name).endpoint.apply ((writtenCap lower upper X found).apply p)).2 =
      ((upperLine lower upper X).endpoint false).apply p :=
  congrArg (fun (read : Map (argumentsAt lower upper X) (binder (current lower upper)).scope) =>
    (upperCode (current lower upper)).apply (read.apply p))
    (arguments_lexical lower upper X found).symm

/-- The written proof is transported while its original J method and motive remain in their original context. -/
def transportedProof : RelativeMapHomotopy (old lower upper X) (Binder.codes found.first.name).forget :=
  anchored (old lower upper X) (writtenCap lower upper X found) (writtenCap_over lower upper X found)
    (upperLine lower upper X) (writtenCap_upper lower upper X found)

/-- Evaluate the original accepted J under the transported based argument at each model. -/
def transportedResult : RelativeMapHomotopy (old lower upper X)
    (found.fixed.premises.data.family.family.projection.thenMap (Binder.codes found.first.name).forget) :=
  result (old lower upper X) (writtenCap lower upper X found) (writtenCap_over lower upper X found)
    (upperLine lower upper X) (writtenCap_upper lower upper X found) found.fixed.premises.data

theorem transportedResult_original : ((transportedResult lower upper X found).atEnd false).value =
    (old lower upper X).thenMap (found.fixed.premises.data.elimination found.selected.arguments) :=
  result_cap (old lower upper X) (writtenCap lower upper X found) (writtenCap_over lower upper X found)
    (upperLine lower upper X) (writtenCap_upper lower upper X found) found.fixed.premises.data

theorem transportedProof_target {d : Nat} (p : (argumentsAt lower upper X).At d) :
    ((Binder.codes found.first.name).endpoint.apply (((transportedProof lower upper X found).atEnd true).value.apply p)).2 =
      (upperCode (current lower upper)).apply ((varying lower upper X).apply p) := by
  have natural := congrArg Sigma.snd ((Binder.codes found.first.name).endpoint.natural
    ((transportedProof lower upper X found).line p) (CubeSub.close true))
  have reads := anchored_upper (old lower upper X) (writtenCap lower upper X found)
    (writtenCap_over lower upper X found) (upperLine lower upper X) (writtenCap_upper lower upper X found) p
  exact natural.symm.trans ((congrArg (fun name => russellUniverse.restrict name (CubeSub.close true)) reads).trans
    (((upperLine lower upper X).end_at p true).trans
      (congrArg (fun map => map.apply p) (upperLine_actual lower upper X))))

end ResolvedCall

end
end NatCubical.Glue.Sections.SignatureNativeResolvedCodeIdentityAnchoredJ
