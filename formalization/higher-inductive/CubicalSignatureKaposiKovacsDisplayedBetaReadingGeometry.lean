import CubicalSignatureKaposiKovacsDisplayedBetaReadingMotive
import CubicalPresheafPathBaseChange

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedBetaReading

open SignatureIdentityCompiler (Context Binder MotiveJudgement Expr)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedRulesJ (MotiveDisplay JointMotive liftedPointed pointedProjection)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open BoundSides (CubeSub)
open BasedIdentity

universe u v w

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {raw : RawTerm} {E : Context.{u}}
  {binder : Binder scope.total} (motive : MotiveJudgement binder) (erase : Map E scope.total)
  {pointed : PointedFamily.{u+1,u+1} E} (nativeMap : PointedMap pointed binder.pointed erase)
  {ordinary : Motive.{u+1,u+1,u+1} pointed}
  (motiveMap : MotiveMap nativeMap ordinary motive.decoded.motive)
  (nativeLift : motiveMap.values.Lift)

abbrev NativeSpace :=
  (Russell.decodeFibrant (erase.thenMap motive.betaCode)).family.total

abbrev parameter : Map (NativeSpace motive erase) E :=
  (Russell.decodeFibrant (erase.thenMap motive.betaCode)).family.projection

private def weakenRefl {X Y : Context.{u}} (pointed : PointedFamily.{v,u+1} X) (parameter : Map Y X)
    {d : Nat} (entry : Y.At d) : pointed.based.At (d+1) :=
  pointed.based.restrict (pointed.reflValue (parameter.apply entry)) CubeSub.weaken

private theorem weaken_refl_natural {X Y : Context.{u}} (pointed : PointedFamily.{v,u+1} X) (parameter : Map Y X)
    {d e : Nat} (entry : Y.At d) (sub : CubeSub d e) :
    pointed.based.restrict (weakenRefl pointed parameter entry) sub.lift =
      weakenRefl pointed parameter (Y.restrict entry sub) :=
  (restrict_weaken_lift pointed.based (pointed.reflValue (parameter.apply entry)) sub).trans
    (congrArg (fun value => pointed.based.restrict value CubeSub.weaken)
      ((pointed.reflexivity.natural (parameter.apply entry) sub).trans
        (congrArg pointed.reflexivity.apply (parameter.natural entry sub))))

private theorem weaken_refl_projects {X Y Z : Context.{u}} {old : PointedFamily.{v,u+1} X}
    {new : PointedFamily.{w,u+1} Y} {change : Map Y X}
    (map : PointedMap new old change) (parameter : Map Z Y) {d : Nat} (entry : Z.At d) :
    map.basedMap.apply (weakenRefl new parameter entry) = weakenRefl old (parameter.thenMap change) entry :=
  (map.basedMap.natural _ CubeSub.weaken).symm.trans
    (congrArg (fun value => old.based.restrict value CubeSub.weaken) (map.refl (parameter.apply entry)))

private def relativeShape :
    PathLine.LinePull motive.decoded.motive.betaLine ((parameter motive erase).thenMap erase) nativeMap.basedMap where
  line := weakenRefl pointed (parameter motive erase)
  natural := weaken_refl_natural pointed (parameter motive erase)
  over := weaken_refl_projects nativeMap (parameter motive erase)

private abbrev relativeLine :=
  (relativeShape motive erase nativeMap).path motiveMap.values nativeLift

private abbrev relativeProjection :=
  (relativeShape motive erase nativeMap).pathMap motiveMap.values nativeLift

private abbrev relativeLift :=
  (relativeShape motive erase nativeMap).pathLift motiveMap.values nativeLift

/-- Lift the whole native beta proof into the relative ordinary
motive over the specified displayed parameter using its pullback. -/
def relativeProof : Map (NativeSpace motive erase) (relativeLine motive erase nativeMap motiveMap nativeLift).displayed.total :=
  liftMap (relativeLift motive erase nativeMap motiveMap nativeLift) (Map.identityMap _) (genericNativePath motive erase)
    (fun entry => congrArg (fun map => map.apply entry) (generic_native_parameter motive erase))

private theorem relative_proof_parameter {d : Nat} (entry : (NativeSpace motive erase).At d) :
    ((relativeProof motive erase nativeMap motiveMap nativeLift).apply entry).1 = entry :=
  (relativeLift motive erase nativeMap motiveMap nativeLift).lift_parameter entry
    ((genericNativePath motive erase).apply entry)
    (congrArg (fun map => map.apply entry) (generic_native_parameter motive erase))

private theorem relative_proof_native {d : Nat} (entry : (NativeSpace motive erase).At d) :
    motiveMap.values.value.apply ((relativeProof motive erase nativeMap motiveMap nativeLift).apply entry).2.value =
      ((genericNativePath motive erase).apply entry).2.value :=
  congrArg (fun value : motive.decoded.motive.betaLine.displayed.total.At d => value.2.value)
    ((relativeLift motive erase nativeMap motiveMap nativeLift).lift_value entry
      ((genericNativePath motive erase).apply entry)
      (congrArg (fun map => map.apply entry) (generic_native_parameter motive erase)))

private theorem relative_proof_line {d : Nat} (entry : (NativeSpace motive erase).At d) :
    ordinary.over.apply ((relativeProof motive erase nativeMap motiveMap nativeLift).apply entry).2.value =
      weakenRefl pointed (parameter motive erase) entry :=
  ((relativeProof motive erase nativeMap motiveMap nativeLift).apply entry).2.atLine.trans
    (congrArg (fun base => weakenRefl pointed (parameter motive erase) base)
      (relative_proof_parameter motive erase nativeMap motiveMap nativeLift entry))

private theorem relative_endpoint {d : Nat} (entry : (NativeSpace motive erase).At d) (side : Bool) :
    ((relativeLine motive erase nativeMap motiveMap nativeLift).endpoint side).apply entry =
      (ordinary.betaLine.endpoint side).apply ((parameter motive erase).apply entry) := by
  apply nativeLift.ext
  · have first := (relativeLine motive erase nativeMap motiveMap nativeLift).endpoint_at side entry
    exact first.trans (ordinary.betaLine.endpoint_at side ((parameter motive erase).apply entry)).symm
  · have projected := (relativeShape motive erase nativeMap).endpoint_maps motiveMap.values nativeLift side entry
    cases side
    · exact projected.trans ((motiveMap.eliminate (pointed.reflValue ((parameter motive erase).apply entry))).trans
        (congrArg motive.decoded.motive.eliminate (nativeMap.refl ((parameter motive erase).apply entry)))).symm
    · exact projected.trans (motiveMap.method ((parameter motive erase).apply entry)).symm

private theorem relative_proof_faces {d : Nat} (entry : (NativeSpace motive erase).At d) (side : Bool) :
    ordinary.total.restrict ((relativeProof motive erase nativeMap motiveMap nativeLift).apply entry).2.value (CubeSub.close side) =
      (ordinary.betaLine.endpoint side).apply ((parameter motive erase).apply entry) :=
  (((relativeProof motive erase nativeMap motiveMap nativeLift).apply entry).2.endpoint side).trans
    ((congrArg ((relativeLine motive erase nativeMap motiveMap nativeLift).endpoint side).apply
      (relative_proof_parameter motive erase nativeMap motiveMap nativeLift entry)).trans
      (relative_endpoint motive erase nativeMap motiveMap nativeLift entry side))

variable (body : Expr motive.code) (method : Expr motive.method)
  (checked : RawTerm.elaborate host scope raw = some (.core (SignatureSurface.Binding.beta motive body method)))

private theorem relative_selected {d : Nat} (entry : E.At d) :
    ((relativeProof motive erase nativeMap motiveMap nativeLift).apply
      ((localMember (nativeBeta motive body method checked) erase).term.name.apply entry)).2.value =
    ordinary.beta entry := by
  let native := nativeBeta motive body method checked
  let selected := (localMember native erase).term.name.apply entry
  let compatible := (localMember native erase).atParameter entry
  apply nativeLift.ext
  · exact (relative_proof_line motive erase nativeMap motiveMap nativeLift selected).trans
      ((congrArg (fun p => pointed.based.restrict (pointed.reflValue p) CubeSub.weaken) compatible).trans
        (ordinary.beta_at entry).symm)
  · exact (relative_proof_native motive erase nativeMap motiveMap nativeLift selected).trans
      ((congrArg (fun map => (map.apply entry).2.value) (generic_native_actual motive body method checked erase)).trans
        ((native_whole_value motive body method checked (erase.apply entry)).trans (motiveMap.beta entry).symm))

section Displayed

variable {predicate : Fibrant.{u+1,v} pointed.total} {point : Map E predicate.family.total}
  {pointAt : ∀ {d} (entry : E.At d), predicate.family.projection.apply (point.apply entry) = pointed.point.apply entry}
  (display : MotiveDisplay pointed predicate point pointAt ordinary)

private abbrev displayedPoint := liftedPointed pointed predicate point pointAt
private abbrev liftedMap := pointedProjection pointed predicate point pointAt
private abbrev joint := JointMotive pointed predicate point pointAt ordinary

private def jointLineValue {d : Nat} (entry : (NativeSpace motive erase).At d) :
    (joint (ordinary := ordinary) (pointAt := pointAt)).At (d+1) :=
  ⟨(weakenRefl (displayedPoint (pointAt := pointAt)) (parameter motive erase) entry,
      ((relativeProof motive erase nativeMap motiveMap nativeLift).apply entry).2.value),
    (relative_proof_line motive erase nativeMap motiveMap nativeLift entry).trans
      (weaken_refl_projects (liftedMap (pointAt := pointAt)) (parameter motive erase) entry).symm⟩

private theorem joint_line_natural {d e : Nat} (entry : (NativeSpace motive erase).At d) (sub : CubeSub d e) :
    (joint (ordinary := ordinary) (pointAt := pointAt)).restrict
        (jointLineValue (pointAt := pointAt) motive erase nativeMap motiveMap nativeLift entry) sub.lift =
      jointLineValue (pointAt := pointAt) motive erase nativeMap motiveMap nativeLift
        ((NativeSpace motive erase).restrict entry sub) := by
  apply Subtype.ext
  refine Prod.ext (weaken_refl_natural (displayedPoint (pointAt := pointAt)) (parameter motive erase) entry sub) ?_
  exact congrArg (fun (value : (relativeLine motive erase nativeMap motiveMap nativeLift).displayed.total.At e) =>
    value.2.value) ((relativeProof motive erase nativeMap motiveMap nativeLift).natural entry sub)

private theorem projected_display_endpoint {d : Nat} (entry : E.At d) (side : Bool) :
    (display.family.family.projection.apply ((display.totalMotive.betaLine.endpoint side).apply entry)).val.2 =
      (ordinary.betaLine.endpoint side).apply entry := by
  cases side
  · exact (display.motiveProjection.eliminate ((displayedPoint (pointAt := pointAt)).reflValue entry)).trans
      (congrArg ordinary.eliminate ((liftedMap (pointAt := pointAt)).refl entry))
  · exact display.motiveProjection.method entry

/-- The generic line fixes the lifted reflexivity argument and allows
the native path to vary across the entire decoded beta type. The
ends come from the displayed elimination and method of the same motive. -/
def jointLine : PathLine (NativeSpace motive erase) display.family.family.projection where
  line := jointLineValue (pointAt := pointAt) motive erase nativeMap motiveMap nativeLift
  natural := joint_line_natural (pointAt := pointAt) motive erase nativeMap motiveMap nativeLift
  endpoint side := (parameter motive erase).thenMap (display.totalMotive.betaLine.endpoint side)
  endpoint_at side entry := by
    apply Subtype.ext
    exact Prod.ext (display.totalMotive.betaLine.endpoint_at side ((parameter motive erase).apply entry))
      ((projected_display_endpoint display ((parameter motive erase).apply entry) side).trans
        (relative_proof_faces motive erase nativeMap motiveMap nativeLift entry side).symm)

private theorem displayed_line_exact {d : Nat} (entry : E.At d) :
    display.family.family.projection.apply (display.totalMotive.beta entry) =
      (jointLine motive erase nativeMap motiveMap nativeLift display).line
        ((localMember (nativeBeta motive body method checked) erase).term.name.apply entry) := by
  let exactParameter := (localMember (nativeBeta motive body method checked) erase).atParameter entry
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact (display.totalMotive.beta_at entry).trans
      (congrArg (fun q => (displayedPoint (pointAt := pointAt)).based.restrict
        ((displayedPoint (pointAt := pointAt)).reflValue q) CubeSub.weaken) exactParameter).symm
  · exact (display.motiveProjection.beta entry).trans (relative_selected motive erase nativeMap motiveMap nativeLift
      body method checked entry).symm

/-- Construct the complete beta reading from the actual displayed
motive and the pullback of the native motive. No path or comparison
between displayed families is supplied to this construction. -/
def fromMotive :
    Frame (nativeBeta motive body method checked) erase :=
  Frame.ofMotiveDisplay display (jointLine motive erase nativeMap motiveMap nativeLift display)
    (displayed_line_exact motive erase nativeMap motiveMap nativeLift body method checked display)
    (fun entry => congrArg (display.totalMotive.betaLine.endpoint false).apply
      ((localMember (nativeBeta motive body method checked) erase).atParameter entry))
    (fun entry => congrArg display.method.apply ((localMember (nativeBeta motive body method checked) erase).atParameter entry))

theorem from_motive_value {d : Nat} (entry : E.At d) :
    (((fromMotive motive erase nativeMap motiveMap nativeLift body method checked display).encoded.apply entry).2).value =
      display.totalMotive.beta entry :=
  congrArg (fun map => (map.apply entry).2.value)
    (fromMotive motive erase nativeMap motiveMap nativeLift body method checked display).encoded_exact

theorem from_motive_projects {d : Nat} (entry : E.At d) :
    motiveMap.values.value.apply (display.motiveProjection.values.value.apply
      (((fromMotive motive erase nativeMap motiveMap nativeLift body method checked display).encoded.apply entry).2).value) =
    ((nativeWhole motive body method checked).apply (erase.apply entry)).2.value := by
  rw [from_motive_value]
  exact (congrArg motiveMap.values.value.apply (display.motiveProjection.beta entry)).trans
    ((motiveMap.beta entry).trans (native_whole_value motive body method checked (erase.apply entry)).symm)

theorem from_motive_faces {d : Nat} (entry : E.At d) (side : Bool) :
    display.family.family.total.restrict
      (((fromMotive motive erase nativeMap motiveMap nativeLift body method checked display).encoded.apply entry).2).value
        (CubeSub.close side) =
      (display.totalMotive.betaLine.endpoint side).apply entry := by
  rw [from_motive_value]
  cases side
  · exact display.totalMotive.beta_lower entry
  · exact display.totalMotive.beta_upper entry

end Displayed

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedBetaReading
