import CubicalSignatureNativePiClockReindex

namespace NatCubical.Glue.Sections.SignatureNativeCarrierClockCharacterization

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePiClockComparison (evaluate evaluate_signed clocked lowerDrop lowerDropLift argumentClock)
open SignatureNativePiClockReindex (originalClock CarrierClockLifts checkedMotions)
open SignatureNativeCheckedPositivePi (lowerCartesian)
open SignatureNativeCodeLinePullbacks (endpointMap)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (endpoint)

universe u x y

noncomputable section
set_option maxHeartbeats 1200000

section Lower

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (entry : Endpoint S) (motion : Motions entry) {X Y : C.Obj} (f : C.Hom X Y)

private abbrev dropApex := lowerDrop (entry.family (P f).apex)
private abbrev apexRead := (dropApex entry f).value.thenMap (entry.change (P f).left).value

private theorem base_graph_left :
    (S.change (P f).graph).thenMap (S.change (P f).left) = Map.identityMap _ :=
  (S.change_comp (P f).graph (P f).left).symm.trans ((congrArg S.change (P f).graph_left).trans (S.change_id X))

private theorem member_graph_left :
    (entry.change (P f).graph).value.thenMap (entry.change (P f).left).value = Map.identityMap _ :=
  (entry.map_comp (P f).graph (P f).left).symm.trans
    ((congrArg (fun arrow => (entry.change arrow).value) (P f).graph_left).trans (entry.map_id X))

private abbrev lowerParameter :=
  (S.change (P f).graph).thenMap (endpointMap (S.space (P f).apex) false)

private theorem base_at_graph :
    (lowerParameter (S := S) f).thenMap (evaluate (S.motion f)) = S.change f := by
  change (lowerParameter (S := S) f).thenMap (evaluate (S.motion f)) = _
  exact (congrArg (S.change (P f).graph).thenMap (evaluate_signed (S.motion f) false)).trans
    ((congrArg (S.change (P f).graph).thenMap (S.motion_lower f)).trans
      (congrArg (fun m => m.thenMap (S.change f)) (base_graph_left (S := S) f)))

private theorem clock_at_lower {d : Nat} (point : (clocked (entry.family (P f).apex)).family.total.At d)
    (signed : point.1.2 = RelativeMapHomotopy.endPosition false) :
    (originalClock entry motion f).value.apply point =
      (entry.change f).value.apply ((apexRead entry f).apply point) := by
  let includeMember := (dropApex entry f).value.apply point
  have clock : (argumentClock (entry.family (P f).apex)).apply point =
      (endpointMap (entry.family (P f).apex).family.total false).apply includeMember :=
    Prod.ext rfl signed
  exact (congrArg (evaluate (motion.value f)).apply clock).trans
    ((congrArg (fun m => m.apply includeMember) (evaluate_signed (motion.value f) false)).trans
      (congrArg (fun m => m.apply includeMember) (motion.lower f)))

private theorem graph_fits {d : Nat} (point : (entry.family X).family.total.At d) :
    (entry.family (P f).apex).family.projection.apply ((entry.change (P f).graph).value.apply point) =
      ((lowerParameter (S := S) f).apply point.1).1 :=
  (entry.change (P f).graph).over point

private def graphAtLower : Map (entry.family X).family.total (clocked (entry.family (P f).apex)).family.total :=
  liftMap (lowerDropLift (entry.family (P f).apex))
    ((entry.family X).family.projection.thenMap (lowerParameter (S := S) f)) (entry.change (P f).graph).value
    (graph_fits entry f)

private theorem graphAt_parameter {d : Nat} (point : (entry.family X).family.total.At d) :
    ((graphAtLower entry f).apply point).1 = (lowerParameter (S := S) f).apply point.1 :=
  (lowerDropLift (entry.family (P f).apex)).lift_parameter _ _ (graph_fits entry f point)

private theorem graphAt_read {d : Nat} (point : (entry.family X).family.total.At d) :
    (apexRead entry f).apply ((graphAtLower entry f).apply point) = point :=
  (congrArg (entry.change (P f).left).value.apply
    ((lowerDropLift (entry.family (P f).apex)).lift_value _ _ (graph_fits entry f point))).trans
    (congrArg (fun m => m.apply point) (member_graph_left entry f))

private theorem graphAt_output {d : Nat} (point : (entry.family X).family.total.At d) :
    (originalClock entry motion f).value.apply ((graphAtLower entry f).apply point) =
      (entry.change f).value.apply point :=
  (clock_at_lower entry motion f ((graphAtLower entry f).apply point)
      (congrArg Prod.snd (graphAt_parameter entry f point))).trans
    (congrArg (entry.change f).value.apply (graphAt_read entry f point))

variable (clockLift : (originalClock entry motion f).Lift)

private theorem clockFits {d : Nat} (point : (S.space X).At d) (value : (entry.family Y).family.total.At d)
    (fits : (entry.family Y).family.projection.apply value = (S.change f).apply point) :
    (entry.family Y).family.projection.apply value =
      (evaluate (S.motion f)).apply ((lowerParameter (S := S) f).apply point) :=
  fits.trans (congrArg (fun m => m.apply point) (base_at_graph f)).symm

private abbrev picked {d : Nat} (point : (S.space X).At d) (value : (entry.family Y).family.total.At d)
    (fits : (entry.family Y).family.projection.apply value = (S.change f).apply point) :=
  clockLift.lift ((lowerParameter (S := S) f).apply point) value (clockFits entry f point value fits)

/-- Reading the clock lift at the actual lower graph argument gives a
    Cartesian lift of the original strict member comparison. -/
def originalLift : (entry.change f).Lift where
  lift point value fits := (apexRead entry f).apply (picked entry motion f clockLift point value fits)
  lift_parameter point value fits := by
    let named := picked entry motion f clockLift point value fits
    exact ((entry.change (P f).left).over ((dropApex entry f).value.apply named)).trans
      ((congrArg (fun p => (S.change (P f).left).apply p.1)
        (clockLift.lift_parameter _ _ (clockFits entry f point value fits))).trans
        (congrArg (fun m => m.apply point) (base_graph_left (S := S) f)))
  lift_value point value fits := by
    let named := picked entry motion f clockLift point value fits
    exact (clock_at_lower entry motion f named (congrArg Prod.snd
      (clockLift.lift_parameter _ _ (clockFits entry f point value fits)))).symm.trans
        (clockLift.lift_value _ _ (clockFits entry f point value fits))
  ext := by
    intro d left right sameBase sameImage
    have baseNames := (graphAt_parameter entry f left).trans
      ((congrArg (lowerParameter (S := S) f).apply sameBase).trans (graphAt_parameter entry f right).symm)
    have imageNames := (graphAt_output entry motion f left).trans
      (sameImage.trans (graphAt_output entry motion f right).symm)
    exact (graphAt_read entry f left).symm.trans
      ((congrArg (apexRead entry f).apply (clockLift.ext (left := (graphAtLower entry f).apply left)
        (right := (graphAtLower entry f).apply right) baseNames imageNames)).trans (graphAt_read entry f right))

end Lower

section Trivial

variable {A E : Context.{u}} (project : Map E A)

/-- The actual carrier projection is invertible as a map of generalized
    cubes. Both readback equations are strict natural equations. -/
structure Split where
  centre : Map A E
  over : centre.thenMap project = Map.identityMap A
  retract : project.thenMap centre = Map.identityMap E

variable {project}

theorem Split.injective (known : Split project) {d : Nat} {left right : E.At d}
    (same : project.apply left = project.apply right) : left = right :=
  (congrArg (fun m => m.apply left) known.retract).symm.trans
    ((congrArg known.centre.apply same).trans (congrArg (fun m => m.apply right) known.retract))

variable {D V : Context.{u}} {target : Map V D} {base : Map A D}
  (move : FamilyMap project target base) (cartesian : move.Lift) (known : Split target)

private def centre := liftMap cartesian (Map.identityMap A) (base.thenMap known.centre)
  (fun point => congrArg (fun m => m.apply (base.apply point)) known.over)

/-- Pull the actual inverse of a target projection back along a
    Cartesian family map. -/
def splitOfCartesian : Split project where
  centre := centre move cartesian known
  over := Map.equal_of_apply_eq fun point => cartesian.lift_parameter point _ (congrArg (fun m => m.apply (base.apply point)) known.over)
  retract := by
    apply Map.equal_of_apply_eq
    intro d point
    let source := project.apply point
    let fits := congrArg (fun m => m.apply (base.apply source)) known.over
    apply cartesian.ext
    · exact cartesian.lift_parameter source _ fits
    · exact (cartesian.lift_value source _ fits).trans
        ((congrArg known.centre.apply (move.over point).symm).trans
          (congrArg (fun m => m.apply (move.value.apply point)) known.retract))

end Trivial

section Reverse

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (entry : Endpoint S) (motion : Motions entry)
  {X Y : C.Obj} (f : C.Hom X Y)
  (apexSplit : Split (entry.family (P f).apex).family.projection)
  (targetSplit : Split (entry.family Y).family.projection)

private abbrev pickedClock {d : Nat}
    (point : (SignatureNativeCodeLinePullbacks.Cylinder (S.space (P f).apex)).At d) :=
  (lowerDropLift (entry.family (P f).apex)).lift point (apexSplit.centre.apply point.1)
    (congrArg (fun m => m.apply point.1) apexSplit.over)

/-- Given actual inverses of the apex and target projections, the
    clock-evaluation square has its uniquely specified member. -/
def clockOfSplit : (originalClock entry motion f).Lift where
  lift point _ _ := pickedClock entry f apexSplit point
  lift_parameter point _ _ := (lowerDropLift (entry.family (P f).apex)).lift_parameter
    point _ (congrArg (fun m => m.apply point.1) apexSplit.over)
  lift_value point value fits := targetSplit.injective
    (((originalClock entry motion f).over (pickedClock entry f apexSplit point)).trans
      ((congrArg (evaluate (S.motion f)).apply ((lowerDropLift (entry.family (P f).apex)).lift_parameter point _
        (congrArg (fun m => m.apply point.1) apexSplit.over))).trans fits.symm))
  ext := by
    intro d left right same _
    apply (lowerDropLift (entry.family (P f).apex)).ext same
    exact apexSplit.injective (congrArg Prod.fst same)

end Reverse

section Prefix

variable {B : Context.{u}} (P : Prefix B)

private abbrev displayed := (native P.paths).endpoint
private abbrev motion := (native P.paths).motions

/-- Pointwise literal triviality of the actual displayed carrier
    projection, in the original native prefix. -/
abbrev SplitCarrier := ∀ X, Split (((displayed P).family X).family.projection)

private def terminalSplit : Split (((displayed P).family P.terminal.obj).family.projection) where
  centre := P.terminal.sectionMap.thenMap ((native P.paths).read P.terminal.obj).backward
  over := (congrArg P.terminal.sectionMap.thenMap ((native P.paths).backward_over P.terminal.obj)).trans P.terminal.section_over
  retract := Map.equal_of_apply_eq fun point =>
    let chart := (native P.paths).read P.terminal.obj
    (congrArg (fun (m : Map ((displayed P).family P.terminal.obj).family.total _) =>
      chart.backward.apply (P.terminal.sectionMap.apply (m.apply point)))
      ((native P.paths).over P.terminal.obj).symm).trans
      ((congrArg chart.backward.apply (congrArg (fun m => m.apply (chart.forward.apply point)) P.terminal.retract)).trans
        (chart.backward_forward point))

/-- The terminal map detects whether every model's original projection
    has an inverse, using just the earlier strict Cartesian hypothesis. -/
def splitOfLowerCartesian (strict : lowerCartesian (P := P)) : SplitCarrier P :=
  fun X => splitOfCartesian ((displayed P).change (P.terminal.arrow X)) (strict (P.terminal.arrow X)) (terminalSplit P)

def carrierClockLifts_of_split (split : SplitCarrier P) : CarrierClockLifts P :=
  fun f => clockOfSplit (displayed P) (motion P) f (split (P.paths f).apex) (split _)

def lowerCartesian_of_carrierClockLifts (clocks : CarrierClockLifts P) : lowerCartesian (P := P) :=
  fun f => originalLift (displayed P) (motion P) f (clocks f)

/-- All clock lifts follow from the existing strict ambient hypothesis,
    since it includes the actual original terminal arrow. -/
def carrierClockLifts_of_lowerCartesian (strict : lowerCartesian (P := P)) : CarrierClockLifts P :=
  carrierClockLifts_of_split P (splitOfLowerCartesian P strict)

/-- Global carrier clock lifts characterize literal triviality of the
    displayed projection in prefixes with their actual terminal arrow. -/
theorem carrierClockLifts_iff : Nonempty (CarrierClockLifts P) ↔ Nonempty (SplitCarrier P) :=
  ⟨fun ⟨clocks⟩ => ⟨splitOfLowerCartesian P (lowerCartesian_of_carrierClockLifts P clocks)⟩,
    fun ⟨split⟩ => ⟨carrierClockLifts_of_split P split⟩⟩

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixProductBinderSections (positiveSite)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)

/-- The actual positive product has the full clock motion under its
    original global strict ambient hypothesis. -/
def checkedMotions_of_lowerCartesian
    {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {domain bodySource : RawTerm}
    (selected : CodeRead host site domain) (body : Meaning host (positiveSite selected) bodySource)
    (bodyMotion : Motions body.endpoint) (strict : lowerCartesian (P := P)) :
    Motions (SignatureNativeCheckedPositivePi.endpoint selected body strict) :=
  checkedMotions selected body bodyMotion strict (carrierClockLifts_of_lowerCartesian P strict)

end Prefix

end
end NatCubical.Glue.Sections.SignatureNativeCarrierClockCharacterization
