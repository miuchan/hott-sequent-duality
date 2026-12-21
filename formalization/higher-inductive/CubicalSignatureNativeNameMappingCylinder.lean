import CubicalSignatureNativeContractedKanCompletion
import CubicalSignatureNativeAttachmentCylinder
import CubicalSignatureNativePointedEndpointFilling
import CubicalSignatureNativeRelativeKanSmallness

namespace NatCubical.Glue.Sections.SignatureNativeNameMappingCylinder

open BoundSides (CubeSub Dimension)
open CCHMGeometry (eval_subst)
open SignatureIdentityCompiler (Context)
open ConstructorIdentityIntegration (NamedLine)
open SignatureNativeCodeLinePullbacks (nameLine readLine name_readLine nameLine_endpoint)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativePrefixRelativeMapSpaces (Product fst)
open SignatureNativePrefixCellAttachment (pushout seed cell descend glue ext)
open SignatureNativePathInputRule (Clock)
open SignatureNativeAttachmentCylinder (atClock)
open SignatureNativeUniformNameMotion (LiftsUniform)
open SignatureNativeRelativeKanCompletion (free seedUnit chosenKan)
open SignatureNativeRelativeKanSmallness (Small SmallAt pushout_small completed_small)
open SignatureNativeContractedKanCompletion (unit_lifts_uniform)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open RelativeMapHomotopy (endPosition)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (ContractedFibres UniformFillers)
open BrownMappingPaths (paths constant endpoint)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap)

universe u

noncomputable section

private def reversedJoin (clock : CubeSub 1 d) : CubeSub 1 (d+1) :=
  fun _ => .join (.literal 0 false) ((clock 0).subst CubeSub.weaken)

private def contractionClock (clock : Clock.{u}.At d) : Clock.{u}.At (d+1) :=
  ⟨Quot.lift (fun raw => Quot.mk _ (reversedJoin raw)) (fun _ _ reads => Quot.sound (fun _ valuation => by
    change (valuation (0, false) || (( _ : Dimension d).subst CubeSub.weaken).erase.eval valuation) =
      (valuation (0, false) || (( _ : Dimension d).subst CubeSub.weaken).erase.eval valuation)
    simp only [Dimension.erase_subst, eval_subst, reads 0])) clock.down⟩

private theorem contractionClock_natural (clock : Clock.{u}.At d) (sub : CubeSub d e) :
    Clock.restrict (contractionClock clock) sub.lift = contractionClock (Clock.restrict clock sub) := by
  obtain ⟨clock⟩ := clock
  induction clock using Quot.ind with
  | mk raw =>
    apply congrArg ULift.up
    apply congrArg (Quot.mk _)
    funext name
    change Dimension.join (.literal 0 false) (((raw 0).subst CubeSub.weaken).subst sub.lift) =
      Dimension.join (.literal 0 false) (((raw 0).subst sub).subst CubeSub.weaken)
    rw [Dimension.subst_compose, weaken_lift, Dimension.subst_compose]

private theorem contractionClock_end (clock : Clock.{u}.At d) (side : Bool) :
    Clock.restrict (contractionClock clock) (CubeSub.close side) = if side then clock else ⟨endPosition true⟩ := by
  obtain ⟨clock⟩ := clock
  induction clock using Quot.ind with
  | mk raw =>
    cases side
    · apply congrArg ULift.up
      apply Quot.sound
      intro name valuation
      change (true || (((raw 0).subst CubeSub.weaken).subst (CubeSub.close false)).erase.eval valuation) = true
      rfl
    · apply congrArg ULift.up
      apply Quot.sound
      intro name valuation
      have same : name = 0 := Subsingleton.elim _ _
      subst name
      change (false || (((raw 0).subst CubeSub.weaken).subst (CubeSub.close true)).erase.eval valuation) = (raw 0).erase.eval valuation
      rw [Dimension.subst_compose, weaken_close, Dimension.subst_identity, Bool.false_or]

private theorem contractionClock_atExit (d : Nat) :
    contractionClock (⟨endPosition (e := d) true⟩ : Clock.{u}.At d) = ⟨endPosition true⟩ := by
  apply congrArg ULift.up
  apply Quot.sound
  intro name valuation
  change (valuation (0, false) || true) = true
  exact Bool.or_true _

variable {S A : Context.{u}} (name : Map S A)

/-- Attach the upper end of the name cylinder to its old value. The
    lower end retains every original name cube separately. -/
abbrev Cylinder := pushout (atClock S true) name

abbrev centre : Map A (Cylinder name) := seed (atClock S true) name
abbrev includeCylinder : Map (Product S Clock.{u}) (Cylinder name) := cell (atClock S true) name
abbrev nameIn : Map S (Cylinder name) := (atClock S false).thenMap (includeCylinder name)

def project : Map (Cylinder name) A :=
  descend (atClock S true) name (Map.identityMap A) ((fst S Clock.{u}).thenMap name) rfl

private abbrev startLine : Map A (paths (Cylinder name)) := (centre name).thenMap (constant (Cylinder name))

private def cellLine : Map (Product S Clock.{u}) (paths (Cylinder name)) where
  apply point := (includeCylinder name).apply (S.restrict point.1 CubeSub.weaken, contractionClock point.2)
  natural point sub := ((includeCylinder name).natural _ sub.lift).trans (congrArg (includeCylinder name).apply
    (Prod.ext (restrict_weaken_lift S point.1 sub) (contractionClock_natural point.2 sub)))

private theorem line_glue :
    name.thenMap (startLine name) = (atClock S true).thenMap (cellLine name) := by
  apply Map.equal_of_apply_eq
  intro d point
  change (Cylinder name).restrict ((centre name).apply (name.apply point)) CubeSub.weaken =
    (includeCylinder name).apply (S.restrict point CubeSub.weaken, contractionClock ⟨endPosition true⟩)
  rw [(centre name).natural, name.natural, contractionClock_atExit]
  exact congrArg (fun map => map.apply (S.restrict point CubeSub.weaken)) (glue (atClock S true) name)

private def line : Map (Cylinder name) (paths (Cylinder name)) :=
  descend (atClock S true) name (startLine name) (cellLine name) (line_glue name)

private theorem line_project : (line name).thenMap (BrownMappingPaths.applyPaths (project name)) =
    (project name).thenMap (constant A) := by
  apply ext (atClock S true) name
  · exact Map.equal_of_apply_eq fun point => ((project name).natural ((centre name).apply point) CubeSub.weaken).symm
  · exact Map.equal_of_apply_eq fun point => (name.natural point.1 CubeSub.weaken).symm

private theorem line_end (side : Bool) :
    (line name).thenMap (endpoint (Cylinder name) side) =
      if side then Map.identityMap _ else (project name).thenMap (centre name) := by
  cases side
  · apply ext (atClock S true) name
    · exact Map.equal_of_apply_eq fun point => restrict_weaken_close (Cylinder name) ((centre name).apply point) false
    · apply Map.equal_of_apply_eq
      intro d point
      change S.At d × Clock.At d at point
      change (Cylinder name).restrict ((includeCylinder name).apply
        (S.restrict point.1 CubeSub.weaken, contractionClock point.2)) (CubeSub.close false) =
        (centre name).apply (name.apply point.1)
      refine ((includeCylinder name).natural _ (CubeSub.close false)).trans ?_
      exact (congrArg (includeCylinder name).apply
        (show (Product S Clock).restrict (S.restrict point.1 CubeSub.weaken, contractionClock point.2) (CubeSub.close false) =
          (point.1, ⟨endPosition true⟩) from
          Prod.ext (restrict_weaken_close S point.1 false) (contractionClock_end point.2 false))).trans
        (congrArg (fun map => map.apply point.1) (glue (atClock S true) name)).symm
  · apply ext (atClock S true) name
    · exact Map.equal_of_apply_eq fun point => restrict_weaken_close (Cylinder name) ((centre name).apply point) true
    · apply Map.equal_of_apply_eq
      intro d point
      change S.At d × Clock.At d at point
      change (Cylinder name).restrict ((includeCylinder name).apply
        (S.restrict point.1 CubeSub.weaken, contractionClock point.2)) (CubeSub.close true) =
        (includeCylinder name).apply point
      refine ((includeCylinder name).natural _ (CubeSub.close true)).trans ?_
      exact congrArg (includeCylinder name).apply
        (Prod.ext (restrict_weaken_close S point.1 true) (contractionClock_end point.2 true))

/-- Retract each fibre of the cylinder to its original target point
    using the reverse join of the clock. -/
def contracted : ContractedFibres (project name) where
  centre := centre name
  sectionAt _ := rfl
  line := (line name).apply
  overLine point := congrArg (fun map => map.apply point) (line_project name)
  lower point := congrArg (fun map => map.apply point) (line_end name false)
  upper point := congrArg (fun map => map.apply point) (line_end name true)
  natural := (line name).natural

def cylinderSeed : Object A := ⟨Cylinder name, project name⟩

section LiftName

variable {E B : Context.{u}} {over : Map E B}
  (uniform : UniformFillers (over := over) Cofibrations.original) (named : Map S E)
  (request : Map (Cylinder name) B) (fits : named.thenMap over = (nameIn name).thenMap request)

private abbrev RawCylinder := SignatureNativeCodeLinePullbacks.Cylinder S
private def raiseClock : Map (RawCylinder (S := S)) (Product S Clock.{u}) :=
  ⟨fun point => (point.1, ⟨point.2⟩), fun _ _ => rfl⟩
private def lowerClock : Map (Product S Clock.{u}) (RawCylinder (S := S)) :=
  ⟨fun point => (point.1, point.2.down), fun _ _ => rfl⟩

private abbrev toBase := (centre name).thenMap request
private abbrev baseLift := (toBase name request).thenMap uniform.contractedFibres.centre
private abbrev baseLine := readLine (raiseClock.thenMap ((includeCylinder name).thenMap request))

private theorem upper_fits : (baseLine name request).endpoint true = name.thenMap (toBase name request) :=
  (congrArg (fun map => map.thenMap request) (glue (atClock S true) name)).symm

private def ends : Bool → Map S E
  | false => named
  | true => name.thenMap (baseLift name uniform request)

include fits in
private theorem end_fits (side : Bool) : (ends name uniform named request side).thenMap over = (baseLine name request).endpoint side := by
  cases side
  · exact fits
  · exact (Map.equal_of_apply_eq fun point => uniform.contractedFibres.sectionAt ((toBase name request).apply (name.apply point))).trans
      (upper_fits name request).symm

private abbrev endRequest := SignatureNativeGuardedCellFilling.pathRequest over (baseLine name request)
  (ends name uniform named request) (end_fits name uniform named request fits)

private abbrev uniformPaths := relativeEndsUniform over uniform
private abbrev selected := (endRequest name uniform named request fits).thenMap (uniformPaths uniform).contractedFibres.centre

private theorem selected_reads {d : Nat} (point : S.At d) :
    (relativeEndsMap over).apply ((selected name uniform named request fits).apply point) =
      (endRequest name uniform named request fits).apply point :=
  (uniformPaths uniform).contractedFibres.sectionAt _

private def namedTrack : NamedLine S E where
  value := (selected name uniform named request fits).apply
  natural := (selected name uniform named request fits).natural
  endpoint := ends name uniform named request
  end_at point side := congrArg (fun pair => pair.point side) (selected_reads name uniform named request fits point)

private abbrev onCylinder := lowerClock.thenMap (nameLine (namedTrack name uniform named request fits))

private theorem onEnd (side : Bool) :
    (atClock S side).thenMap (onCylinder name uniform named request fits) = ends name uniform named request side :=
  nameLine_endpoint (namedTrack name uniform named request fits) side

private theorem readsCylinder :
    (onCylinder name uniform named request fits).thenMap over = (includeCylinder name).thenMap request := by
  apply Map.equal_of_apply_eq
  rintro d ⟨point, ⟨clock⟩⟩
  induction clock using Quot.ind with
  | mk raw =>
    change over.apply (E.restrict ((namedTrack name uniform named request fits).value point)
      (substituteNewest (raw 0))) = (request.apply ((includeCylinder name).apply (point, ⟨Quot.mk _ raw⟩)))
    have line_reads := congrArg RelativeEnds.named (selected_reads name uniform named request fits point)
    refine ((over.natural _ _).symm.trans (congrArg (fun value => B.restrict value (substituteNewest (raw 0))) line_reads)).trans ?_
    exact congrArg (fun map => map.apply (point, Quot.mk _ raw))
      (name_readLine (raiseClock.thenMap ((includeCylinder name).thenMap request)))

/-- A uniform lifting problem on the name first lifts the old carrier
    at the top and then the entire cylinder between its exact ends. -/
theorem name_lifts_uniform : LiftsUniform (nameIn name) := by
  intro E B over uniform named request fits
  let chosen := descend (atClock S true) name (baseLift name uniform request)
    (onCylinder name uniform named request fits) (onEnd name uniform named request fits true).symm
  refine ⟨chosen, onEnd name uniform named request fits false, ?_⟩
  apply ext (atClock S true) name
  · exact Map.equal_of_apply_eq fun point => uniform.contractedFibres.sectionAt ((toBase name request).apply point)
  · exact readsCylinder name uniform named request fits

end LiftName

abbrev resolution := (free (cylinderSeed name)).carrier

/-- The original whole name into the free relative completion of its
    mapping cylinder. -/
def resolvedName : Map S (resolution name).total :=
  (nameIn name).thenMap (seedUnit (cylinderSeed name)).val

theorem resolvedName_reads : (resolvedName name).thenMap (resolution name).project = name :=
  congrArg (nameIn name).thenMap (seedUnit (cylinderSeed name)).property

theorem resolvedName_lifts : LiftsUniform (resolvedName name) := by
  intro E B over uniform start goal same
  let unit := (seedUnit (cylinderSeed name)).val
  obtain ⟨middle, retains, reads⟩ := (name_lifts_uniform name) over uniform start (unit.thenMap goal) same
  obtain ⟨chosen, atCylinder, atGoal⟩ := unit_lifts_uniform (cylinderSeed name) over uniform middle goal reads
  exact ⟨chosen, (congrArg (nameIn name).thenMap atCylinder).trans retains, atGoal⟩

/-- The resolved projection is a uniform cover and retains the entire
    name. This construction uses only original faces. -/
def resolution_uniform : UniformFillers (over := (resolution name).project) Cofibrations.original :=
  SignatureNativeContractedKanCompletion.uniform (cylinderSeed name) (contracted name)

theorem resolution_small (smallS : Small.{u} S) (smallA : Small.{u} A) :
    Small.{u} (resolution name).total := by
  have clockSmall : Small.{u} Clock.{u} := fun d =>
    ⟨⟨ULift.{u,0} ((representable 1).At d), fun code => ⟨code.down⟩, fun point => ⟨⟨point.down⟩, rfl⟩⟩⟩
  have smallCylinder := pushout_small (atClock S true) name smallA (fun d => (smallS d).product (clockSmall d))
  exact completed_small (cylinderSeed name) smallA smallCylinder

end

end NatCubical.Glue.Sections.SignatureNativeNameMappingCylinder
