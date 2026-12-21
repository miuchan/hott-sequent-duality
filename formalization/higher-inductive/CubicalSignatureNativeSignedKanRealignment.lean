import CubicalRelativeKanRealignment
import CubicalSignatureNativeSignedDisplayRealignment

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineKanRealignment

open BoundSides (CubeSub)
open RelativeMapHomotopy (endPosition)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeClockEndpoints (endPosition_restrict readSign readSign_end)
open SignatureNativeSignedDisplayRealignment (EndpointIso display display_atEnd prescribedInclude prescribedInclude_exact)
open RelativeKanRealignment (Presentation fromCartesian cartesian_preserves)
open RelativeKanRealignment.Region (onFace)

universe u

noncomputable section

variable (A : Context.{u})

private def clock : Map (Cylinder A) (representable 1) :=
  ⟨Prod.snd, fun _ _ => rfl⟩

private theorem allowedEnd (side : Bool) : Cofibrations.original.allows (Extent.newest 0 side) :=
  ⟨.literal 0 side, rfl⟩

/-- One constant signed clock, viewed as an original cofibrant parameter face. -/
def signFace (side : Bool) : CofibrantParameterFace Cofibrations.original (Cylinder A) :=
  CofibrantParameterFace.ofExtent (Extent.newest 0 side) (allowedEnd side) (clock A)

theorem signFace_iff (side : Bool) {d : Nat} (point : (Cylinder A).At d) :
    (signFace A side).Holds point ↔ point.2 = endPosition side := by
  constructor
  · rcases point with ⟨base, path⟩
    induction path using Quot.ind with
    | mk raw =>
      intro holds
      have signed := (CofibrantParameterFace.ofExtent_holds_name (Extent.newest 0 side) (allowedEnd side)
        (clock A) (base, Quot.mk _ raw) raw rfl).mp holds
      apply Quot.sound
      intro axis valuation
      have only : axis = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ axis.isLt))
      subst axis
      cases side
      · exact Extent.newest_evaluates false raw signed valuation
      · exact Extent.newest_evaluates true raw signed valuation
  · intro same
    have named : point = (endpointMap A side).apply point.1 := Prod.ext rfl same
    rw [named]
    apply (CofibrantParameterFace.ofExtent_holds_name (Extent.newest 0 side) (allowedEnd side) (clock A)
      ((endpointMap A side).apply point.1) (fun _ => if side then .top else .bottom) rfl).mpr
    cases side <;> rfl

private theorem facePresentation (side : Bool) : Presentation (face := signFace A side) A (endpointMap A side) where
  injective same := congrArg Prod.fst same
  names point := (signFace_iff A side point).trans
    ⟨fun same => ⟨point.1, Prod.ext rfl same.symm⟩, fun ⟨_, same⟩ => (congrArg Prod.snd same).symm⟩

variable {A} (whole : Fibrant.{u+1,u} (Cylinder A)) (ends : Bool → Fibrant.{u+1,u} A)
  (compare : ∀ side, EndpointIso whole.family (fun sign => (ends sign).family) side)

private abbrev aligned := display whole.family (fun sign => (ends sign).family) compare
private abbrev inclusion (side : Bool) := prescribedInclude whole.family (fun sign => (ends sign).family) compare side

private def castLift {over : Map A (Cylinder A)} {ambient : Displayed.{u+1,u} (Cylinder A)}
    {onto : Displayed.{u+1,u} A} (same : ambient.reindex over = onto) :
    (cast (congrArg (fun family : Displayed.{u+1,u} A => FamilyMap family.projection ambient.projection over) same)
      (ambient.reindexFamilyMap over)).Lift := by
  cases same
  exact ambient.reindexLift over

private def inclusionLift (side : Bool) : (inclusion whole ends compare side).Lift :=
  cast (congrArg (fun map => map.Lift)
    (prescribedInclude_exact whole.family (fun sign => (ends sign).family) compare side).symm)
    (castLift (display_atEnd whole.family (fun sign => (ends sign).family) compare side))

private abbrev wall (side : Bool) :=
  fromCartesian (read := inclusion whole ends compare side)
    (lift := inclusionLift whole ends compare side) (facePresentation A side) (ends side).kan.cchmFilling

private abbrev original := (SignatureNativeSignedDisplayRealignment.fibrant whole (fun sign => (ends sign).family) compare).kan

/-- Adjoin the two selected full signed walls to the original composition.
    The same realigned displayed family and its original underlying cube map are retained. -/
def kan : Kan Cofibrations.original (aligned whole ends compare).projection :=
  (wall whole ends compare true).realign ((wall whole ends compare false).realign (original whole ends compare))

private theorem awayUpper {d : Nat} (box : Box (ends false).family.projection d)
    {e : Nat} (sub : CubeSub d e) :
    ¬ (onFace (signFace A true) ((inclusion whole ends compare false).mapBox box)).holds sub := by
  intro active
  change (signFace A true).Holds ((Cylinder A).restrict ((endpointMap A false).apply box.parameter) sub.lift) at active
  have ticks := (signFace_iff A true _).mp active
  have fixed : ((Cylinder A).restrict ((endpointMap A false).apply box.parameter) sub.lift).2 =
      endPosition false := endPosition_restrict false sub.lift
  exact Bool.noConfusion ((readSign_end (d := e+1) false).symm.trans
    ((congrArg readSign (fixed.symm.trans ticks)).trans (readSign_end true)))

private theorem preserves (side : Bool) :
    (inclusion whole ends compare side).Preserves (ends side).kan (kan whole ends compare) := by
  cases side with
  | true =>
    intro d box allowed
    exact cartesian_preserves (lift := inclusionLift whole ends compare true) (facePresentation A true)
      (ends true).kan.cchmFilling _ box allowed
  | false =>
    intro d box allowed
    have lower := cartesian_preserves (lift := inclusionLift whole ends compare false) (facePresentation A false)
      (ends false).kan.cchmFilling (original whole ends compare) box allowed
    exact lower.trans (((wall whole ends compare true).realign_away
      ((inclusion whole ends compare false).mapBox box) allowed _ (awayUpper whole ends compare box)).symm)

def fibrant : Fibrant.{u+1,u} (Cylinder A) :=
  ⟨aligned whole ends compare, kan whole ends compare⟩

/-- The new original-face Kan operations restrict strictly to both
    prescribed fibrant endpoint families, with no thinness hypothesis. -/
theorem atEnd (side : Bool) :
    (fibrant whole ends compare).reindex (endpointMap A side) = ends side := by
  let adjusted := fibrant whole ends compare
  let sign := endpointMap A side
  let read := adjusted.family.reindexFamilyMap sign
  let name := inclusion whole ends compare side
  refine adjusted.equal_over (display_atEnd whole.family _ compare side) read name ?_
    (adjusted.family.reindexLift sign) (adjusted.reindex_preserves sign) (preserves whole ends compare side)
  intro d point x y agrees
  have contents := SignatureNativeSignedDisplayRealignment.prescribedInclude_reads
    whole.family (fun sign => (ends sign).family) compare side ⟨point, y⟩
  exact Sigma.ext contents.1.symm (agrees.trans contents.2.symm)


end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineKanRealignment
