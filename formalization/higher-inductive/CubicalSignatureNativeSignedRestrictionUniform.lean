import CubicalSignatureNativeSignedRestriction
import CubicalSignatureBrownDenominatorComparison

namespace NatCubical.Glue.Sections.SignatureNativeSignedRestriction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeFixedCodeLineTransport (Line)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeSignedSpanGlueData (face sign endpoint_sign sign_presented)
open SignatureNativePrefixCodeLineKanRealignment (signFace)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} {ambient : Model (Cylinder A)}
  (signed : Inclusions ambient ends) {Y : Line ends} (map : Arrow ambient Y.whole)

private abbrev Target := Y.whole.family.total
private abbrev Source := ambient.family.total

variable (commutes : ∀ (side : Bool) {d : Nat} (value : (ends side).family.total.At d),
  map.value.apply ((signed side).value.apply value) = (Y.include side).value.apply value)

private abbrev signAt {d : Nat} (goal : (Target (Y := Y)).At d) (active : (face A).holds goal.1) :=
  sign A ⟨goal.1, active⟩

private theorem atSlot {d : Nat} (goal : (Target (Y := Y)).At d) (active : (face A).holds goal.1) :
    goal.1 = (endpointMap A (signAt goal active)).apply goal.1.1 :=
  (congrArg Subtype.val (endpoint_sign A ⟨goal.1, active⟩)).symm

private def endpointValue {d : Nat} (goal : (Target (Y := Y)).At d) (active : (face A).holds goal.1) :=
  (lineLift Y (signAt goal active)).lift goal.1.1 goal (atSlot goal active)

private theorem endpointValue_reads {d : Nat} (goal : (Target (Y := Y)).At d) (active : (face A).holds goal.1) :
    (Y.include (signAt goal active)).value.apply (endpointValue goal active) = goal :=
  (lineLift Y (signAt goal active)).lift_value _ _ _

private def prescribed {d : Nat} (goal : (Target (Y := Y)).At d) (active : (face A).holds goal.1) :
    (Source (ambient := ambient)).At d :=
  (signed (signAt goal active)).value.apply (endpointValue goal active)

include commutes in
private theorem prescribed_over {d : Nat} (goal : (Target (Y := Y)).At d) (active : (face A).holds goal.1) :
    map.value.apply (prescribed signed goal active) = goal :=
  (commutes _ _).trans (endpointValue_reads goal active)

omit commutes in
private theorem prescribed_eq {d : Nat} (goal : (Target (Y := Y)).At d) (active : (face A).holds goal.1)
    (side : Bool) (value : (ends side).family.total.At d) (same : (Y.include side).value.apply value = goal) :
    (signed side).value.apply value = prescribed signed goal active := by
  have named : (endpointMap A side).apply value.1 = goal.1 :=
    ((Y.include side).over value).symm.trans (congrArg Sigma.fst same)
  have tag : signAt goal active = side :=
    (signedTag _ side ((congrArg (signFace A side).Holds named).mp (onFace side value.1)))
  subst side
  exact congrArg (signed (signAt goal active)).value.apply
    (Y.include_injective _ (same.trans (endpointValue_reads goal active).symm))

private theorem prescribed_natural {d e : Nat} (goal : (Target (Y := Y)).At d) (active : (face A).holds goal.1)
    (sub : CubeSub d e) (after : (face A).holds ((Target (Y := Y)).restrict goal sub).1) :
    (Source (ambient := ambient)).restrict (prescribed signed goal active) sub =
      prescribed signed ((Target (Y := Y)).restrict goal sub) after :=
  ((signed (signAt goal active)).value.natural (endpointValue goal active) sub).trans
    (prescribed_eq signed _ after _ _
      (((Y.include (signAt goal active)).value.natural (endpointValue goal active) sub).symm.trans
        (congrArg ((Target (Y := Y)).restrict · sub) (endpointValue_reads goal active))))

private theorem prescribed_congr {d : Nat} {first next : (Target (Y := Y)).At d}
    (same : first = next) (here : (face A).holds first.1) (later : (face A).holds next.1) :
    prescribed signed first here = prescribed signed next later := by
  cases same
  rfl

variable {d : Nat} (goal : (Target (Y := Y)).At d)

private abbrev region := Extent.atParameter (face A) goal.1

private def signedWall : Partial (Source (ambient := ambient)) (region goal) where
  value sub active := prescribed signed ((Target (Y := Y)).restrict goal sub) active
  natural sub further before after := by
    have visible : (face A).holds ((Target (Y := Y)).restrict ((Target (Y := Y)).restrict goal sub) further).1 :=
      (congrArg (fun point : (Target (Y := Y)).At _ => (face A).holds point.1)
        ((Target (Y := Y)).compose goal sub further)).mpr after
    exact (prescribed_natural signed ((Target (Y := Y)).restrict goal sub) before further visible).trans
      (prescribed_congr signed ((Target (Y := Y)).compose goal sub further) visible after)
  congruent same before after := prescribed_congr signed ((Target (Y := Y)).congruent goal same) before after

private abbrev rawProjection := (embed signed).thenFamily map

variable {extent : Extent d} (wall : Partial (display signed).total extent)
  (fits : CubeLifting.OnCube (rawProjection signed map).value goal wall)

include fits in
private theorem projected {e : Nat} (sub : CubeSub d e) (visible : extent.holds sub) :
    (wall.value sub visible).1 = ((Target (Y := Y)).restrict goal sub).1 :=
  ((map.over ((embed signed).value.apply (wall.value sub visible))).symm.trans
    (congrArg Sigma.fst (fits sub visible)))

include commutes fits in
private theorem oldSigned {e : Nat} (sub : CubeSub d e) (visible : extent.holds sub) (active : (region goal).holds sub) :
    (CubeLifting.mapPartial (embed signed).value wall).value sub visible = (signedWall signed goal).value sub active := by
  let prior := wall.value sub visible
  let next := (Target (Y := Y)).restrict goal sub
  let tag := signAt next active
  have signedAt : (signFace A tag).Holds prior.1 :=
    (projected signed map goal wall fits sub visible).symm ▸
      ((show (endpointMap A tag).apply next.1.1 = next.1 from (atSlot next active).symm) ▸ onFace tag next.1.1)
  obtain ⟨endpoint, reads⟩ := prior.2.property CubeSub.identity tag
    (((Cylinder A).identity prior.1).symm ▸ signedAt)
  have priorRead : (signed tag).value.apply endpoint = (embed signed).value.apply prior :=
    reads.trans (ambient.family.total.identity _)
  have nextRead : (Y.include tag).value.apply endpoint = next :=
    (commutes tag endpoint).symm.trans ((congrArg map.value.apply priorRead).trans (fits sub visible))
  exact priorRead.symm.trans (prescribed_eq signed next active tag endpoint nextRead)

private abbrev joinedExtent := extent.union (region goal)

private def joined : Partial (Source (ambient := ambient)) (joinedExtent goal (extent := extent)) := by
  classical
  exact (CubeLifting.mapPartial (embed signed).value wall).union (signedWall signed goal)
    (oldSigned signed map commutes goal wall fits)

private theorem joined_over : CubeLifting.OnCube map.value goal (joined signed map commutes goal wall fits) := by
  classical
  intro e sub active
  rcases active with prior | seen
  · exact (congrArg map.value.apply (Partial.union_left _ _ _ sub prior)).trans (fits sub prior)
  · exact (congrArg map.value.apply (Partial.union_right _ _ _ sub seen)).trans
      (prescribed_over signed map commutes ((Target (Y := Y)).restrict goal sub) seen)

omit commutes in
private theorem joinedAllowed (allowed : Cofibrations.original.allows extent) :
    Cofibrations.original.allows (joinedExtent goal (extent := extent)) :=
  Cofibrations.original.union allowed (Exists.elim (sign_presented A goal.1) fun formula same => ⟨formula, same.symm⟩)

variable (uniform : UniformFillers (over := map.value) Cofibrations.original)
  (allowed : Cofibrations.original.allows extent)

private def filled := uniform.lifts (joinedExtent goal (extent := extent)) (joinedAllowed goal allowed) goal
  (joined signed map commutes goal wall fits) (joined_over signed map commutes goal wall fits)

private theorem filled_base : (filled signed map commutes goal wall fits uniform allowed).value.1 = goal.1 :=
  (map.over _).symm.trans (congrArg Sigma.fst (filled signed map commutes goal wall fits uniform allowed).over)

private theorem filled_atSigns : AtSigns signed (filled signed map commutes goal wall fits uniform allowed).value := by
  classical
  intro e sub tag seen
  have active : (region goal).holds sub := by
    have moved := (congrArg ((Cylinder A).restrict · sub) (filled_base signed map commutes goal wall fits uniform allowed)) ▸ seen
    cases tag
    · exact Or.inl moved
    · exact Or.inr moved
  let after := (Target (Y := Y)).restrict goal sub
  have same : signAt after active = tag :=
    signedTag _ tag ((congrArg (fun base => (signFace A tag).Holds ((Cylinder A).restrict base sub))
      (filled_base signed map commutes goal wall fits uniform allowed)).mp seen)
  have chosen : (Source (ambient := ambient)).restrict
      (filled signed map commutes goal wall fits uniform allowed).value sub = prescribed signed after active :=
    ((filled signed map commutes goal wall fits uniform allowed).agrees sub (.inr active)).trans
      (Partial.union_right _ _ _ sub active)
  rw [← same]
  exact ⟨endpointValue after active, chosen.symm⟩

private def lifted : (display signed).total.At d := take signed (filled signed map commutes goal wall fits uniform allowed).value
  (filled_atSigns signed map commutes goal wall fits uniform allowed)

private theorem lifted_over : (rawProjection signed map).value.apply (lifted signed map commutes goal wall fits uniform allowed) = goal :=
  (filled signed map commutes goal wall fits uniform allowed).over

private theorem lifted_wall {e : Nat} (sub : CubeSub d e) (visible : extent.holds sub) :
    (display signed).total.restrict (lifted signed map commutes goal wall fits uniform allowed) sub = wall.value sub visible := by
  classical
  apply embed_injective
  exact ((filled signed map commutes goal wall fits uniform allowed).agrees sub (.inl visible)).trans
    (Partial.union_left _ _ _ sub visible)

omit commutes in
private theorem region_pull {e : Nat} (sub : CubeSub d e) :
    (region goal).pull sub = region ((Target (Y := Y)).restrict goal sub) :=
  (Extent.at_restrict (face A) goal.1 sub).symm

omit commutes in
private theorem joinedExtent_pull {e : Nat} (sub : CubeSub d e) :
    (joinedExtent goal (extent := extent)).pull sub =
      joinedExtent ((Target (Y := Y)).restrict goal sub) (extent := extent.pull sub) := by
  apply Extent.ext_holds
  intro k next
  change (extent.pull sub).holds next ∨ ((region goal).pull sub).holds next ↔ _
  rw [region_pull]

private theorem joined_pull {e : Nat} (sub : CubeSub d e)
    (after : CubeLifting.OnCube (rawProjection signed map).value ((Target (Y := Y)).restrict goal sub) (wall.pull sub)) :
    HEq ((joined signed map commutes goal wall fits).pull sub)
      (joined signed map commutes ((Target (Y := Y)).restrict goal sub) (wall.pull sub) after) := by
  classical
  apply Partial.values_heq (joinedExtent_pull goal sub)
  intro k next prior later
  change (joined signed map commutes goal wall fits).value (sub.thenDo next) prior = _
  rcases prior with visible | seen
  · have new : (joinedExtent ((Target (Y := Y)).restrict goal sub) (extent := extent.pull sub)).holds next := .inl visible
    change _ = (joined signed map commutes ((Target (Y := Y)).restrict goal sub) (wall.pull sub) after).value next new
    unfold joined
    have kept := Partial.union_left (CubeLifting.mapPartial (embed signed).value (wall.pull sub))
      (signedWall signed ((Target (Y := Y)).restrict goal sub))
      (oldSigned signed map commutes ((Target (Y := Y)).restrict goal sub) (wall.pull sub) after) next visible
    exact (Partial.union_left _ _ _ (sub.thenDo next) visible).trans kept.symm
  · have newSeen := (congrArg (fun area : Extent e => area.holds next) (region_pull goal sub)).mp seen
    have new : (joinedExtent ((Target (Y := Y)).restrict goal sub) (extent := extent.pull sub)).holds next := .inr newSeen
    change _ = (joined signed map commutes ((Target (Y := Y)).restrict goal sub) (wall.pull sub) after).value next new
    unfold joined
    have kept := Partial.union_right (CubeLifting.mapPartial (embed signed).value (wall.pull sub))
      (signedWall signed ((Target (Y := Y)).restrict goal sub))
      (oldSigned signed map commutes ((Target (Y := Y)).restrict goal sub) (wall.pull sub) after) next newSeen
    exact (Partial.union_right _ _ _ (sub.thenDo next) seen).trans
      ((prescribed_congr signed ((Target (Y := Y)).compose goal sub next).symm seen newSeen).trans kept.symm)

omit commutes in
private theorem sameFill {e : Nat} (target : (Target (Y := Y)).At e) {before after : Extent e}
    {prior : Partial (Source (ambient := ambient)) before} {next : Partial (Source (ambient := ambient)) after}
    (same : before = after) (walls : HEq prior next)
    (allowBefore : Cofibrations.original.allows before) (allowAfter : Cofibrations.original.allows after)
    (fitBefore : CubeLifting.OnCube map.value target prior) (fitAfter : CubeLifting.OnCube map.value target next) :
    (uniform.lifts before allowBefore target prior fitBefore).value =
      (uniform.lifts after allowAfter target next fitAfter).value := by
  cases same
  cases walls
  rfl

private theorem lifted_natural {e : Nat} (sub : CubeSub d e)
    (after : CubeLifting.OnCube (rawProjection signed map).value ((Target (Y := Y)).restrict goal sub) (wall.pull sub)) :
    (display signed).total.restrict (lifted signed map commutes goal wall fits uniform allowed) sub =
      lifted signed map commutes ((Target (Y := Y)).restrict goal sub) (wall.pull sub) after uniform
        (Cofibrations.original.pull allowed sub) := by
  apply embed_injective
  let boundary := joined signed map commutes goal wall fits
  have before : CubeLifting.OnCube map.value goal boundary := joined_over signed map commutes goal wall fits
  have later : CubeLifting.OnCube map.value ((Target (Y := Y)).restrict goal sub) (boundary.pull sub) :=
    fun next seen => (before (sub.thenDo next) seen).trans ((Target (Y := Y)).compose goal sub next).symm
  exact (uniform.natural (joinedAllowed goal allowed) goal boundary before sub later).trans
    (sameFill map uniform _ (joinedExtent_pull goal sub) (joined_pull signed map commutes goal wall fits sub after)
      _ _ later (joined_over signed map commutes _ _ after))

/-- Fill the input wall and its certified signed part together using a
    single original uniform lift. This projection remains an original mark. -/
def uniformProjection (uniform : UniformFillers (over := map.value) Cofibrations.original) :
    UniformFillers (over := (rawProjection signed map).value) Cofibrations.original where
  lifts _ allowed goal wall fits := ⟨lifted signed map commutes goal wall fits uniform allowed,
    lifted_over signed map commutes goal wall fits uniform allowed,
    lifted_wall signed map commutes goal wall fits uniform allowed⟩
  natural allowed goal wall fits sub after := lifted_natural signed map commutes goal wall fits uniform allowed sub after

end
end NatCubical.Glue.Sections.SignatureNativeSignedRestriction
