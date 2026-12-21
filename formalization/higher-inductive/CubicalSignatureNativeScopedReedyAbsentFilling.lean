import CubicalSignatureNativeScopedReedyParameterBoxes

namespace NatCubical.Glue.Sections.SignatureNativeScopedReedyAbsentFilling

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeRelativeReedyReplacement (predecessorShape)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeReedyAugmentedProfile (Case)
open SignatureNativeReedyRoofAugmentedProfile (kind augmentCase)
open SignatureNativeReedyScopedRoofOperations (parameter parameterKan)
open SignatureNativeReedyScopedAnchorKan (anchored_parameterKan)
open SignatureNativeScopedReedyAnchorFilling (moveAt)
open SignatureNativeScopedReedyParameterBoxes (of_cases fill_retag)
open SignatureNativeScopedReedyRoofComposition (ParameterFillingAgrees)
open SignatureNativeRoofProfileBaseChange (chosen toAnchor)
open SignatureNativeRoofExteriorScopedTransfer (forgetAnchor forgetAnchor_filling)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)

universe u

noncomputable section
set_option quotPrecheck false

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (bound : ∀ i, shape.rank i < cut+extra) {i j : shape.Node} (edge : shape.Edge i j)

local notation "Raw" => complete arity cell shape cut extra
local notation "Project" => parameter arity cell shape assoc cut extra bound
local notation "Picked" => parameterKan arity cell shape assoc cut extra bound
local notation "Move" => moveAt arity cell shape assoc cut extra bound edge
local notation "FirstProjection" => augmentCase arity cell shape assoc cut extra bound i

variable (absentTarget : ∀ {k}, shape.Edge j k → ¬shape.rank k < cut)

/-- With two unanchored vertices, the same two exterior operations
    supply the full parameter line, under the exact arity change. -/
theorem absent_filling (absentSource : ∀ {k}, shape.Edge i k → ¬shape.rank k < cut)
    {d : Nat} (box : Box (Project i (.absent (@absentSource))) d)
    (ok : Cofibrations.original.allows box.extent) :
    (Move (.absent (@absentSource)) (.absent (@absentTarget))).value.apply
        ((Picked i (.absent (@absentSource))).cchmFilling.fill box ok) =
      (Picked j (.absent (@absentTarget))).cchmFilling.fill
        ((Move (.absent (@absentSource)) (.absent (@absentTarget))).mapBox box) ok :=
  FamilyMap.Preserves.filling _ (SignatureNativeRoofExteriorProfiles.move_preserves arity cell (shape.arrow edge))
    (fun d => Extent.newest_allowed d false) box ok

variable (first : Cone (predecessorShape (complete arity cell shape cut extra) assoc (Nat.le_of_lt (bound i))) cut)

local notation "First" => shape.arrow first.anchor.2
local notation "Chart" => SignatureNativeReedyOriginalAnchorChart.family arity cell shape assoc cut extra bound first
local notation "Canon" => forgetAnchor arity cell First (shape.arrow edge)
local notation "Apex" => shape.sort first.anchor.1

/-- Forgetting an anchor only requires the two original exterior
    responses at the projected box in that anchor. -/
theorem from_anchor_filling {d : Nat} (box : Box (Project i (.anchored first)) d)
    (ok : Cofibrations.original.allows box.extent)
    (keepsLeft : let ask := ((Chart).thenFamily (toAnchor arity cell First)).mapBox box
      (Apex).left.value.apply ((Apex).apex.family.kan.cchmFilling.fill ask ok) =
        X.family.kan.cchmFilling.fill ((Apex).left.display.value.mapBox ask) ok)
    (keepsRight : let ask := ((Chart).thenFamily (toAnchor arity cell First)).mapBox box
      (Apex).right.value.apply ((Apex).apex.family.kan.cchmFilling.fill ask ok) =
        Y.family.kan.cchmFilling.fill ((Apex).right.display.value.mapBox ask) ok) :
    (Move (.anchored first) (.absent (@absentTarget))).value.apply
        ((Picked i (.anchored first)).cchmFilling.fill box ok) =
      (Picked j (.absent (@absentTarget))).cchmFilling.fill
        ((Move (.anchored first) (.absent (@absentTarget))).mapBox box) ok := by
  rw [anchored_parameterKan arity cell shape assoc cut extra bound first]
  let actual := Move (.anchored first) (.absent (@absentTarget))
  let target := SignatureNativeRoofExteriorProfiles.kan arity cell (shape.sort j)
  let request := (Chart).mapBox box
  have same : actual = (Chart).thenFamily Canon := FamilyMap.equal_of_value_eq fun point => congrArg
    (fun map => map.apply point)
    (SignatureNativeReedyOriginalAnchorChart.absent_reads arity cell shape assoc cut extra bound first edge (@absentTarget))
  have firstRead := FamilyMap.Preserves.filling (Chart)
    (SignatureNativeReedyOriginalAnchorChart.preserves arity cell shape assoc cut extra bound first)
    (fun d => Extent.newest_allowed d false) box ok
  have exactBox := FamilyMap.mapBox_then (Chart) (toAnchor arity cell First) box
  have movedBox := (FamilyMap.mapBox_then (Chart) Canon box).trans (congrArg (fun move => move.mapBox box) same.symm)
  have leftRead : (Apex).left.value.apply ((Apex).apex.family.kan.cchmFilling.fill
        ((toAnchor arity cell First).mapBox request) ok) =
      X.family.kan.cchmFilling.fill ((Apex).left.display.value.mapBox ((toAnchor arity cell First).mapBox request)) ok :=
    fill_retag (Apex).left.display.value (Apex).apex.family.kan X.family.kan exactBox ok ok keepsLeft
  have rightRead : (Apex).right.value.apply ((Apex).apex.family.kan.cchmFilling.fill
        ((toAnchor arity cell First).mapBox request) ok) =
      Y.family.kan.cchmFilling.fill ((Apex).right.display.value.mapBox ((toAnchor arity cell First).mapBox request)) ok :=
    fill_retag (Apex).right.display.value (Apex).apex.family.kan Y.family.kan exactBox ok ok keepsRight
  let filled := (SignatureNativeReedyOriginalAnchorChart.kan arity cell shape assoc cut extra bound first).cchmFilling.fill box ok
  exact (congrArg (fun move => move.value.apply filled) same).trans
    ((congrArg (Canon).value.apply firstRead).trans
      ((forgetAnchor_filling arity cell First (shape.arrow edge) request ok leftRead rightRead).trans
        (target.cchmFilling.fill_equal movedBox ok ok)))

variable (coverage : ∀ k, cut ≤ shape.rank k → BoundaryCase arity cell shape assoc cut extra k (bound k))

local notation "Kind" => kind arity cell shape assoc cut extra bound coverage

theorem source_absent {missing : ∀ {k}, shape.Edge i k → ¬shape.rank k < cut}
    (source : Kind i = .absent (@missing)) {d : Nat}
    (box : Box (SignatureNativeReedyRoofAugmentedProfile.inputOver arity cell shape cut extra bound i) d)
    (ok : Cofibrations.original.allows box.extent) :
    ParameterFillingAgrees arity cell shape assoc cut extra bound coverage edge box ok := by
  let interior := Nat.le_of_not_gt (missing edge)
  cases casesAt : coverage j interior with
  | absent other =>
    have target : Kind j = .absent (@other) := by
      unfold kind
      rw [dite_eq_right (missing edge), casesAt]
    exact of_cases arity cell shape assoc cut extra bound edge coverage source target box ok
      (absent_filling arity cell shape assoc cut extra bound edge (@other) (@missing)
        ((FirstProjection (.absent (@missing))).mapBox box) ok)
  | anchored cone =>
    exact (missing (shape.compose edge cone.anchor.2) cone.present).elim

end
end NatCubical.Glue.Sections.SignatureNativeScopedReedyAbsentFilling
