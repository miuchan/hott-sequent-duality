import CubicalSignatureNativeRelativeStationaryRoof

namespace NatCubical.Glue.Sections.SignatureNativeRelativeStationaryBoundary

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category Profile request index)
open SignatureNativeRelativeRoofRendering (Rendering Chart roofOf)
open SignatureNativeRelativeRoofRenaming (rawOriginal)
open SignatureNativeRelativeStationaryRoof (exteriorIndex pathProject pathKan)
open SignatureNativeStationaryJointPath (Total exterior evaluate)
open SignatureNativePointwiseAnchoredPath (constantFamily constant_evaluate_false identity_evaluate_constant)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)} {R : (category arity cell X Y).Obj}
  {E : Context.{u}} (profile : Map E (Profile arity cell R))
  {old : Kan Cofibrations.original (exteriorIndex arity cell profile)}
  {seed : Map R.apex.total E} {reads : seed.thenMap profile = request arity cell R}
  (render : Rendering arity cell R profile old seed reads)

private theorem keep {U V : Context.{u}} {over : Map U V} (kan : Kan Cofibrations.original over) :
    (FamilyMap.identityFamily over).Preserves kan kan := FamilyMap.identity_preserves kan
private abbrev input := exteriorIndex arity cell profile
private abbrev eval := exterior (Map.identityMap E) (input arity cell profile) false
private abbrev const := constantFamily (Map.identityMap E) (input arity cell profile)

/-- At a retained vertex the augmented profile is the entire carrier.
    Reuse the original display via the inverse constant path and
    evaluation maps. The chosen operation is preserved in both directions. -/
def chart : Chart arity cell R (pathProject arity cell (Map.identityMap E) profile)
    (pathKan arity cell (Map.identityMap E) profile old (keep old)) where
  family := render.chart.family
  encode := (eval arity cell profile).thenFamily render.chart.encode
  decode := render.chart.decode.thenFamily (const arity cell profile)
  encode_decode :=
    (congrArg (fun value : Map E E => ((eval arity cell profile).value.thenMap value).thenMap
      (const arity cell profile).value) render.chart.encode_decode).trans
      (identity_evaluate_constant (input arity cell profile))
  decode_encode :=
    (congrArg (fun value : Map E E => (render.chart.decode.value.thenMap value).thenMap render.chart.encode.value)
      (constant_evaluate_false (Map.identityMap E) (input arity cell profile))).trans render.chart.decode_encode
  encode_preserves := FamilyMap.Preserves.thenFamily
    (SignatureNativePointwiseAnchoredPath.evaluate_preserves (Map.identityMap E) (input arity cell profile) old old
      (keep old) false) render.chart.encode_preserves
  decode_preserves := FamilyMap.Preserves.thenFamily render.chart.decode_preserves
    (SignatureNativePointwiseAnchoredPath.constant_preserves (Map.identityMap E) (input arity cell profile) old old (keep old))

private theorem same_eval (side : Bool) : (exterior (Map.identityMap E) (input arity cell profile) side).value =
    (eval arity cell profile).value := by
  cases side
  · rfl
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun value => E.restrict value (BoundSides.CubeSub.close true))
      (congrArg (fun value => value.val.2) point.property)).trans (restrict_weaken_close E _ true)

/-- Evaluation on the chosen retained chart is literally the identity
    map of the original displayed carrier at either endpoint. -/
theorem chart_evaluate (side : Bool) :
    (((chart arity cell profile render).decode.value.thenMap (exterior (Map.identityMap E) (input arity cell profile) side).value).thenMap
      render.chart.encode.value) = Map.identityMap render.chart.family.family.total :=
  (congrArg (fun value => (((chart arity cell profile render).decode.value.thenMap value).thenMap render.chart.encode.value))
    (same_eval arity cell profile side)).trans (chart arity cell profile render).decode_encode

section Exact

variable (line : RelativeMapHomotopy ((rawOriginal arity cell seed).thenMap (Map.identityMap E)) (Map.identityMap E))
  (starts : (line.atEnd false).value = rawOriginal arity cell seed)
  (relativeKan : Kan Cofibrations.original (Map.identityMap E))

private abbrev before := roofOf arity cell seed reads render
private abbrev common := SignatureNativeRelativeStationaryRoof.common arity cell (Map.identityMap E) profile old (keep old)
  render (chart arity cell profile render) line starts relativeKan
private abbrev ends (side : Bool) := SignatureNativeRelativeStationaryRoof.ends arity cell (Map.identityMap E) profile render line side
private abbrev evaluation (side : Bool) := SignatureNativeRelativeStationaryRoof.evaluation arity cell (Map.identityMap E) profile
  old (keep old) render (chart arity cell profile render) line starts relativeKan side

private theorem path_lower_name :
    (SignatureNativeRelativeStationaryRoof.pathName arity cell (Map.identityMap E) line starts).thenMap
      (eval arity cell profile).value = rawOriginal arity cell seed :=
  (SignatureNativeStationaryJointPath.name_evaluate (Map.identityMap E) (rawOriginal arity cell seed) line starts false).trans starts

private theorem apex_exact : (common arity cell profile render line starts relativeKan).apex = (before arity cell profile render).apex := by
  apply congrArg (Model.mk (before arity cell profile render).apex.display)
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg (fun map => render.chart.encode.value.apply (map.apply point))
    (path_lower_name arity cell profile line starts)

include starts in
theorem ends_exact (side : Bool) : ends arity cell profile render line side = before arity cell profile render := by
  have sameName : (line.atEnd side).value = rawOriginal arity cell seed :=
    (SignatureNativeStationaryJointPath.name_evaluate (Map.identityMap E) (rawOriginal arity cell seed) line starts side).symm.trans
      ((congrArg (SignatureNativeRelativeStationaryRoof.pathName arity cell (Map.identityMap E) line starts).thenMap
        (same_eval arity cell profile side)).trans (path_lower_name arity cell profile line starts))
  exact (congrArg (SignatureNativeRelativeRoofRenaming.roof arity cell render)
    (SignatureNativeRelativeRoofRenaming.Name.ext arity cell profile seed sameName)).trans
      (SignatureNativeRelativeRoofRenaming.original_roof arity cell render)

private theorem read_identity {A B T : Model (attachment arity cell)} (f : Arrow A B)
    (atA : A = T) (atB : B = T) (earlier : HEq f.old (P.models.id T.old))
    (value : HEq f.value (Map.identityMap T.total)) : HEq f (Arrow.id T) := by
  cases atA
  cases atB
  exact heq_of_eq (Arrow.ext (eq_of_heq earlier) (eq_of_heq value))

theorem evaluation_value (side : Bool) : HEq (evaluation arity cell profile render line starts relativeKan side).value
    (Arrow.id (before arity cell profile render).apex) :=
  read_identity arity cell (evaluation arity cell profile render line starts relativeKan side).value
    (apex_exact arity cell profile render line starts relativeKan)
    (congrArg (fun roof : (category arity cell X Y).Obj => roof.apex) (ends_exact arity cell profile render line starts side))
    HEq.rfl (heq_of_eq (chart_evaluate arity cell profile render side))

private theorem roof_ext {first next : (category arity cell X Y).Obj}
    (same : first.apex = next.apex) (left : HEq first.left next.left) (right : HEq first.right next.right) : first = next := by
  cases first
  cases next
  cases same
  cases eq_of_heq left
  cases eq_of_heq right
  rfl

private theorem common_law {A B T Z : Model (attachment arity cell)} {f : Arrow A B} {g : Arrow B Z} {h : Arrow T Z}
    (dom : A = T) (cod : B = T) (same : HEq f (Arrow.id T)) (sameLeg : HEq g h) : HEq (f.thenDo g) h := by
  cases dom
  cases cod
  cases eq_of_heq same
  cases eq_of_heq sameLeg
  exact heq_of_eq ((SignatureNativeSmallAttachmentModels.category (attachment arity cell)).id_then h)

private theorem left_eq {first next : (category arity cell X Y).Obj} (same : first = next) : HEq first.left next.left := by
  cases same
  rfl

private theorem right_eq {first next : (category arity cell X Y).Obj} (same : first = next) : HEq first.right next.right := by
  cases same
  rfl

/-- At a retained full-carrier profile the common roof itself is the
    original physical roof, and both comparisons are identity refinements. -/
theorem common_exact : common arity cell profile render line starts relativeKan = before arity cell profile render :=
  roof_ext arity cell (apex_exact arity cell profile render line starts relativeKan)
    (common_law arity cell (apex_exact arity cell profile render line starts relativeKan)
      (congrArg (fun roof : (category arity cell X Y).Obj => roof.apex) (ends_exact arity cell profile render line starts false))
      (evaluation_value arity cell profile render line starts relativeKan false)
      (left_eq arity cell (ends_exact arity cell profile render line starts false)))
    (common_law arity cell (apex_exact arity cell profile render line starts relativeKan)
      (congrArg (fun roof : (category arity cell X Y).Obj => roof.apex) (ends_exact arity cell profile render line starts false))
      (evaluation_value arity cell profile render line starts relativeKan false)
      (right_eq arity cell (ends_exact arity cell profile render line starts false)))

private theorem refine_read {S T U V : (category arity cell X Y).Obj}
    {f : (category arity cell X Y).Hom S T} {g : (category arity cell X Y).Hom U V}
    (source : S = U) (target : T = V) (same : HEq f.value g.value) : HEq f g := by
  cases source
  cases target
  exact heq_of_eq (Cocycle.Refinement.ext _ (eq_of_heq same))

theorem evaluation_exact (side : Bool) : HEq (evaluation arity cell profile render line starts relativeKan side)
    ((category arity cell X Y).id (before arity cell profile render)) :=
  refine_read arity cell (common_exact arity cell profile render line starts relativeKan)
    (ends_exact arity cell profile render line starts side)
    (evaluation_value arity cell profile render line starts relativeKan side)

end Exact

end
end NatCubical.Glue.Sections.SignatureNativeRelativeStationaryBoundary
