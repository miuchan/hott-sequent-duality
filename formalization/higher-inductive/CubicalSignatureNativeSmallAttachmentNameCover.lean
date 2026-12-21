import CubicalSignatureNativeNameMappingCylinder
import CubicalSignatureNativeCheckedTorusShapeKanBridge

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentNameCover

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (Product snd tensor)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeRelativeKanCompletion (chosenKan)
open SignatureNativeNameMappingCylinder
  (cylinderSeed resolution resolvedName resolvedName_reads resolvedName_lifts resolution_small resolution_uniform)
open SignatureNativeCheckedTorusShapeKanBridge (nameModel nameArrow nameArrow_marked nameArrow_preserves rawMatch)
open SignatureNativeSmallKanDisplay (encode decode encode_decode decode_encode)
open SignatureNativeUniformNameMotion (LiftsUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

private def swap {B D : Context.{u}} : Map (Product B D) (Product D B) :=
  ⟨Prod.swap, fun _ _ => rfl⟩

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  (W : Model (attachment arity cell))
  (smallName : Small.{u} ((attachment arity cell).total W.old)) (smallTotal : Small.{u} W.total)

private abbrev original := (swap : Map (Product cell (arity.space W.old)) _).thenMap W.name.value
private abbrev relative := (resolution (original arity cell W)).project
private abbrev project := (relative arity cell W).thenMap W.project
private abbrev room := resolution_small (original arity cell W)
  (fun d => SignatureNativeRelativeKanSmallness.SmallAt.of_surjective Prod.swap
    (fun p => ⟨p.swap, rfl⟩) (smallName d)) smallTotal

private def projectedName : FamilyMap (snd cell (arity.space W.old)) (project arity cell W) (Map.identityMap _) where
  value := resolvedName (original arity cell W)
  over point := (congrArg (fun map : Map (Product cell (arity.space W.old)) W.total => W.project.apply (map.apply point))
    (resolvedName_reads (original arity cell W))).trans (W.name.over point.swap)

private abbrev chosen := DependentSum.composedKan W.family.kan (chosenKan (cylinderSeed (original arity cell W)))

/-- Reify the small original-face cover over the actual arity, retaining
    every cube of the full lifted attachment name. -/
def model : Model (attachment arity cell) :=
  nameModel arity cell W.old (project arity cell W) (room arity cell W smallName smallTotal)
    (chosen arity cell W) (projectedName arity cell W)

private abbrev base := arity.change (P.models.id W.old)
private abbrev sameBase := arity.change_id W.old

private def rawProjection : FamilyMap (project arity cell W) W.project (base arity cell W) where
  value := relative arity cell W
  over point := (congrArg (fun map => map.apply ((project arity cell W).apply point)) (sameBase arity cell W)).symm

private theorem rawName_reads :
    (projectedName arity cell W).value.thenMap (rawProjection arity cell W).value =
      (tensor (Map.identityMap cell) (base arity cell W)).thenMap (swap.thenMap W.name.value) :=
  (resolvedName_reads (original arity cell W)).trans
    (Map.equal_of_apply_eq fun point => congrArg (fun m : Map (arity.space W.old) (arity.space W.old) => W.name.value.apply (m.apply point.2, point.1))
      (sameBase arity cell W).symm)

def cover : Arrow (model arity cell W smallName smallTotal) W :=
  nameArrow arity cell W.old (project arity cell W) (room arity cell W smallName smallTotal)
    (chosen arity cell W) (projectedName arity cell W) (P.models.id W.old)
    (rawProjection arity cell W) (rawName_reads arity cell W)

private def matching : Map (resolution (original arity cell W)).total ((base arity cell W).pullback W.project) :=
  rawMatch arity cell W.old (project arity cell W) (P.models.id W.old) (rawProjection arity cell W)

private def chartTarget : Map W.total ((base arity cell W).pullback W.project) where
  apply point := ⟨(point, W.project.apply point), congrArg (fun map => map.apply (W.project.apply point)) (sameBase arity cell W)⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((W.project.natural point sub).symm))

private def matchingUniform : UniformFillers (over := matching arity cell W) Cofibrations.original :=
  UniformFillers.retract (larger := relative arity cell W) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := (base arity cell W).pullbackProjection W.project
    backBase := chartTarget arity cell W
    intoSquare _ := rfl
    backSquare _ := Subtype.ext rfl
    domainCancel _ := rfl
    baseCancel point := Subtype.ext (Prod.ext rfl (point.property.symm.trans
      (congrArg (fun map => map.apply point.val.2) (sameBase arity cell W)))) }
    (resolution_uniform (original arity cell W))

/-- The projection is marked in the geometric model category with
    its original inherited matching condition. -/
theorem cover_marked : Marked (attachment arity cell) (cover arity cell W smallName smallTotal) :=
  nameArrow_marked _ _ _ _ _ _ _ _ _ _ (P.identityMarked W.old) (matchingUniform arity cell W)

private theorem raw_preserves :
    (rawProjection arity cell W).Preserves (chosen arity cell W) W.family.kan := by
  let pj := DependentSum.projectsFirst W.project (relative arity cell W)
  have sameBox {d : Nat} (box : Box (project arity cell W) d) :
      pj.mapBox box = (rawProjection arity cell W).mapBox box :=
    Box.ext_components (congrArg (fun map => map.apply box.parameter) (sameBase arity cell W).symm) rfl rfl
      (fun _ _ _ => rfl)
  intro d box allowed
  exact (DependentSum.projectsFirst_preserves W.family.kan (chosenKan (cylinderSeed (original arity cell W))) box allowed).trans
    (W.family.kan.compose_equal (sameBox box) allowed allowed)

theorem cover_preserves :
    (cover arity cell W smallName smallTotal).display.value.Preserves
      (model arity cell W smallName smallTotal).family.kan W.family.kan :=
  nameArrow_preserves _ _ _ _ _ _ _ _ _ _ (raw_preserves arity cell W)

private abbrev smallNameValue := (model arity cell W smallName smallTotal).name.value
private abbrev encodeValue := (encode (project arity cell W) (room arity cell W smallName smallTotal)).value
private abbrev decodeValue := (decode (project arity cell W) (room arity cell W smallName smallTotal)).value

/-- The marked geometric cover has a name lifting against every
    original uniform map, including the relative endpoint projections
    used to repair a named comparison. -/
theorem name_lifts : LiftsUniform (smallNameValue arity cell W smallName smallTotal) := by
  intro E B over uniform start goal fits
  let toSmall := encodeValue arity cell W smallName smallTotal
  let fromSmall := decodeValue arity cell W smallName smallTotal
  let raw := resolvedName (original arity cell W)
  have rawFits : (swap.thenMap start).thenMap over = raw.thenMap (toSmall.thenMap goal) :=
    congrArg swap.thenMap fits
  obtain ⟨chosen, named, reads⟩ :=
    resolvedName_lifts (original arity cell W) over uniform (swap.thenMap start) (toSmall.thenMap goal) rawFits
  have retract : fromSmall.thenMap toSmall = Map.identityMap _ := decode_encode _ _
  have encodedBack : toSmall.thenMap fromSmall = Map.identityMap _ := encode_decode _ _
  refine ⟨fromSmall.thenMap chosen, ?_, ?_⟩
  · change (swap.thenMap raw).thenMap (toSmall.thenMap (fromSmall.thenMap chosen)) = start
    have rawName : (swap.thenMap raw).thenMap chosen = start := congrArg swap.thenMap named
    exact (congrArg (fun m => (swap.thenMap raw).thenMap (m.thenMap chosen)) encodedBack).trans rawName
  · change fromSmall.thenMap (chosen.thenMap over) = goal
    exact (congrArg fromSmall.thenMap reads).trans (congrArg (fun m => m.thenMap goal) retract)

end

end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentNameCover
