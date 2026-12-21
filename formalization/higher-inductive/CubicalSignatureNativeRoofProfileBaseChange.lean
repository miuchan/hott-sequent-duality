import CubicalSignatureNativeRoofExteriorProfiles

namespace NatCubical.Glue.Sections.SignatureNativeRoofProfileBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (pairChange)
open SignatureNativeRoofExteriorProfiles (category Profile index request move profile_ext)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  {R A : (category arity cell X Y).Obj} (edge : (category arity cell X Y).Hom R A)

abbrev change := arity.change edge.value.old

private theorem left_base :
    (change arity cell edge).thenMap (arity.change A.left.old) = arity.change R.left.old :=
  (arity.change_comp edge.value.old A.left.old).symm.trans (congrArg (fun f => arity.change f.old) edge.left)

private theorem right_base :
    (change arity cell edge).thenMap (arity.change A.right.old) = arity.change R.right.old :=
  (arity.change_comp edge.value.old A.right.old).symm.trans (congrArg (fun f => arity.change f.old) edge.right)

/-- Change a paired exterior profile by literal base change in its
    original arity. The two underlying endpoint cubes are unchanged. -/
def profileLift : (pairChange arity cell R A edge).Lift where
  lift parameter value fits :=
    ⟨(⟨(value.val.1.val.1, parameter),
      (congrArg (fun map => map.apply parameter) (right_base arity cell edge)).symm.trans
        ((congrArg (arity.change A.right.old).apply fits.symm).trans
          ((congrArg (arity.change A.right.old).apply value.property).trans value.val.1.property))⟩,
      ⟨(value.val.2.val.1, parameter),
        (congrArg (fun map => map.apply parameter) (left_base arity cell edge)).symm.trans
          ((congrArg (arity.change A.left.old).apply fits.symm).trans value.val.2.property)⟩), rfl⟩
  lift_parameter _ _ _ := rfl
  lift_value _ _ fits := profile_ext arity cell fits.symm rfl rfl
  ext eqBase eqValue := profile_ext arity cell eqBase
    (congrArg (SignatureNativeRoofExteriorProfiles.left arity cell A).value.apply eqValue)
    (congrArg (SignatureNativeRoofExteriorProfiles.right arity cell A).value.apply eqValue)

abbrev anchored := (request arity cell A).pullback (move arity cell edge)

abbrev pulled := A.apex.project.pullback (change arity cell edge)

private def toPulled : Map (anchored arity cell edge) (pulled arity cell edge) where
  apply point := ⟨((index arity cell R).apply point.val.1, point.val.2),
    (congrArg (index arity cell A).apply point.property).trans ((pairChange arity cell R A edge).over point.val.1)⟩
  natural point sub := Subtype.ext (Prod.ext ((index arity cell R).natural point.val.1 sub) rfl)

private def fromPulled : Map (pulled arity cell edge) (anchored arity cell edge) where
  apply point := ⟨((profileLift arity cell edge).lift point.val.1 ((request arity cell A).apply point.val.2) point.property,
    point.val.2), ((profileLift arity cell edge).lift_value point.val.1 ((request arity cell A).apply point.val.2) point.property).symm⟩
  natural point sub := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    apply (profileLift arity cell edge).ext
    · exact ((index arity cell R).natural
          ((profileLift arity cell edge).lift point.val.1 ((request arity cell A).apply point.val.2) point.property) sub).symm.trans
        (congrArg (fun value => (arity.space R.apex.old).restrict value sub)
          ((profileLift arity cell edge).lift_parameter point.val.1 ((request arity cell A).apply point.val.2) point.property))
    · exact (((move arity cell edge).natural
          ((profileLift arity cell edge).lift point.val.1 ((request arity cell A).apply point.val.2) point.property) sub).symm.trans
        (congrArg (fun value => (Profile arity cell A).restrict value sub)
          ((profileLift arity cell edge).lift_value point.val.1 ((request arity cell A).apply point.val.2) point.property))).trans
        (((request arity cell A).natural point.val.2 sub).trans
          ((profileLift arity cell edge).lift_value ((pulled arity cell edge).restrict point sub).val.1
            ((request arity cell A).apply ((pulled arity cell edge).restrict point sub).val.2)
            ((pulled arity cell edge).restrict point sub).property).symm)

/-- An anchored profile is the pullback of the actual original anchor
    display. This requires no preservation of Kan by the anchor's
    exterior legs or by the original refinement. -/
def chart : Iso (anchored arity cell edge) (pulled arity cell edge) where
  forward := toPulled arity cell edge
  backward := fromPulled arity cell edge
  backward_forward point :=
    let pulledPoint := (toPulled arity cell edge).apply point
    let canonical := (profileLift arity cell edge)
    Subtype.ext (Prod.ext (canonical.ext
      (canonical.lift_parameter pulledPoint.val.1 ((request arity cell A).apply pulledPoint.val.2) pulledPoint.property)
      ((canonical.lift_value pulledPoint.val.1 ((request arity cell A).apply pulledPoint.val.2) pulledPoint.property).trans point.property)) rfl)
  forward_backward point := Subtype.ext (Prod.ext
    ((profileLift arity cell edge).lift_parameter point.val.1 ((request arity cell A).apply point.val.2) point.property) rfl)

abbrev arityProjection := ((request arity cell A).pullbackProjection (move arity cell edge)).thenMap (index arity cell R)

def toAnchor : FamilyMap (arityProjection arity cell edge) A.apex.project (change arity cell edge) :=
  ⟨(request arity cell A).pullbackForget (move arity cell edge), fun point =>
    (congrArg (index arity cell A).apply point.property).trans ((pairChange arity cell R A edge).over point.val.1)⟩

def anchorLift : (toAnchor arity cell edge).Lift where
  lift parameter value fits := (fromPulled arity cell edge).apply ⟨(parameter, value), fits⟩
  lift_parameter parameter value fits := congrArg (fun point => point.val.1)
    ((chart arity cell edge).forward_backward ⟨(parameter, value), fits⟩)
  lift_value _ _ _ := rfl
  ext {_ first next} sameParam sameAnchor :=
    ((chart arity cell edge).backward_forward first).symm.trans
      ((congrArg (fromPulled arity cell edge).apply (Subtype.ext (Prod.ext sameParam sameAnchor))).trans
        ((chart arity cell edge).backward_forward next))

def chosen : Kan Cofibrations.original (arityProjection arity cell edge) :=
  (anchorLift arity cell edge).liftKan A.apex.family.kan

theorem preserves : (toAnchor arity cell edge).Preserves (chosen arity cell edge) A.apex.family.kan :=
  (anchorLift arity cell edge).liftKan_preserves A.apex.family.kan

end
end NatCubical.Glue.Sections.SignatureNativeRoofProfileBaseChange
