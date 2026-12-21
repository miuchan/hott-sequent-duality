import CubicalSignatureNativeSameCarrierConnector
import CubicalSignatureNativeCheckedTorusShapeKanBridge
import CubicalSignatureNativeJointRefinementConnector

namespace NatCubical.Glue.Sections.SignatureNativeSameCarrierNamedConnector

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSameCarrierConnector (Carrier step projects chosen lower upper lower_preserves upper_preserves lower_uniform)
open SignatureNativeJointRefinementConnector (connectorName connector_small name_left name_right)
open SignatureNativeCheckedTorusShapeKanBridge (nameModel nameArrow nameArrow_preserves nameArrow_marked rawMatch)
open SignatureNativeSmallKanDisplay (iso decode)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} (arity : Shape P.paths) (cell : Context.{u}) (old : P.models.Obj)
  {E M : Context.{u}} (matching : Map E M) (index : Map M (arity.space old))

private abbrev over := matching.thenMap index
private abbrev probes := Product cell (arity.space old)

private def swap {F G : Context.{u}} : Map (Product F G) (Product G F) :=
  ⟨Prod.swap, fun _ _ => rfl⟩

/-- Read the named small endpoint of a physical carrier, retaining the
    exact displayed chart and earlier arrow. -/
structure Endpoint (target : Model (attachment arity cell))
    (physicalName : FamilyMap (snd cell (arity.space old)) (over arity old matching index) (Map.identityMap _)) where
  earlier : P.models.Hom old target.old
  family : FamilyMap (over arity old matching index) target.project (arity.change earlier)
  chart : Iso E target.total
  chart_reads : chart.forward = family.value
  reads : physicalName.value.thenMap family.value =
    (tensor (Map.identityMap cell) (arity.change earlier)).thenMap (swap.thenMap target.name.value)

section IdentityChart

variable (target : Model (attachment arity cell)) {E₀ M₀ : Context.{u}}
  (matching₀ : Map E₀ M₀) (index₀ : Map M₀ (arity.space target.old))
  (chart₀ : Iso E₀ target.total)
  (indexReads : chart₀.forward.thenMap target.project = matching₀.thenMap index₀)
  (term : FamilyMap (snd cell (arity.space target.old)) (matching₀.thenMap index₀) (Map.identityMap _))
  (nameReads : term.value.thenMap chart₀.forward = swap.thenMap target.name.value)

def identityFamily : FamilyMap (matching₀.thenMap index₀) target.project (Map.identityMap _) :=
  ⟨chart₀.forward, fun point => congrArg (fun map => map.apply point) indexReads⟩

/-- Interpret a physical chart over the same earlier object as an
    endpoint of the named connector. -/
def ofIdentity : Endpoint arity cell target.old matching₀ index₀ target term where
  earlier := P.models.id target.old
  family := ⟨chart₀.forward, fun point =>
    (congrArg (fun map => map.apply point) indexReads).trans
      (congrArg (fun map => map.apply ((matching₀.thenMap index₀).apply point)) (arity.change_id target.old)).symm⟩
  chart := chart₀
  chart_reads := rfl
  reads := nameReads.trans (Map.equal_of_apply_eq fun point =>
    congrArg (fun (map : Map (arity.space target.old) (arity.space target.old)) => target.name.value.apply (map.apply point.2, point.1)) (arity.change_id target.old).symm)

def identityLift : (ofIdentity arity cell target matching₀ index₀ chart₀ indexReads term nameReads).family.Lift where
  lift _ value _ := chart₀.backward.apply value
  lift_parameter parameter value fits :=
    (congrArg (fun map => map.apply (chart₀.backward.apply value)) indexReads).symm.trans
      ((congrArg target.project.apply (chart₀.forward_backward value)).trans
        (fits.trans (congrArg (fun map => map.apply parameter) (arity.change_id target.old))))
  lift_value _ _ _ := chart₀.forward_backward _
  ext _ reads := (chart₀.backward_forward _).symm.trans
    ((congrArg chart₀.backward.apply reads).trans (chart₀.backward_forward _))

theorem identity_keeps {physicalKan : Kan Cofibrations.original (matching₀.thenMap index₀)}
    (keeps : (identityFamily arity cell target matching₀ index₀ chart₀ indexReads).Preserves physicalKan target.family.kan) :
    (ofIdentity arity cell target matching₀ index₀ chart₀ indexReads term nameReads).family.Preserves physicalKan target.family.kan := by
  intro d box allowed
  let original := identityFamily arity cell target matching₀ index₀ chart₀ indexReads
  let paired := (ofIdentity arity cell target matching₀ index₀ chart₀ indexReads term nameReads).family
  have boxes : original.mapBox box = paired.mapBox box :=
    Box.ext_components (congrArg (fun map => map.apply box.parameter) (arity.change_id target.old)).symm rfl rfl (fun _ _ _ => rfl)
  exact (keeps box allowed).trans (target.family.kan.compose_equal boxes allowed allowed)

end IdentityChart

variable {A B₁ : Model (attachment arity cell)}
  {nameLower nameUpper : FamilyMap (snd cell (arity.space old)) (over arity old matching index) (Map.identityMap _)}
  (first : Endpoint arity cell old matching index A nameLower) (next : Endpoint arity cell old matching index B₁ nameUpper)
  (physicalSmall : Small.{u} E)
  (origin other : Kan Cofibrations.original (over arity old matching index))
  (common : Kan Cofibrations.original index)
  (originPres : (DependentSum.projectsFirst index matching).Preserves origin common)
  (otherPres : (DependentSum.projectsFirst index matching).Preserves other common)
  (relative : Kan Cofibrations.original matching)
  (track : RelativeMapHomotopy (nameLower.value.thenMap matching) matching)
  (starts : (track.atEnd false).value = nameLower.value) (finishes : (track.atEnd true).value = nameUpper.value)

private abbrev sourceOver := projects matching index
private abbrev sourceSmall := connector_small (step matching) physicalSmall physicalSmall
private abbrev sourceKan := chosen matching index origin other common originPres otherPres relative

private abbrev physicalTrack : Map (probes arity cell old) (Carrier matching) :=
  connectorName (step matching) nameLower.value track starts

private def named : FamilyMap (snd cell (arity.space old)) (sourceOver arity old matching index) (Map.identityMap _) :=
  ⟨physicalTrack arity cell old matching index track starts, fun p => nameLower.over p⟩

/-- The strict two-leg connector reified on its original small display. -/
def model : Model (attachment arity cell) :=
  nameModel arity cell old (sourceOver arity old matching index) (sourceSmall matching physicalSmall)
    (sourceKan arity old matching index origin other common originPres otherPres relative)
    (named arity cell old matching index track starts)

private def lowerFamily (target : Model (attachment arity cell))
    (map : Endpoint arity cell old matching index target nameLower) :
    FamilyMap (sourceOver arity old matching index) target.project (arity.change map.earlier) :=
  ⟨(lower matching index).value.thenMap map.family.value,
    fun p => (map.family.over ((lower matching index).value.apply p)).trans
      (congrArg (arity.change map.earlier).apply ((lower matching index).over p))⟩

private def upperFamily (target : Model (attachment arity cell))
    (map : Endpoint arity cell old matching index target nameUpper) :
    FamilyMap (sourceOver arity old matching index) target.project (arity.change map.earlier) :=
  ⟨(upper matching index).value.thenMap map.family.value,
    fun p => (map.family.over ((upper matching index).value.apply p)).trans
      (congrArg (arity.change map.earlier).apply ((upper matching index).over p))⟩

private theorem readsLower :
    (named arity cell old matching index track starts).value.thenMap (lowerFamily arity cell old matching index A first).value =
      (tensor (Map.identityMap cell) (arity.change first.earlier)).thenMap (swap.thenMap A.name.value) :=
  first.reads

include finishes in
private theorem readsUpper :
    (named arity cell old matching index track starts).value.thenMap (upperFamily arity cell old matching index B₁ next).value =
      (tensor (Map.identityMap cell) (arity.change next.earlier)).thenMap (swap.thenMap B₁.name.value) :=
  (congrArg (fun map => map.thenMap next.family.value) finishes).trans next.reads

def toFirst : Arrow (model arity cell old matching index physicalSmall origin other common originPres otherPres relative track starts) A :=
  nameArrow arity cell old (sourceOver arity old matching index) (sourceSmall matching physicalSmall)
    (sourceKan arity old matching index origin other common originPres otherPres relative)
    (named arity cell old matching index track starts) first.earlier
    (lowerFamily arity cell old matching index A first) (readsLower arity cell old matching index first track starts)

def toNext : Arrow (model arity cell old matching index physicalSmall origin other common originPres otherPres relative track starts) B₁ :=
  nameArrow arity cell old (sourceOver arity old matching index) (sourceSmall matching physicalSmall)
    (sourceKan arity old matching index origin other common originPres otherPres relative)
    (named arity cell old matching index track starts) next.earlier
    (upperFamily arity cell old matching index B₁ next) (readsUpper arity cell old matching index next track starts finishes)

theorem first_preserves (keep : first.family.Preserves origin A.family.kan) :
    (toFirst arity cell old matching index first physicalSmall origin other common originPres otherPres relative track starts).display.value.Preserves
      (model arity cell old matching index physicalSmall origin other common originPres otherPres relative track starts).family.kan
      A.family.kan := by
  apply nameArrow_preserves
  intro d box allowed
  let L := lower matching index
  have mapped : first.family.mapBox (L.mapBox box) = (lowerFamily arity cell old matching index A first).mapBox box :=
    Box.ext_components rfl rfl rfl (fun _ _ _ => rfl)
  exact (congrArg first.family.value.apply (lower_preserves matching index origin other common originPres otherPres relative box allowed)).trans
    ((keep (L.mapBox box) allowed).trans (A.family.kan.compose_equal mapped allowed allowed))

theorem next_preserves (keep : next.family.Preserves other B₁.family.kan) :
    (toNext arity cell old matching index next physicalSmall origin other common originPres otherPres relative track starts finishes).display.value.Preserves
      (model arity cell old matching index physicalSmall origin other common originPres otherPres relative track starts).family.kan
      B₁.family.kan := by
  apply nameArrow_preserves
  intro d box allowed
  let R := upper matching index
  have mapped : next.family.mapBox (R.mapBox box) = (upperFamily arity cell old matching index B₁ next).mapBox box :=
    Box.ext_components rfl rfl rfl (fun _ _ _ => rfl)
  exact (congrArg next.family.value.apply (upper_preserves matching index origin other common originPres otherPres relative box allowed)).trans
    ((keep (R.mapBox box) allowed).trans (B₁.family.kan.compose_equal mapped allowed allowed))

private def pack : Map E ((arity.change first.earlier).pullback A.project) where
  apply p := ⟨(first.family.value.apply p, (over arity old matching index).apply p), (first.family.over p).symm⟩
  natural p sub := Subtype.ext (Prod.ext (first.family.value.natural p sub) ((over arity old matching index).natural p sub))

private def unpack (lift : first.family.Lift) : Map ((arity.change first.earlier).pullback A.project) E where
  apply p := lift.lift p.val.2 p.val.1 p.property.symm
  natural _p sub := lift.ext
    (((over arity old matching index).natural _ sub).symm.trans
      ((congrArg (fun x => (arity.space old).restrict x sub) (lift.lift_parameter _ _ _)).trans
        (lift.lift_parameter _ _ _).symm))
    ((first.family.value.natural _ sub).symm.trans
      ((congrArg (fun x => A.total.restrict x sub) (lift.lift_value _ _ _)).trans
        (lift.lift_value _ _ _).symm))

private def rawUniform (lift : first.family.Lift) :
    UniformFillers (over := rawMatch arity cell old (sourceOver arity old matching index) first.earlier
      (lowerFamily arity cell old matching index A first)) Cofibrations.original :=
  UniformFillers.retract (larger := (lower matching index).value)
    { intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := unpack arity cell old matching index first lift
      backBase := pack arity cell old matching index first
      intoSquare p := lift.ext
        (((lower matching index).over p).trans (lift.lift_parameter _ _ _).symm) (lift.lift_value _ _ _).symm
      backSquare p := Subtype.ext (Prod.ext rfl ((lower matching index).over p))
      domainCancel _ := rfl
      baseCancel _p := Subtype.ext (Prod.ext (lift.lift_value _ _ _) (lift.lift_parameter _ _ _)) }
    (lower_uniform matching index relative)

theorem first_marked (mark : P.Marked first.earlier) (lift : first.family.Lift) :
    Marked (attachment arity cell)
      (toFirst arity cell old matching index first physicalSmall origin other common originPres otherPres relative track starts) :=
  nameArrow_marked arity cell old (sourceOver arity old matching index) (sourceSmall matching physicalSmall)
    (sourceKan arity old matching index origin other common originPres otherPres relative)
    (named arity cell old matching index track starts) first.earlier
    (lowerFamily arity cell old matching index A first) (readsLower arity cell old matching index first track starts)
    mark (rawUniform arity cell old matching index first relative lift)

abbrev sourceIso :
    Iso (Carrier matching) (model arity cell old matching index physicalSmall origin other common originPres otherPres relative track starts).total :=
  (iso (sourceOver arity old matching index) (sourceSmall matching physicalSmall)).symm

theorem source_index :
    (sourceIso arity cell old matching index physicalSmall origin other common originPres otherPres relative track starts).backward.thenMap
      (sourceOver arity old matching index) =
    (model arity cell old matching index physicalSmall origin other common originPres otherPres relative track starts).project :=
  Map.equal_of_apply_eq (decode (sourceOver arity old matching index) (sourceSmall matching physicalSmall)).over

theorem read_first :
    (sourceIso arity cell old matching index physicalSmall origin other common originPres otherPres relative track starts).backward.thenMap
      ((lower matching index).value.thenMap first.chart.forward) =
    (toFirst arity cell old matching index first physicalSmall origin other common originPres otherPres relative track starts).value :=
  congrArg (fun map => (sourceIso arity cell old matching index physicalSmall origin other common originPres otherPres relative track starts).backward.thenMap
    ((lower matching index).value.thenMap map)) first.chart_reads

theorem read_next :
    (sourceIso arity cell old matching index physicalSmall origin other common originPres otherPres relative track starts).backward.thenMap
      ((upper matching index).value.thenMap next.chart.forward) =
    (toNext arity cell old matching index next physicalSmall origin other common originPres otherPres relative track starts finishes).value :=
  congrArg (fun map => (sourceIso arity cell old matching index physicalSmall origin other common originPres otherPres relative track starts).backward.thenMap
    ((upper matching index).value.thenMap map)) next.chart_reads

end
end NatCubical.Glue.Sections.SignatureNativeSameCarrierNamedConnector
