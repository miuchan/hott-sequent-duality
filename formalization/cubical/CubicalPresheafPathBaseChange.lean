import CubicalPresheafPathKan
import CubicalFibrantReindexIso

namespace NatCubical.Glue.Sections.PathLine

open BoundSides (CubeSub Dimension)

universe v w x y z t

variable {oldBase : Presheaf.{v}} {oldFamily : Presheaf.{w}} {oldContext : Presheaf.{x}}
  {newBase : Presheaf.{y}} {newFamily : Presheaf.{z}} {newContext : Presheaf.{t}}
  {oldOver : Map oldFamily oldContext} {newOver : Map newFamily newContext}
  {contextChange : Map newContext oldContext}
  (data : PathLine oldBase oldOver) (baseChange : Map newBase oldBase)

/-- A line in the new ambient context over the original line at the
changed parameter. It retains the whole path name rather than just its ends. -/
structure LinePull (contextChange : Map newContext oldContext) where
  line : ∀ {d}, newBase.At d → newContext.At (d+1)
  natural : ∀ {d e} (parameter : newBase.At d) (sub : CubeSub d e),
    newContext.restrict (line parameter) sub.lift = line (newBase.restrict parameter sub)
  over : ∀ {d} (parameter : newBase.At d),
    contextChange.apply (line parameter) = data.line (baseChange.apply parameter)

namespace LinePull

variable {data baseChange} (shape : LinePull data baseChange contextChange)
  (ambient : FamilyMap newOver oldOver contextChange) (lift : ambient.Lift)

private theorem atOldEndpoint (side : Bool) (parameter : newBase.At d) :
    oldOver.apply ((data.endpoint side).apply (baseChange.apply parameter)) =
      contextChange.apply (newContext.restrict (shape.line parameter) (CubeSub.close side)) :=
  (data.endpoint_at side (baseChange.apply parameter)).trans
    ((congrArg (fun line => oldContext.restrict line (CubeSub.close side)) (shape.over parameter).symm).trans
      (contextChange.natural (shape.line parameter) (CubeSub.close side)))

private def endpointValue (side : Bool) (parameter : newBase.At d) : newFamily.At d :=
  lift.lift (newContext.restrict (shape.line parameter) (CubeSub.close side))
    ((data.endpoint side).apply (baseChange.apply parameter)) (shape.atOldEndpoint side parameter)

private theorem endpointValue_at (side : Bool) (parameter : newBase.At d) :
    newOver.apply (shape.endpointValue ambient lift side parameter) =
      newContext.restrict (shape.line parameter) (CubeSub.close side) :=
  lift.lift_parameter _ _ _

private theorem endpointValue_maps (side : Bool) (parameter : newBase.At d) :
    ambient.value.apply (shape.endpointValue ambient lift side parameter) =
      (data.endpoint side).apply (baseChange.apply parameter) :=
  lift.lift_value _ _ _

/-- The two endpoints are obtained by the same Cartesian ambient lift
used below on full paths. In particular they are natural in parameters. -/
def endpoint (side : Bool) : Map newBase newFamily where
  apply := shape.endpointValue ambient lift side
  natural parameter sub := by
    apply lift.ext
    · exact (newOver.natural _ sub).symm.trans
        ((congrArg (fun value => newContext.restrict value sub) (shape.endpointValue_at ambient lift side parameter)).trans
          ((Box.end_restrict (shape.line parameter) sub side).trans
            ((congrArg (fun value => newContext.restrict value (CubeSub.close side)) (shape.natural parameter sub)).trans
              (shape.endpointValue_at ambient lift side (newBase.restrict parameter sub)).symm)))
    · exact (ambient.value.natural _ sub).symm.trans
        ((congrArg (fun value => oldFamily.restrict value sub) (shape.endpointValue_maps ambient lift side parameter)).trans
          (((data.endpoint side).natural (baseChange.apply parameter) sub).trans
            ((congrArg (data.endpoint side).apply (baseChange.natural parameter sub)).trans
              (shape.endpointValue_maps ambient lift side (newBase.restrict parameter sub)).symm)))

def path : PathLine newBase newOver where
  line := shape.line
  natural := shape.natural
  endpoint := shape.endpoint ambient lift
  endpoint_at := shape.endpointValue_at ambient lift

theorem endpoint_maps (side : Bool) (parameter : newBase.At d) :
    ambient.value.apply (((shape.path ambient lift).endpoint side).apply parameter) =
      (data.endpoint side).apply (baseChange.apply parameter) :=
  shape.endpointValue_maps ambient lift side parameter

def mapMember {parameter : newBase.At d} (member : (shape.path ambient lift).Member parameter) :
    data.Member (baseChange.apply parameter) where
  value := ambient.value.apply member.value
  atLine := (ambient.over member.value).trans ((congrArg contextChange.apply member.atLine).trans (shape.over parameter))
  endpoint side := (ambient.value.natural member.value (CubeSub.close side)).trans
    ((congrArg ambient.value.apply (member.endpoint side)).trans (shape.endpoint_maps ambient lift side parameter))

theorem mapMember_evaluate {parameter : newBase.At d} (member : (shape.path ambient lift).Member parameter)
    (position : Dimension d) :
    (shape.mapMember ambient lift member).evaluate position = ambient.value.apply (member.evaluate position) :=
  ambient.value.natural member.value (FibreAxes.specialize position)

def pathMap : FamilyMap (shape.path ambient lift).displayed.projection data.displayed.projection baseChange where
  value :=
    { apply := fun value => ⟨baseChange.apply value.1, shape.mapMember ambient lift value.2⟩
      natural := fun value sub => Sigma.ext (baseChange.natural value.1 sub)
        (Member.heq_value (baseChange.natural value.1 sub) (ambient.value.natural value.2.value sub.lift)) }
  over _ := rfl

private def memberValue {parameter : newBase.At d} (member : data.Member (baseChange.apply parameter)) :
    newFamily.At (d+1) :=
  lift.lift (shape.line parameter) member.value (member.atLine.trans (shape.over parameter).symm)

private theorem memberValue_at {parameter : newBase.At d} (member : data.Member (baseChange.apply parameter)) :
    newOver.apply (shape.memberValue ambient lift member) = shape.line parameter :=
  lift.lift_parameter _ _ _

private theorem memberValue_maps {parameter : newBase.At d} (member : data.Member (baseChange.apply parameter)) :
    ambient.value.apply (shape.memberValue ambient lift member) = member.value :=
  lift.lift_value _ _ _

def liftMember {parameter : newBase.At d} (member : data.Member (baseChange.apply parameter)) :
    (shape.path ambient lift).Member parameter where
  value := shape.memberValue ambient lift member
  atLine := shape.memberValue_at ambient lift member
  endpoint side := by
    apply lift.ext
    · exact (newOver.natural _ (CubeSub.close side)).symm.trans
        ((congrArg (fun value => newContext.restrict value (CubeSub.close side)) (shape.memberValue_at ambient lift member)).trans
          (shape.endpointValue_at ambient lift side parameter).symm)
    · exact (ambient.value.natural _ (CubeSub.close side)).symm.trans
        ((congrArg (fun value => oldFamily.restrict value (CubeSub.close side)) (shape.memberValue_maps ambient lift member)).trans
          ((member.endpoint side).trans (shape.endpoint_maps ambient lift side parameter).symm))

private theorem castMember {parameter next : oldBase.At d} (same : parameter = next)
    (member : data.Member parameter) : (same ▸ member : data.Member next).value = member.value := by
  cases same
  rfl

/-- Every old path lifts uniquely over the fixed new parameter. The
ambient lift is applied to the full value and preserves both endpoints. -/
def pathLift : (shape.pathMap ambient lift).Lift where
  lift parameter value same := by
    have atParameter : value.1 = baseChange.apply parameter := same
    exact ⟨parameter, shape.liftMember ambient lift (atParameter ▸ value.2)⟩
  lift_parameter _ _ _ := rfl
  lift_value parameter value same := by
    have atParameter : value.1 = baseChange.apply parameter := same
    apply Sigma.ext atParameter.symm
    apply Member.heq_value atParameter.symm
    exact (shape.memberValue_maps ambient lift (atParameter ▸ value.2)).trans (castMember atParameter value.2)
  ext := by
    intro d left right parameters values
    apply Sigma.ext parameters
    apply Member.heq_value parameters
    apply lift.ext
    · exact left.2.atLine.trans ((congrArg shape.line parameters).trans right.2.atLine.symm)
    · exact congrArg (fun value : data.displayed.total.At d => value.2.value) values

/-- Both endpoint walls and the given exterior wall commute with assembly
of the enlarged ambient open box, including its full cap. -/
theorem compositionBox_map (box : Box (shape.path ambient lift).displayed.projection d) :
    ambient.mapBox ((shape.path ambient lift).compositionBox box) =
      data.compositionBox ((shape.pathMap ambient lift).mapBox box) := by
  let fresh := shape.path ambient lift
  let mapped := (shape.pathMap ambient lift).mapBox box
  apply Box.ext_components
  · change contextChange.apply (newContext.restrict (shape.line box.parameter) (SquareAxes.swapFresh d)) =
      oldContext.restrict (data.line (baseChange.apply box.parameter)) (SquareAxes.swapFresh d)
    exact (contextChange.natural (shape.line box.parameter) (SquareAxes.swapFresh d)).symm.trans
      (congrArg (fun parameter => oldContext.restrict parameter (SquareAxes.swapFresh d)) (shape.over box.parameter))
  · rfl
  · rfl
  · intro e sub before after
    change ambient.value.apply ((fresh.compositionBox box).side.value sub before) =
      (data.compositionBox mapped).side.value sub after
    have onEndpoint (which : Bool) (here : (Extent.newest d which).holds sub) :
        ambient.value.apply ((fresh.compositionBox box).side.value sub before) =
          (data.compositionBox mapped).side.value sub after := by
      rw [fresh.compositionBox_side_atEndpoint box which sub here before,
        data.compositionBox_side_atEndpoint mapped which sub here after]
      exact (ambient.value.natural ((fresh.endpoint which).apply box.parameter) (exteriorMap sub).lift).symm.trans
        (congrArg (fun value => oldFamily.restrict value (exteriorMap sub).lift)
          (shape.endpoint_maps ambient lift which box.parameter))
    rcases before with (zero | one) | given
    · exact onEndpoint false zero
    · exact onEndpoint true one
    · have active : (fresh.compositionBox box).extent.holds sub := .inr given
      exact (congrArg ambient.value.apply (fresh.compositionBox_side_atGiven box sub given active)).trans
        ((ambient.value.natural (box.side.value (exteriorMap sub) given).2.value
          (FibreAxes.specializePath (sub 0))).symm.trans
          (data.compositionBox_side_atGiven mapped sub given after).symm)

theorem pathMap_preserves
    {newKan : Kan Cofibrations.original newOver} {oldKan : Kan Cofibrations.original oldOver}
    (preserves : ambient.Preserves newKan oldKan) :
    (shape.pathMap ambient lift).Preserves ((shape.path ambient lift).kan newKan) (data.kan oldKan) := by
  intro d box allowed
  let fresh := shape.path ambient lift
  let mapped := (shape.pathMap ambient lift).mapBox box
  have sameParameter := (shape.pathMap ambient lift).mapBox_upper box
  apply Sigma.ext sameParameter
  apply Member.heq_value sameParameter
  exact (preserves (fresh.compositionBox box) (fresh.compositionBox_allowed box allowed)).trans
    (oldKan.compose_equal (shape.compositionBox_map ambient lift box)
      (fresh.compositionBox_allowed box allowed) (data.compositionBox_allowed mapped allowed))

theorem path_liftKan
    {newKan : Kan Cofibrations.original newOver} {oldKan : Kan Cofibrations.original oldOver}
    (preserves : ambient.Preserves newKan oldKan) :
    (shape.path ambient lift).kan newKan = (shape.pathLift ambient lift).liftKan (data.kan oldKan) :=
  (shape.pathLift ambient lift).liftKan_unique (data.kan oldKan) ((shape.path ambient lift).kan newKan)
    (shape.pathMap_preserves ambient lift preserves)

/-- An arbitrary parameter map together with a Cartesian ambient comparison
identifies the path family with the reindexed original, preserving selected Kan. -/
def reindexIso
    {newKan : Kan Cofibrations.original newOver} {oldKan : Kan Cofibrations.original oldOver}
    (preserves : ambient.Preserves newKan oldKan) :
    FibrantIso ((shape.path ambient lift).fibrant newKan) ((data.fibrant oldKan).reindex baseChange) :=
  Fibrant.reindexIso (shape.pathMap ambient lift) (shape.pathLift ambient lift)
    (shape.pathMap_preserves ambient lift preserves)

end LinePull

section Precomposition

private def precomposeShape : LinePull data baseChange (Map.identityMap oldContext) where
  line parameter := data.line (baseChange.apply parameter)
  natural parameter sub := (data.natural (baseChange.apply parameter) sub).trans
    (congrArg data.line (baseChange.natural parameter sub))
  over _ := rfl

private def identityLift (over : Map oldFamily oldContext) : (FamilyMap.identityFamily over).Lift where
  lift _ value _ := value
  lift_parameter _ _ named := named
  lift_value _ _ _ := rfl
  ext _ sameValue := sameValue

/-- Substitute arbitrary parameters into the line and both specified
endpoint sections, leaving the ambient carrier fixed. -/
def precompose : PathLine newBase oldOver :=
  (precomposeShape data baseChange).path (FamilyMap.identityFamily oldOver) (identityLift oldOver)

theorem precompose_endpoint (side : Bool) (parameter : newBase.At d) :
    (((data.precompose baseChange).endpoint side).apply parameter) =
      (data.endpoint side).apply (baseChange.apply parameter) :=
  rfl

def precomposeIso (oldKan : Kan Cofibrations.original oldOver) :
    FibrantIso ((data.precompose baseChange).fibrant oldKan) ((data.fibrant oldKan).reindex baseChange) :=
  (precomposeShape data baseChange).reindexIso (FamilyMap.identityFamily oldOver) (identityLift oldOver)
    (FamilyMap.identity_preserves oldKan)

end Precomposition

end NatCubical.Glue.Sections.PathLine
