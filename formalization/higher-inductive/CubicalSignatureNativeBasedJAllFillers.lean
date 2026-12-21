import CubicalSignatureNativeBasedJWholeComparison

namespace NatCubical.Glue.Sections.BasedIdentity.AllMotiveFillers

open BoundSides (CubeSub)
open UnderlyingMotiveMap (Comparison)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint relativeLower relativeLowerUniform)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {C : Presheaf.{u}} {data : PointedFamily.{u,u} C} (motive : Motive.{u,u,u} data)

/-- The complete lower request for the based eliminator, before choosing a filler. -/
def request : Map data.based ((endpoint data.based false).pullback motive.over) where
  apply input :=
    ⟨(motive.method.apply input.parameter, data.contraction input),
      (data.contraction_lower input).trans (motive.atMethod input.parameter).symm⟩
  natural input sub := Subtype.ext (Prod.ext (motive.method.natural input.parameter sub)
    (data.contraction_natural input sub))

/-- All complete lifts of the actual lower request at every based argument. -/
abbrev Fillers := (relativeLower motive.over).pullback (request motive)

def argument : Map (Fillers motive) data.based :=
  (relativeLower motive.over).pullbackProjection (request motive)

def whole : Map (Fillers motive) (paths motive.total) :=
  (relativeLower motive.over).pullbackForget (request motive)

def upper : Map (Fillers motive) motive.total := (whole motive).thenMap (endpoint motive.total true)

theorem whole_cap {d : Nat} (point : (Fillers motive).At d) :
    (endpoint motive.total false).apply ((whole motive).apply point) =
      motive.method.apply ((argument motive).apply point).parameter :=
  congrArg (fun req => req.val.1) point.property

theorem whole_base {d : Nat} (point : (Fillers motive).At d) :
    motive.over.apply ((whole motive).apply point) = data.contraction ((argument motive).apply point) :=
  congrArg (fun req => req.val.2) point.property

theorem upper_over : (upper motive).thenMap motive.over = argument motive := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (motive.over.natural ((whole motive).apply point) (CubeSub.close true)).symm.trans
    ((congrArg (fun input => data.based.restrict input (CubeSub.close true)) (whole_base motive point)).trans
      (data.contraction_upper ((argument motive).apply point)))

/-- The space of complete choices over the actual argument has uniform trivial lifts. -/
def uniform : UniformFillers (over := argument motive) Cofibrations.original :=
  (relativeLowerUniform motive.over motive.kan).pullback (request motive)

/-- The original chosen `J` evaluates the upper endpoint of an actual
    section of the projection of all fillers. -/
def chosen : Map data.based (Fillers motive) where
  apply input := ⟨(input, motive.filler input), Subtype.ext (Prod.ext
    (motive.kan.cchmFilling.lower (motive.box input) (Extent.empty_allowed _)) (motive.filler_at input))⟩
  natural input sub := Subtype.ext (Prod.ext rfl (motive.filler_natural input sub))

theorem chosen_argument : (chosen motive).thenMap (argument motive) = Map.identityMap _ := rfl

theorem chosen_upper : (chosen motive).thenMap (upper motive) = motive.eliminateMap :=
  Map.equal_of_apply_eq fun input =>
    motive.kan.cchmFilling.upper (motive.box input) (Extent.empty_allowed _)

/-- Complete chosen or unchosen fillings at all actual reflexive arguments. -/
abbrev ReflexiveFillers := (argument motive).pullback data.reflexivity

abbrev reflexiveParameter := (argument motive).pullbackProjection data.reflexivity

abbrev reflexiveFiller := (argument motive).pullbackForget data.reflexivity

def reflexiveUniform : UniformFillers (over := reflexiveParameter motive) Cofibrations.original :=
  (uniform motive).pullback data.reflexivity

/-- Reverse the contraction axis at reflexivity, keeping the entire beta line. -/
def beta : Map (ReflexiveFillers motive) (paths motive.total) where
  apply point := motive.total.restrict ((whole motive).apply point.val.2) (reverseLineSub _)
  natural point sub := (restrict_reverseLine_lift motive.total _ sub).trans
    (congrArg (fun line => motive.total.restrict line (reverseLineSub _)) ((whole motive).natural point.val.2 sub))

theorem beta_lower : (beta motive).thenMap (endpoint motive.total false) =
    (reflexiveFiller motive).thenMap (upper motive) :=
  Map.equal_of_apply_eq fun point => restrict_reverseLine_close motive.total ((whole motive).apply point.val.2) false

theorem beta_upper : (beta motive).thenMap (endpoint motive.total true) =
    (reflexiveParameter motive).thenMap motive.method := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (restrict_reverseLine_close motive.total ((whole motive).apply point.val.2) true).trans
    ((whole_cap motive point.val.2).trans (congrArg (fun input => motive.method.apply input.parameter) point.property))

def chosenReflexive : Map C (ReflexiveFillers motive) where
  apply point := ⟨(point, (chosen motive).apply (data.reflexivity.apply point)), rfl⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((chosen motive).natural (data.reflexivity.apply point) sub |>.trans
    (congrArg (chosen motive).apply (data.reflexivity.natural point sub))))

theorem chosen_beta {d : Nat} (point : C.At d) :
    (beta motive).apply ((chosenReflexive motive).apply point) = motive.beta point := rfl

variable {motive} {D : Presheaf.{u}} {next : PointedFamily.{u,u} D} {after : Motive.{u,u,u} next}
  {change : Map C D} {base : PointedMap data next change} (comparison : Comparison base motive after)

/-- Bare motive maps act by transporting the whole filler. All valid
    fillers are retained, so identity and composition do not use Kan preservation. -/
def move : Map (Fillers motive) (Fillers after) where
  apply point := ⟨(base.basedMap.apply point.val.1, comparison.values.value.apply point.val.2), by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact (comparison.values.value.natural point.val.2 (CubeSub.close false)).trans
        ((congrArg comparison.values.value.apply (whole_cap motive point)).trans
          (comparison.method point.val.1.parameter))
    · exact (comparison.values.over point.val.2).trans
        ((congrArg base.basedMap.apply (whole_base motive point)).trans (base.contraction point.val.1))⟩
  natural point sub := Subtype.ext (Prod.ext (base.basedMap.natural point.val.1 sub)
    (comparison.values.value.natural point.val.2 sub.lift))

theorem move_argument : (move comparison).thenMap (argument after) = (argument motive).thenMap base.basedMap := rfl

theorem move_upper : (move comparison).thenMap (upper after) = (upper motive).thenMap comparison.values.value :=
  Map.equal_of_apply_eq fun point => comparison.values.value.natural point.val.2 (CubeSub.close true)

theorem move_id {change : Map C C} {base : PointedMap data data change} (identity : Comparison base motive motive)
    (fixedArgument : base.basedMap = Map.identityMap _) (fixedValue : identity.values.value = Map.identityMap _) :
    move identity = Map.identityMap _ :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point.val.1) fixedArgument)
    (congrArg (fun move => move.apply point.val.2) fixedValue))

theorem move_comp {E : Presheaf.{u}} {last : PointedFamily.{u,u} E} {result : Motive.{u,u,u} last}
    {further : Map D E} {nextBase : PointedMap next last further} (nextMap : Comparison nextBase after result)
    {composedChange : Map C E} {composedBase : PointedMap data last composedChange}
    (composed : Comparison composedBase motive result)
    (argumentComp : composedBase.basedMap = base.basedMap.thenMap nextBase.basedMap)
    (valueComp : composed.values.value = comparison.values.value.thenMap nextMap.values.value) :
    move composed = (move comparison).thenMap (move nextMap) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point.val.1) argumentComp)
    (congrArg (fun move => move.apply point.val.2) valueComp))

def moveReflexive : Map (ReflexiveFillers motive) (ReflexiveFillers after) where
  apply point := ⟨(change.apply point.val.1, (move comparison).apply point.val.2),
    (congrArg base.basedMap.apply point.property).trans (base.refl point.val.1)⟩
  natural point sub := Subtype.ext (Prod.ext (change.natural point.val.1 sub) ((move comparison).natural point.val.2 sub))

theorem move_beta : (moveReflexive comparison).thenMap (beta after) =
    (beta motive).thenMap (BrownMappingPaths.applyPaths comparison.values.value) :=
  Map.equal_of_apply_eq fun point => (comparison.values.value.natural ((whole motive).apply point.val.2) (reverseLineSub _))

end
end NatCubical.Glue.Sections.BasedIdentity.AllMotiveFillers
