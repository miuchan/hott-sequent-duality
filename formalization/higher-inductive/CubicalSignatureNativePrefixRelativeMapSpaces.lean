import CubicalSignatureNativePointedChoiceFilling
import CubicalSignatureNativePrefixGuardedEndpointRoofChoices

namespace NatCubical.Glue.Sections.SignatureNativePrefixRelativeMapSpaces

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters forget time)
open SignatureNativePointedChoiceFilling (maps)
open SignatureNativePrefixGuardedEndpoints (zeroClock)

universe u

noncomputable section

def Product (S K : Context.{u}) : Context.{u} where
  At d := S.At d × K.At d
  restrict point sub := (S.restrict point.1 sub, K.restrict point.2 sub)
  identity point := Prod.ext (S.identity point.1) (K.identity point.2)
  compose point first next := Prod.ext (S.compose point.1 first next) (K.compose point.2 first next)
  congruent := fun {_ _} point {_ _} same => Prod.ext (S.congruent point.1 same) (K.congruent point.2 same)

def fst (S K : Context.{u}) : Map (Product S K) S := ⟨Prod.fst, fun _ _ => rfl⟩

def snd (S K : Context.{u}) : Map (Product S K) K := ⟨Prod.snd, fun _ _ => rfl⟩

def tensor {S T K L : Context.{u}} (first : Map S T) (next : Map K L) : Map (Product S K) (Product T L) where
  apply point := (first.apply point.1, next.apply point.2)
  natural point sub := Prod.ext (first.natural point.1 sub) (next.natural point.2 sub)

variable {A S T U K : Context.{u}} (overS : Map S A) (overU : Map U A)

abbrev At (rank : Nat) := {value : Map (Parameters S rank) U // value.thenMap overU = (forget S rank).thenMap overS}

def Space : Context.{u} where
  At := At overS overU
  restrict cube sub := ⟨(maps S U).restrict cube.val sub, congrArg (time S sub).thenMap cube.property⟩
  identity cube := Subtype.ext ((maps S U).identity cube.val)
  compose cube first next := Subtype.ext ((maps S U).compose cube.val first next)
  congruent := fun {_ _} cube {_ _} same => Subtype.ext ((maps S U).congruent cube.val same)

def atProbe {d : Nat} (profile : K.At d) : Map (Parameters S d) (Product S K) where
  apply point := (point.1, (nameMap profile).apply point.2)
  natural point sub := Prod.ext rfl ((nameMap profile).natural point.2 sub)

abbrev ParameterMap := {value : Map (Product S K) U // value.thenMap overU = (fst S K).thenMap overS}

/-- A strict slice map on a product gives the represented entire mapping
    cube at each generalized parameter. -/
def curry (written : ParameterMap (K := K) overS overU) : Map K (Space overS overU) where
  apply profile := ⟨(atProbe profile).thenMap written.val, congrArg (atProbe profile).thenMap written.property⟩
  natural profile sub := Subtype.ext (Map.equal_of_apply_eq fun point =>
    congrArg written.val.apply (Prod.ext rfl
      (congrArg (fun map => map.apply point.2) (nameMap_restrict profile sub).symm)))

private theorem generic_time {d e : Nat} (sub : CubeSub d e) (argument : S.At e) :
    (time S sub).apply (argument, genericCube e) = (argument, Quot.mk _ sub) :=
  Prod.ext rfl (nameMap_generic (context := representable d) (Quot.mk _ sub))

variable (written : Map K (Space overS overU))

/-- Evaluate a whole mapping cube at the generic clock of the same probe. -/
def uncurry : ParameterMap (K := K) overS overU where
  val := {
    apply {d} parameter := (written.apply parameter.2).val.apply (parameter.1, genericCube d)
    natural parameter sub := by
      let current := (written.apply parameter.2).val
      let argument := S.restrict parameter.1 sub
      exact (current.natural _ sub).trans
        ((congrArg (fun tick => current.apply (argument, tick)) (Russell.generic_restrict sub)).trans
          (congrArg (fun cube : (Space overS overU).At _ => cube.val.apply (argument, genericCube _))
            (written.natural parameter.2 sub))) }
  property := Map.equal_of_apply_eq fun parameter =>
    congrArg (fun map => map.apply (parameter.1, genericCube _)) (written.apply parameter.2).property

theorem uncurry_curry (named : ParameterMap (K := K) overS overU) :
    uncurry overS overU (curry overS overU named) = named := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg named.val.apply (Prod.ext rfl (nameMap_generic point.2))

theorem curry_uncurry : curry overS overU (uncurry overS overU written) = written := by
  apply Map.equal_of_apply_eq
  intro d profile
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  rintro e ⟨argument, tick⟩
  induction tick using Quot.ind with
  | mk sub =>
    exact (congrArg (fun cube : (Space overS overU).At _ => cube.val.apply (argument, genericCube _))
      (written.natural profile sub)).symm.trans
      (congrArg (written.apply profile).val.apply (generic_time sub argument))

theorem curry_parameter {L : Context.{u}} (change : Map L K) (named : ParameterMap (K := K) overS overU) :
    change.thenMap (curry overS overU named) =
      curry overS overU ⟨(tensor (Map.identityMap S) change).thenMap named.val,
        congrArg (tensor (Map.identityMap S) change).thenMap named.property⟩ := by
  apply Map.equal_of_apply_eq
  intro d parameter
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  rintro e ⟨argument, tick⟩
  induction tick using Quot.ind with
  | mk sub => exact congrArg named.val.apply (Prod.ext rfl (change.natural parameter sub))

abbrev SliceMap := {value : Map S U // value.thenMap overU = overS}

def atZero (cube : (Space overS overU).At 0) : SliceMap overS overU :=
  ⟨(zeroClock S).thenMap cube.val, congrArg (zeroClock S).thenMap cube.property⟩

def fromZero (map : SliceMap overS overU) : (Space overS overU).At 0 :=
  ⟨(forget S 0).thenMap map.val, congrArg (forget S 0).thenMap map.property⟩

theorem atZero_fromZero (map : SliceMap overS overU) : atZero overS overU (fromZero overS overU map) = map := rfl

theorem fromZero_atZero (cube : (Space overS overU).At 0) : fromZero overS overU (atZero overS overU cube) = cube := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  rintro d ⟨argument, tick⟩
  induction tick using Quot.ind with
  | mk history =>
    have same : (Fin.elim0 : CubeSub 0 d) = history := funext fun coordinate => coordinate.elim0
    exact congrArg cube.val.apply (Prod.ext rfl (congrArg (Quot.mk _) same))

variable (overT : Map T A) (inclusion : Map S T) (commutes : inclusion.thenMap overT = overS)

def parameterInclusion (rank : Nat) : Map (Parameters S rank) (Parameters T rank) where
  apply point := (inclusion.apply point.1, point.2)
  natural point sub := Prod.ext (inclusion.natural point.1 sub) rfl

def restrict : Map (Space overT overU) (Space overS overU) where
  apply {rank} cube := ⟨(parameterInclusion inclusion rank).thenMap cube.val,
    (congrArg (parameterInclusion inclusion rank).thenMap cube.property).trans
      (congrArg (forget S rank).thenMap commutes)⟩
  natural _ _ := rfl

theorem restrict_zero (cube : (Space overT overU).At 0) :
    (atZero overS overU ((restrict overS overU overT inclusion commutes).apply cube)).val =
      inclusion.thenMap (atZero overT overU cube).val := rfl

theorem curry_restrict (named : ParameterMap (K := K) overT overU) :
    (curry overT overU named).thenMap (restrict overS overU overT inclusion commutes) =
      curry overS overU ⟨(tensor inclusion (Map.identityMap K)).thenMap named.val,
        (congrArg (tensor inclusion (Map.identityMap K)).thenMap named.property).trans
          (congrArg (fst S K).thenMap commutes)⟩ := rfl

end
end NatCubical.Glue.Sections.SignatureNativePrefixRelativeMapSpaces
