import CubicalRelativeTypes

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

def genericCube (d : Nat) : (representable d).At d := Quot.mk _ CubeSub.identity

/-- The Yoneda map named by a generalized cube of a presheaf. -/
def nameMap {context : Presheaf.{u}} (parameter : context.At d) : Map (representable d) context where
  apply cube := Quot.lift (context.restrict parameter) (fun _ _ same => context.congruent parameter same) cube
  natural cube sub := by
    induction cube using Quot.ind with
    | mk name => exact context.compose parameter name sub

def cubeMap (sub : CubeSub d e) : Map (representable e) (representable d) :=
  nameMap (context := representable d) (Quot.mk _ sub)

theorem nameMap_generic {context : Presheaf.{u}} (parameter : context.At d) :
    (nameMap parameter).apply (genericCube d) = parameter := context.identity parameter

theorem nameMap_restrict {context : Presheaf.{u}} (parameter : context.At d) (sub : CubeSub d e) :
    nameMap (context.restrict parameter sub) = (cubeMap sub).thenMap (nameMap parameter) := by
  apply Map.equal_of_apply_eq
  intro f value
  induction value using Quot.ind with
  | mk name => exact context.compose parameter sub name

theorem cubeMap_identity (d : Nat) : cubeMap (CubeSub.identity : CubeSub d d) = Map.identityMap (representable d) := by
  apply Map.equal_of_apply_eq
  intro e value
  induction value using Quot.ind with
  | mk name => rfl

theorem cubeMap_compose (first : CubeSub d e) (next : CubeSub e f) :
    cubeMap (first.thenDo next) = (cubeMap next).thenMap (cubeMap first) :=
  nameMap_restrict (context := representable d) (Quot.mk _ first) next

theorem cubeMap_congruent {first next : CubeSub d e} (same : CubeEquivalent first next) :
    cubeMap first = cubeMap next :=
  congrArg (nameMap (context := representable d)) (Quot.sound same)

abbrev RussellCode (d : Nat) : Type (u+1) := Fibrant.{0,u} (representable d)

/-- Codes are small displayed families with chosen composition over
    representable cubes, with the actual split reindexing operations. -/
def russellUniverse : Presheaf.{u+1} where
  At d := RussellCode.{u} d
  restrict code sub := code.reindex (cubeMap sub)
  identity code := by
    rw [cubeMap_identity]
    exact code.reindex_identity
  compose code first next := by
    exact (code.reindex_compose (cubeMap first) (cubeMap next)).trans
      (congrArg code.reindex (cubeMap_compose first next).symm)
  congruent := by
    intro d e code first next same
    exact congrArg code.reindex (cubeMap_congruent same)

namespace Fibrant

variable {context : Presheaf.{w}} (type : Fibrant.{w,u} context)

def classify : Map context russellUniverse.{u} where
  apply parameter := type.reindex (nameMap parameter)
  natural parameter sub :=
    (type.reindex_compose (nameMap parameter) (cubeMap sub)).trans
      (congrArg type.reindex (nameMap_restrict parameter sub).symm)

theorem classify_generic (code : RussellCode.{u} d) : code.classify.apply (genericCube d) = code := by
  change code.reindex (cubeMap CubeSub.identity) = code
  rw [cubeMap_identity]
  exact code.reindex_identity

end Fibrant

private theorem cast_value {left right : Type u} (equality : left = right) (x : left) :
    HEq (cast equality x) x := by
  subst right
  rfl

namespace Russell

theorem generic_restrict (sub : CubeSub d e) :
    (representable d).restrict (genericCube d) sub = (cubeMap sub).apply (genericCube e) :=
  (nameMap_generic (context := representable d) (Quot.mk _ sub)).symm

def decodeRestrict (code : RussellCode.{u} d) (value : code.family.fibre (genericCube d)) (sub : CubeSub d e) :
    ((russellUniverse.{u}).restrict code sub).family.fibre (genericCube e) :=
  cast (congrArg code.family.fibre (generic_restrict sub)) (code.family.restrict value sub)

theorem decodeRestrict_heq (code : RussellCode.{u} d) (value : code.family.fibre (genericCube d)) (sub : CubeSub d e) :
    HEq (decodeRestrict code value sub) (code.family.restrict value sub) :=
  cast_value _ _

/-- The universal decoded fibres are the members at the generic cubes.
    The range includes all small fibrant displayed codes. -/
def decoded : Displayed.{u+1,u} russellUniverse.{u} where
  fibre {d} code := code.family.fibre (genericCube d)
  restrict {d e code} value sub := decodeRestrict code value sub
  identity {d code} value := (decodeRestrict_heq code value _).trans (code.family.identity value)
  compose {d e f code} value first next := by
    let middle := russellUniverse.{u}.restrict code first
    let restricted := decodeRestrict code value first
    exact (decodeRestrict_heq middle restricted next).trans
      (((code.family.reindex_restrict_heq (cubeMap first) restricted next).trans
        (code.family.restrict_heq (generic_restrict first).symm (decodeRestrict_heq code value first) next)).trans
        ((code.family.compose value first next).trans (decodeRestrict_heq code value (first.thenDo next)).symm))
  congruent := by
    intro d e code value first next same
    exact (decodeRestrict_heq code value first).trans
      ((code.family.congruent value same).trans (decodeRestrict_heq code value next).symm)

def decodeMap {context : Presheaf.{w}} (codes : Map context russellUniverse.{u}) : Displayed.{w,u} context :=
  decoded.reindex codes

theorem decode_classify {context : Presheaf.{w}} (type : Fibrant.{w,u} context) :
    decodeMap type.classify = type.family := by
  apply Displayed.ext_fields (left := decodeMap type.classify) (right := type.family)
  · intro d parameter
    exact congrArg type.family.fibre (nameMap_generic parameter)
  · intro d e parameter left right same sub
    let code := type.classify.apply parameter
    exact ((decoded.reindex_restrict_heq type.classify left sub).trans (decodeRestrict_heq code left sub)).trans
      (((type.family.reindex_restrict_heq (nameMap parameter) left sub).trans
        (type.family.restrict_heq (nameMap_generic parameter) same sub)))

end Russell

end NatCubical.Glue.Sections
