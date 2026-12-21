import CubicalSignatureNativeRelativeKanBoxArity
import CubicalSignatureNativeGuardedCellCorners
import CubicalSignatureNativeUniformFaceLifting
import CubicalSignatureNativeUniformNameMotion

namespace NatCubical.Glue.Sections.SignatureNativeUniformUpperChoiceSpace

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanBoxArity (boxes)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativePrefixCoherentLoopLifting (FaceLifts)

open SignatureNativeUniformNameMotion (LiftsUniform)
open SignatureNativeGuardedCellFilling (faceContext inclusion pullFace extend extend_over extend_probe extend_on_face)
open SignatureNativeGuardedCellCorners (glue glue_left glue_right)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {E A : Context.{u}} (cover : Map E A)

private abbrev viewed : Object A := ⟨E, cover⟩

abbrev Requests := boxes (viewed cover)

def upper : Map (Requests cover) A where
  apply request := request.val.upper
  natural request sub := Box.end_restrict request.val.parameter sub true

private abbrev SideOK {d : Nat} (request : (Requests cover).At d) (value : E.At d) :=
  ∀ {e} (sub : CubeSub d e) (active : request.val.extent.holds sub),
    E.restrict value sub = (request.val.side.endpoint true).value sub active

/-- A whole exterior cube of an admissible upper choice retains its
    full original box and the upper value on its entire original side. -/
def Choices : Context.{u} where
  At d := {point : (Requests cover).At d × E.At d //
    cover.apply point.2 = (upper cover).apply point.1 ∧ SideOK cover point.1 point.2}
  restrict point sub := ⟨((Requests cover).restrict point.val.1 sub, E.restrict point.val.2 sub),
    ⟨(cover.natural point.val.2 sub).symm.trans
      ((congrArg (fun base => A.restrict base sub) point.property.1).trans ((upper cover).natural point.val.1 sub)),
      fun next active => (E.compose point.val.2 sub next).trans (point.property.2 (sub.thenDo next) active)⟩⟩
  identity point := Subtype.ext (Prod.ext ((Requests cover).identity point.val.1) (E.identity point.val.2))
  compose point sub next := Subtype.ext (Prod.ext ((Requests cover).compose point.val.1 sub next)
    (E.compose point.val.2 sub next))
  congruent := fun {_ _} point {_ _} same => Subtype.ext (Prod.ext
    ((Requests cover).congruent point.val.1 same) (E.congruent point.val.2 same))

def projection : Map (Choices cover) (Requests cover) := ⟨fun p => p.val.1, fun _ _ => rfl⟩

def value : Map (Choices cover) E := ⟨fun p => p.val.2, fun _ _ => rfl⟩

def sideFace : CofibrantParameterFace Cofibrations.original (Requests cover) where
  extent box := box.val.extent
  pull _ _ := rfl
  allows box := box.property
  test _ _ := Classical.propDecidable _

def sideValue : Map (faceContext (sideFace cover)) E where
  apply point := (point.val.val.side.endpoint true).value CubeSub.identity point.property
  natural point sub :=
    ((point.val.val.side.endpoint true).natural CubeSub.identity sub point.property
      (point.val.val.extent.stable point.property sub)).trans
      ((point.val.val.side.endpoint true).congruent
        (fun coordinate valuation => congrArg (fun (f : CubeSub _ _) => (f coordinate).erase.eval valuation)
          ((cube_left_identity sub).trans (cube_right_identity sub).symm)) _ _)

private theorem side_over {d : Nat} (point : (faceContext (sideFace cover)).At d) :
    cover.apply ((sideValue cover).apply point) = (upper cover).apply point.val := by
  change cover.apply (E.restrict (point.val.val.side.value CubeSub.identity point.property) (CubeSub.close true)) = _
  let box := point.val.val
  have side : cover.apply (box.side.value CubeSub.identity point.property) =
      A.restrict box.parameter (CubeSub.identity : CubeSub d d).lift :=
    box.sideAt CubeSub.identity point.property
  have param : A.restrict box.parameter (CubeSub.identity : CubeSub d d).lift = box.parameter := by
    rw [cube_lift_identity, A.identity]
  exact (cover.natural _ _).symm.trans
    (congrArg (fun base => A.restrict base (CubeSub.close true)) (side.trans param))

section Local

variable {P : Context.{u}} (outer : CofibrantParameterFace Cofibrations.original P)
  (onOuter : Map (faceContext outer) (Choices cover)) (request : Map P (Requests cover))
  (fits : onOuter.thenMap (projection cover) = (inclusion outer).thenMap request)

private abbrev guard := pullFace (sideFace cover) request
private abbrev outerValue := onOuter.thenMap (value cover)
private abbrev guardValue := (SignatureNativeGuardedCellFilling.pullInclusion (sideFace cover) request).thenMap (sideValue cover)

include fits in
private theorem agree {d : Nat} (point : P.At d) (inside : outer.Holds point)
    (active : (guard cover request).Holds point) :
    (outerValue cover outer onOuter).apply ⟨point, inside⟩ = (guardValue cover request).apply ⟨point, active⟩ := by
  let old := onOuter.apply ⟨point, inside⟩
  let new := request.apply point
  have same : old.val.1 = new := congrArg (fun map => map.apply ⟨point, inside⟩) fits
  have read : SideOK cover new old.val.2 := same ▸ old.property.2
  exact (E.identity old.val.2).symm.trans (read CubeSub.identity active)

private abbrev unionValue :=
  glue outer (guard cover request) (outerValue cover outer onOuter) (guardValue cover request)
    (agree cover outer onOuter request fits)

private theorem union_over :
    (unionValue cover outer onOuter request fits).thenMap cover =
      (inclusion (outer.union (guard cover request))).thenMap (request.thenMap (upper cover)) := by
  apply Map.equal_of_apply_eq
  intro d point
  rcases point.property with outerActive | sideActive
  · exact (congrArg cover.apply (glue_left outer (guard cover request) (outerValue cover outer onOuter)
      (guardValue cover request) (agree cover outer onOuter request fits) point outerActive)).trans
      (((onOuter.apply ⟨point.val, outerActive⟩).property.1).trans
        (congrArg (fun map => (upper cover).apply (map.apply ⟨point.val, outerActive⟩)) fits))
  · exact (congrArg cover.apply (glue_right outer (guard cover request) (outerValue cover outer onOuter)
      (guardValue cover request) (agree cover outer onOuter request fits) point sideActive)).trans
      (side_over cover ⟨request.apply point.val, sideActive⟩)

variable (uniform : UniformFillers (over := cover) Cofibrations.original)

private abbrev raw :=
  extend (outer.union (guard cover request)) uniform (request.thenMap (upper cover))
    (unionValue cover outer onOuter request fits) (union_over cover outer onOuter request fits)

private theorem raw_side {d : Nat} (point : P.At d) :
    SideOK cover (request.apply point) ((raw cover outer onOuter request fits uniform).apply point) := by
  intro e sub visible
  let here := ((guard cover request).restriction_holds point sub).mpr visible
  let moved := P.restrict point sub
  let unionPoint : (faceContext (outer.union (guard cover request))).At e := ⟨moved, Or.inr here⟩
  refine (extend_probe (outer.union (guard cover request)) uniform (request.thenMap (upper cover))
    (unionValue cover outer onOuter request fits) (union_over cover outer onOuter request fits) point sub
    (.inr visible)).trans ?_
  refine (glue_right outer (guard cover request) (outerValue cover outer onOuter) (guardValue cover request)
    (agree cover outer onOuter request fits) unionPoint here).trans ?_
  let cut := request.apply moved
  let over := (Requests cover).restrict (request.apply point) sub
  have reads : over = cut := request.natural point sub
  have onOver : over.val.extent.holds CubeSub.identity := by
    change (request.apply point).val.extent.holds (sub.thenDo CubeSub.identity)
    rwa [cube_right_identity]
  have pointEq : (⟨cut, here⟩ : (faceContext (sideFace cover)).At e) =
      ⟨over, onOver⟩ := Subtype.ext reads.symm
  exact (congrArg (sideValue cover).apply pointEq).trans
    ((request.apply point).val.side.endpoint true |>.congruent
      (fun coordinate valuation => congrArg (fun (f : CubeSub d e) => (f coordinate).erase.eval valuation)
        (cube_right_identity sub)) _ visible)

private def picked : Map P (Choices cover) where
  apply point := ⟨(request.apply point, (raw cover outer onOuter request fits uniform).apply point),
    congrArg (fun map => map.apply point) (extend_over (outer.union (guard cover request)) uniform
      (request.thenMap (upper cover)) (unionValue cover outer onOuter request fits) (union_over cover outer onOuter request fits)),
    raw_side cover outer onOuter request fits uniform point⟩
  natural point sub := Subtype.ext (Prod.ext (request.natural point sub)
    ((raw cover outer onOuter request fits uniform).natural point sub))

private theorem picked_face :
    (inclusion outer).thenMap (picked cover outer onOuter request fits uniform) = onOuter := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  refine Prod.ext (congrArg (fun map => map.apply point) fits).symm ?_
  let included : (faceContext (outer.union (guard cover request))).At d := ⟨point.val, Or.inl point.property⟩
  exact (congrArg (fun map => map.apply included) (extend_on_face (outer.union (guard cover request)) uniform
    (request.thenMap (upper cover)) (unionValue cover outer onOuter request fits) (union_over cover outer onOuter request fits))).trans
    (glue_left outer (guard cover request) (outerValue cover outer onOuter) (guardValue cover request)
      (agree cover outer onOuter request fits) included point.property)

end Local

/-- The side extent can vary with the generalized box. A lifting problem
    is filled on its union with the external requested face. -/
def choiceUniform (uniform : UniformFillers (over := cover) Cofibrations.original) :
    UniformFillers (over := projection cover) Cofibrations.original :=
  SignatureNativeUniformFaceLifting.uniform (projection cover) fun outer boundary goal fits =>
    ⟨picked cover outer boundary goal fits uniform, picked_face cover outer boundary goal fits uniform, rfl⟩

variable {S : Context.{u}} (special : Map S (Requests cover))

section KanSelection

variable (sectionMap : Map (Requests cover) (Choices cover))
  (sectionReads : sectionMap.thenMap (projection cover) = Map.identityMap _)

include sectionReads in
private theorem result_side {d : Nat} (request : (Requests cover).At d) :
    SideOK cover request ((sectionMap.thenMap (value cover)).apply request) := by
  have exactBox : ((sectionMap.thenMap (projection cover)).apply request) = request :=
    congrArg (fun map => map.apply request) sectionReads
  let raw := sectionMap.apply request
  change SideOK cover request raw.val.2
  rw [← exactBox]
  exact fun {e} => @raw.property.2 e

/-- A section of the admissible choice space is an actual relative
    Kan composition on the uniform cover. -/
def kanOfSection : Kan Cofibrations.original cover where
  compose box allowed := (sectionMap.thenMap (value cover)).apply ⟨box, allowed⟩
  atUpper box allowed := ((sectionMap.apply ⟨box, allowed⟩).property.1).trans
    (congrArg (fun map => (upper cover).apply (map.apply ⟨box, allowed⟩)) sectionReads)
  natural box allowed sub := (sectionMap.thenMap (value cover)).natural ⟨box, allowed⟩ sub
  full box allowed active := (E.identity _).symm.trans
    (result_side cover sectionMap sectionReads ⟨box, allowed⟩ CubeSub.identity active)

variable (named : Map S (Choices cover)) (reads : special.thenMap sectionMap = named)

include reads in
theorem kanOfSection_reads {d : Nat} (probe : S.At d) :
    (kanOfSection cover sectionMap sectionReads).compose (special.apply probe).val (special.apply probe).property =
      (named.thenMap (value cover)).apply probe := by
  change (value cover).apply ((special.thenMap sectionMap).apply probe) = (value cover).apply (named.apply probe)
  exact congrArg (fun (map : Map S (Choices cover)) => (value cover).apply (map.apply probe)) reads

end KanSelection

/-- Extending along a lifting family of special requests does not require
    classifying the image of that family as an original face. -/
theorem choose (uniform : UniformFillers (over := cover) Cofibrations.original)
    (lifts : LiftsUniform special) (named : Map S (Choices cover))
    (commutes : named.thenMap (projection cover) = special) :
    ∃ chosen : Map (Requests cover) (Choices cover),
      special.thenMap chosen = named ∧ chosen.thenMap (projection cover) = Map.identityMap _ :=
  lifts (projection cover) (choiceUniform cover uniform) named (Map.identityMap _) (commutes.trans (Map.equal_of_apply_eq fun _ => rfl))

end
end NatCubical.Glue.Sections.SignatureNativeUniformUpperChoiceSpace
