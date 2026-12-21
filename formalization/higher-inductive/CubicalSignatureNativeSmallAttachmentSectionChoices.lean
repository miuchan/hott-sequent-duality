import CubicalSignatureNativeCompletionCornerLifts
import CubicalSignatureNativeSmallAttachmentCompletion

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentSectionChoices

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked)
open SignatureNativeSmallAttachmentCompletion (candidate raw)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativePrefixUniverseModels (matchingTarget matchingMap)
open SignatureNativePrefixRelativeMapSpaces (fst)
open SignatureAlgebraMapCubes (forget Parameters)
open SignatureNativePointedChoiceFilling (Cube maps)
open SignatureNativeVariableBaseAttachmentLifting (Requests corner transpose)
open SignatureNativeGuardedCellCorners (onePoint precompose)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)

universe u

noncomputable section
set_option maxHeartbeats 1500000

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} {attached : Attachment arity}
  (base : ∀ X : P.models.Obj, Small.{u} (arity.space X)) {X : P.models.Obj} (small : Small.{u} (attached.total X))
  {apex : Model attached} (leg : Arrow apex (candidate base small))
  (sectionAt : P.models.Hom X apex.old) (splits : P.models.thenDo sectionAt leg.old = P.models.id X)

private abbrev source := candidate (attached := attached) base (X := X) small
private abbrev projection := matchingMap leg.display

include splits in
private theorem matching_fit {d : Nat} (point : (source base small).total.At d) :
    (arity.change leg.old).apply ((arity.change sectionAt).apply ((source base small).project.apply point)) =
      (source base small).project.apply point :=
  let index := (source base small).project.apply point
  (congrArg (fun map => map.apply index) (arity.change_comp sectionAt leg.old)).symm.trans
    ((congrArg (fun map => (arity.change map).apply index) splits).trans
      (congrArg (fun map => map.apply index) (arity.change_id X)))

/-- The prescribed whole matching value combines the identity on the
completed source with the specified earlier section. -/
def goal : Map (source base small).total (matchingTarget leg.display) where
  apply point := ⟨(point, (arity.change sectionAt).apply ((source base small).project.apply point)), matching_fit base small leg sectionAt splits point⟩
  natural point sub := Subtype.ext (Prod.ext rfl (((source base small).project.thenMap (arity.change sectionAt)).natural point sub))

/-- The existing attachment names provide the section on the entire
written seed, including its loop. -/
def onSeed : Map (attached.total X) apex.total := (attached.map sectionAt).value.thenMap apex.name.value

include splits in
private theorem seed_reads : (onSeed (attached := attached) (apex := apex) sectionAt).thenMap leg.value = (source base small).name.value :=
  (congrArg (attached.map sectionAt).value.thenMap leg.reads).trans
    ((congrArg (fun map => map.thenMap (source base small).name.value) (attached.map_comp sectionAt leg.old).symm).trans
      ((congrArg (fun map => (attached.map map).value.thenMap (source base small).name.value) splits).trans
        (congrArg (fun map => map.thenMap (source base small).name.value) (attached.map_id X))))

private theorem seed_index {d : Nat} (point : (attached.total X).At d) :
    apex.project.apply ((onSeed (attached := attached) (apex := apex) sectionAt).apply point) =
      (arity.change sectionAt).apply ((source base small).project.apply ((source base small).name.value.apply point)) :=
  (apex.name.over ((attached.map sectionAt).value.apply point)).trans
    (((attached.map sectionAt).over point).trans
      (congrArg (arity.change sectionAt).apply ((source base small).name.over point).symm))

theorem seed_fits : (onSeed (attached := attached) (apex := apex) sectionAt).thenMap (projection base small leg) =
    (source base small).name.value.thenMap (goal base small leg sectionAt splits) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) (seed_reads base small leg sectionAt splits)) (seed_index base small sectionAt point))

private abbrev unit : Context.{u} := onePoint.{u+1}
private abbrev requestType := Requests (source base small).name.value (projection base small leg)

def request : Map unit (requestType base small leg) where
  apply point :=
    ⟨((transpose ((fst (source base small).total unit).thenMap (goal base small leg sectionAt splits))).apply point,
      (transpose ((fst (attached.total X) unit).thenMap (onSeed (attached := attached) (apex := apex) sectionAt))).apply point),
      Map.equal_of_apply_eq fun probe => congrArg (fun map => map.apply probe.1) (seed_fits base small leg sectionAt splits)⟩
  natural point sub := Subtype.ext (Prod.ext
    ((transpose ((fst (source base small).total unit).thenMap (goal base small leg sectionAt splits))).natural point sub)
    ((transpose ((fst (attached.total X) unit).thenMap (onSeed (attached := attached) (apex := apex) sectionAt))).natural point sub))

/-- The complete cubical presheaf of sections of this marked leg over
the specified strict earlier section, preserving the entire seed. -/
abbrev sections := (corner (source base small).name.value (projection base small leg)).pullback (request base small leg sectionAt splits)

abbrev sectionProjection := (corner (source base small).name.value (projection base small leg)).pullbackProjection
  (request base small leg sectionAt splits)

def uniform (marked : Marked attached leg) :
    UniformFillers (over := sectionProjection base small leg sectionAt splits) Cofibrations.original :=
  (SignatureNativeCompletionCornerLifts.corner_uniform (raw attached X).carrier (base X) small (projection base small leg)
    (Classical.choice marked.2).kan).pullback (request base small leg sectionAt splits)

/-- Marked left-leg section choices have a natural cubical contraction
on the genuine native completion, with the two equations held fixed. -/
def contracted (marked : Marked attached leg) : ContractedFibres (sectionProjection base small leg sectionAt splits) :=
  (uniform base small leg sectionAt splits marked).contractedFibres

variable {rank : Nat} (chosen : (sections base small leg sectionAt splits).At rank)

abbrev cube : Cube (source base small).total apex.total rank := chosen.val.2

theorem cube_splits : (cube base small leg sectionAt splits chosen).thenMap leg.value =
    forget (source base small).total rank := by
  let read := congrArg (fun pair => pair.val.1) chosen.property
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun map => ((map : Cube (source base small).total (matchingTarget leg.display) rank).apply point).val.1) read

theorem cube_seed : (precompose (source base small).name.value _).apply (cube base small leg sectionAt splits chosen) =
      (forget (attached.total X) rank).thenMap (onSeed (attached := attached) (apex := apex) sectionAt) :=
  congrArg (fun pair => pair.val.2) chosen.property

theorem cube_index : (cube base small leg sectionAt splits chosen).thenMap apex.project =
    (forget (source base small).total rank).thenMap ((source base small).project.thenMap (arity.change sectionAt)) := by
  let read := congrArg (fun pair => pair.val.1) chosen.property
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun map => ((map : Cube (source base small).total (matchingTarget leg.display) rank).apply point).val.2) read

private def zeroProbe {d : Nat} : (representable 0).At d := Quot.mk _ (fun name => Fin.elim0 name)

private def atZero (S : Context.{u}) : Map S (Parameters S 0) where
  apply point := (point, zeroProbe)
  natural _ _ := Prod.ext rfl (Quot.sound (fun name => Fin.elim0 name))

variable (vertex : (sections base small leg sectionAt splits).At 0)

private abbrev vertexValue := (atZero (source base small).total).thenMap (cube base small leg sectionAt splits vertex)

/-- A vertex of the whole section presheaf is an actual strict
attachment-preserving arrow over the specified earlier section. -/
def toArrow : Arrow (source base small) apex where
  display := ⟨sectionAt, ⟨vertexValue base small leg sectionAt splits vertex, fun point =>
    congrArg (fun map => map.apply ((atZero (source base small).total).apply point))
      (cube_index base small leg sectionAt splits vertex)⟩⟩
  reads := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply (point, zeroProbe)) (cube_seed base small leg sectionAt splits vertex)

theorem toArrow_splits : (toArrow base small leg sectionAt splits vertex).thenDo leg = Arrow.id (source base small) :=
  Arrow.ext splits (Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply (point, zeroProbe)) (cube_splits base small leg sectionAt splits vertex))

/-- The natural centre of section choices supplies the marked left
leg's strict section, with its original seed unaltered. -/
def markedSection (marked : Marked attached leg) : Arrow (source base small) apex :=
  toArrow base small leg sectionAt splits ((contracted base small leg sectionAt splits marked).centre.apply (d := 0) PUnit.unit)

theorem markedSection_splits (marked : Marked attached leg) :
    (markedSection base small leg sectionAt splits marked).thenDo leg = Arrow.id (source base small) :=
  toArrow_splits base small leg sectionAt splits _

section Refinement

variable {later : Model attached} (nextLeg : Arrow later (source base small))
  (nextSection : P.models.Hom X later.old) (nextSplits : P.models.thenDo nextSection nextLeg.old = P.models.id X)
  (refine : Arrow apex later) (triangle : refine.thenDo nextLeg = leg)
  (earlier : P.models.thenDo sectionAt refine.old = nextSection)

include earlier in
private theorem refinedSeed : (onSeed (attached := attached) (apex := apex) sectionAt).thenMap refine.value =
    onSeed (attached := attached) (apex := later) nextSection :=
  (congrArg (attached.map sectionAt).value.thenMap refine.reads).trans
    ((congrArg (fun map => map.thenMap later.name.value) (attached.map_comp sectionAt refine.old).symm).trans
      (congrArg (fun map => (attached.map map).value.thenMap later.name.value) earlier))

/-- A strict refinement transports every whole section cube by
postcomposition when its earlier sections agree. -/
def refineSections : Map (sections base small leg sectionAt splits) (sections base small nextLeg nextSection nextSplits) where
  apply {degree} previous := by
    let read := cube base small leg sectionAt splits previous
    let maps := read.thenMap refine.value
    have reads : maps.thenMap nextLeg.value = forget (source base small).total degree :=
      (congrArg (fun (arrow : Arrow apex (source base small)) => read.thenMap arrow.value) triangle).trans
        (cube_splits base small leg sectionAt splits previous)
    have index : maps.thenMap later.project =
        (forget (source base small).total degree).thenMap ((source base small).project.thenMap (arity.change nextSection)) := by
      have over : refine.value.thenMap later.project = apex.project.thenMap (arity.change refine.old) :=
        Map.equal_of_apply_eq refine.display.value.over
      exact (congrArg read.thenMap over).trans
        ((congrArg (fun map => map.thenMap (arity.change refine.old)) (cube_index base small leg sectionAt splits previous)).trans
          ((congrArg (fun map => (forget (source base small).total degree).thenMap ((source base small).project.thenMap map))
            (arity.change_comp sectionAt refine.old).symm).trans
            (congrArg (fun map => (forget (source base small).total degree).thenMap ((source base small).project.thenMap (arity.change map))) earlier)))
    have kept : (precompose (source base small).name.value later.total).apply maps =
        (forget (attached.total X) degree).thenMap (onSeed (attached := attached) (apex := later) nextSection) :=
      (congrArg (fun map => map.thenMap refine.value) (cube_seed base small leg sectionAt splits previous)).trans
        (congrArg (forget (attached.total X) degree).thenMap (refinedSeed sectionAt nextSection refine earlier))
    refine ⟨(previous.val.1, maps), Subtype.ext (Prod.ext ?_ kept)⟩
    apply Map.equal_of_apply_eq
    intro d point
    exact Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) reads)
      (congrArg (fun map => map.apply point) index))
  natural _ _ := Subtype.ext rfl

theorem refineSections_reads {degree : Nat} (previous : (sections base small leg sectionAt splits).At degree) :
    cube base small nextLeg nextSection nextSplits ((refineSections base small leg sectionAt splits nextLeg nextSection nextSplits
      refine triangle earlier).apply previous) = (cube base small leg sectionAt splits previous).thenMap refine.value := rfl

end Refinement

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentSectionChoices
