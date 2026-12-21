import CubicalSignatureNativeSmallAttachmentCompletion
import CubicalSignatureNativeSmallAttachmentCotensorMaps

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentMappingContraction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow)
open SignatureNativeSmallAttachmentCompletion (candidate raw request)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeRelativeKanMappingUniform (nativeContracted nativeRestriction)
open SignatureNativePrefixRelativeMapSpaces (Space SliceMap atZero fromZero restrict_zero atZero_fromZero fromZero_atZero)
open SignatureNativeSmallAttachmentCotensor (model restrict restrictFamily element_restrict)
open SignatureNativeUniverseCotensors (Cube readFamily nameFamily read_name name_read readFamily_apply element_constant
  constantFamily)
open SignatureAlgebraMapCubes (forget time)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (ContractedFibres)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} {attached : Attachment arity}
  {start : P.models.Obj} (base : ∀ X : P.models.Obj, Small.{u} (arity.space X)) (small : Small.{u} (attached.total start))
  (target : Model attached) (old : P.models.Hom start target.old)

private abbrev family := target.family.reindex (arity.change old)
private abbrev targetAt : Object (arity.space start) := ⟨(family target old).family.total, (family target old).family.projection⟩
private abbrev chart := target.family.family.reindexFamilyMap (arity.change old)
private abbrev targetLift := target.family.family.reindexLift (arity.change old)

private def pullTarget {S : Context.{u}} {over : Map S (arity.space start)}
    (value : FamilyMap over target.project (arity.change old)) : SliceMap over (targetAt target old).project :=
  ⟨liftMap (targetLift target old) over value.value value.over,
    Map.equal_of_apply_eq fun point => (targetLift target old).lift_parameter _ _ (value.over point)⟩

private theorem pullTarget_reads {S : Context.{u}} {over : Map S (arity.space start)}
    (value : FamilyMap over target.project (arity.change old)) : (pullTarget target old value).val.thenMap (chart target old).value = value.value :=
  Map.equal_of_apply_eq fun point => (targetLift target old).lift_value _ _ (value.over point)

/-- The actual target constructor name, pulled to the source's old base
    along the prescribed earlier model arrow. -/
def seedName : Move (raw attached start).carrier (targetAt target old) :=
  pullTarget target old (request (Y := target) old)

theorem seedName_reads : (seedName target old).val.thenMap (chart target old).value = (request (Y := target) old).value :=
  pullTarget_reads target old (request (Y := target) old)

private abbrev restriction := nativeRestriction (raw attached start).carrier (targetAt target old) (base start) small
private abbrev input := (candidate base small).project
private abbrev space := Space (input base small) (targetAt target old).project

private theorem seedName_natural {d e : Nat} (sub : CubeSub d e) :
    (Space (attached.project start) (targetAt target old).project).restrict
      (⟨(SignatureAlgebraMapCubes.forget (attached.total start) d).thenMap (seedName target old).val,
        congrArg (SignatureAlgebraMapCubes.forget (attached.total start) d).thenMap (seedName target old).property⟩ :
        (Space (attached.project start) (targetAt target old).project).At d) sub =
      ⟨(SignatureAlgebraMapCubes.forget (attached.total start) e).thenMap (seedName target old).val,
        congrArg (SignatureAlgebraMapCubes.forget (attached.total start) e).thenMap (seedName target old).property⟩ := rfl

private def constantSeed (d : Nat) : (Space (attached.project start) (targetAt target old).project).At d :=
  ⟨(SignatureAlgebraMapCubes.forget (attached.total start) d).thenMap (seedName target old).val,
    congrArg (SignatureAlgebraMapCubes.forget (attached.total start) d).thenMap (seedName target old).property⟩

/-- The fibre consists of whole cubical maps carrying the original
    attached constructor to its exact target name at every clock. -/
def Maps : Presheaf.{u+1} where
  At d := {cube : (space base small target old).At d // (restriction base small target old).apply cube = constantSeed target old d}
  restrict cube sub := ⟨(space base small target old).restrict cube.val sub,
    ((restriction base small target old).natural cube.val sub).symm.trans
      ((congrArg (fun value => (Space (attached.project start) (targetAt target old).project).restrict value sub) cube.property).trans
        (seedName_natural target old sub))⟩
  identity cube := Subtype.ext ((space base small target old).identity cube.val)
  compose cube first next := Subtype.ext ((space base small target old).compose cube.val first next)
  congruent cube _ _ same := Subtype.ext ((space base small target old).congruent cube.val same)

private def stretches : ContractedFibres (restriction base small target old) :=
  nativeContracted (raw attached start).carrier (targetAt target old) (base start) small (family target old).kan

def centre (d : Nat) : (Maps base small target old).At d :=
  ⟨(stretches base small target old).centre.apply (constantSeed target old d),
    (stretches base small target old).sectionAt (constantSeed target old d)⟩

theorem centre_natural {d e : Nat} (sub : CubeSub d e) :
    (Maps base small target old).restrict (centre base small target old d) sub = centre base small target old e :=
  Subtype.ext (((stretches base small target old).centre.natural (constantSeed target old d) sub).trans
    (congrArg (stretches base small target old).centre.apply (seedName_natural target old sub)))

/-- A chosen whole vertical path contracts each original mapping cube
    to the canonical extension of its fixed constructor name. -/
def contract {d : Nat} (cube : (Maps base small target old).At d) : (Maps base small target old).At (d+1) :=
  ⟨(stretches base small target old).line cube.val,
    ((stretches base small target old).overLine cube.val).trans
      ((congrArg (fun value => (Space (attached.project start) (targetAt target old).project).restrict value CubeSub.weaken)
        cube.property).trans (seedName_natural target old CubeSub.weaken))⟩

theorem contract_lower {d : Nat} (cube : (Maps base small target old).At d) :
    (Maps base small target old).restrict (contract base small target old cube) (CubeSub.close false) = centre base small target old d :=
  Subtype.ext (((stretches base small target old).lower cube.val).trans (congrArg (stretches base small target old).centre.apply cube.property))

theorem contract_upper {d : Nat} (cube : (Maps base small target old).At d) :
    (Maps base small target old).restrict (contract base small target old cube) (CubeSub.close true) = cube :=
  Subtype.ext ((stretches base small target old).upper cube.val)

theorem contract_natural {d e : Nat} (cube : (Maps base small target old).At d) (sub : CubeSub d e) :
    (Maps base small target old).restrict (contract base small target old cube) sub.lift =
      contract base small target old ((Maps base small target old).restrict cube sub) :=
  Subtype.ext ((stretches base small target old).natural cube.val sub)

abbrev ArrowOver := {arrow : Arrow (candidate base small) target // arrow.old = old}

private abbrev vertex (cube : (Maps base small target old).At 0) :=
  atZero (input base small) (targetAt target old).project cube.val

private theorem vertex_seed (cube : (Maps base small target old).At 0) :
    (candidate base small).name.value.thenMap (vertex base small target old cube).val = (seedName target old).val :=
  congrArg (fun value => (atZero (attached.project start) (targetAt target old).project value).val) cube.property

/-- Vertices return arbitrary actual strict attachment maps with the
    prescribed old arrow. No filler-preservation proof is required. -/
def toArrow (cube : (Maps base small target old).At 0) : ArrowOver base small target old :=
  let value := vertex base small target old cube
  ⟨⟨⟨old, ⟨value.val.thenMap (chart target old).value,
    fun point => ((chart target old).over (value.val.apply point)).trans
      (congrArg (arity.change old).apply (congrArg (fun map => map.apply point) value.property))⟩⟩,
    (congrArg (fun map => map.thenMap (chart target old).value) (vertex_seed base small target old cube)).trans
      (seedName_reads target old)⟩, rfl⟩

private def field (arrow : ArrowOver base small target old) : FamilyMap (input base small) target.project (arity.change old) :=
  arrow.property ▸ arrow.val.display.value

private theorem field_reads (arrow : ArrowOver base small target old) :
    (field base small target old arrow).value = arrow.val.value := by
  obtain ⟨arrow, same⟩ := arrow
  subst old
  rfl

private abbrev lifted (arrow : ArrowOver base small target old) := pullTarget target old (field base small target old arrow)

private theorem lifted_seed (arrow : ArrowOver base small target old) :
    (candidate base small).name.value.thenMap (lifted base small target old arrow).val = (seedName target old).val := by
  apply Map.equal_of_apply_eq
  intro d point
  apply (targetLift target old).ext
  · exact ((congrArg (fun map => map.apply ((candidate base small).name.value.apply point))
      (lifted base small target old arrow).property).trans ((candidate base small).name.over point)).trans
      (congrArg (fun map => map.apply point) (seedName target old).property).symm
  · exact (congrArg (fun map => map.apply ((candidate base small).name.value.apply point))
        (pullTarget_reads target old (field base small target old arrow))).trans
      ((congrArg (fun map => map.apply ((candidate base small).name.value.apply point)) (field_reads base small target old arrow)).trans
        ((congrArg (fun map => map.apply point) arrow.val.reads).trans
          ((congrArg (fun move => (request (Y := target) move).value.apply point) arrow.property).trans
            (congrArg (fun map => map.apply point) (seedName_reads target old)).symm)))

def fromArrow (arrow : ArrowOver base small target old) : (Maps base small target old).At 0 :=
  ⟨fromZero (input base small) (targetAt target old).project (lifted base small target old arrow),
    Subtype.ext (congrArg (SignatureAlgebraMapCubes.forget (attached.total start) 0).thenMap (lifted_seed base small target old arrow))⟩

theorem to_from (arrow : ArrowOver base small target old) :
    toArrow base small target old (fromArrow base small target old arrow) = arrow := by
  apply Subtype.ext
  apply Arrow.ext arrow.property.symm
  exact (pullTarget_reads target old (field base small target old arrow)).trans (field_reads base small target old arrow)

theorem from_to (cube : (Maps base small target old).At 0) :
    fromArrow base small target old (toArrow base small target old cube) = cube := by
  apply Subtype.ext
  have same : lifted base small target old (toArrow base small target old cube) = vertex base small target old cube := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro d point
    apply (targetLift target old).ext
    · exact (congrArg (fun map => map.apply point) (lifted base small target old (toArrow base small target old cube)).property).trans
        (congrArg (fun map => map.apply point) (vertex base small target old cube).property).symm
    · exact congrArg (fun map => map.apply point) (pullTarget_reads target old (field base small target old (toArrow base small target old cube)))
  change fromZero (input base small) (targetAt target old).project (lifted base small target old (toArrow base small target old cube)) = cube.val
  rw [same]
  exact fromZero_atZero (input base small) (targetAt target old).project cube.val

section Ranked

variable {rank : Nat}

private abbrev demand := (candidate base small).project.thenMap (arity.change old)
private abbrev seedDemand := (attached.project start).thenMap (arity.change old)

private def whole (value : (Maps base small target old).At rank) : Cube (demand base small target old) target.family rank where
  value := value.val.val.thenMap (chart target old).value
  over point := ((chart target old).over (value.val.val.apply point)).trans
    (congrArg (arity.change old).apply (congrArg (fun map => map.apply point) value.val.property))

private def namedSeed : FamilyMap (seedDemand target old) (demand base small target old) (Map.identityMap _) :=
  ⟨(candidate base small).name.value, fun point => congrArg (arity.change old).apply ((candidate base small).name.over point)⟩

private def requested : FamilyMap (seedDemand target old) target.project (Map.identityMap _) :=
  ⟨(request (Y := target) old).value, (request (Y := target) old).over⟩

private theorem whole_named (value : (Maps base small target old).At rank) :
    (namedSeed base small target old).value.thenMap (nameFamily target.family rank (whole base small target old value)).value =
      ((requested target old).thenFamily (constantFamily target.family rank)).value := by
  let source := namedSeed base small target old
  let wanted := requested target old
  let named := nameFamily target.family rank (whole base small target old value)
  have equals : readFamily target.family rank (source.thenFamily named) =
      readFamily target.family rank (wanted.thenFamily (constantFamily target.family rank)) := by
    rw [SignatureNativeUniverseCotensors.read_precompose, read_name]
    apply FamilyMap.equal_of_value_eq
    intro d point
    obtain ⟨argument, tick⟩ := point
    induction tick using Quot.ind with
    | mk ticks =>
      refine Eq.trans ?_ (readFamily_apply target.family rank (wanted.thenFamily (constantFamily target.family rank)) argument ticks).symm
      change (chart target old).value.apply (value.val.val.apply ((candidate base small).name.value.apply argument, Quot.mk _ ticks)) =
        SignatureNativeUniverseCotensors.element target.family rank
          ((constantFamily target.family rank).value.apply ((request (Y := target) old).value.apply argument)) ticks
      have seed := congrArg (fun f : (Space (attached.project start) (targetAt target old).project).At rank =>
        f.val.apply (argument, Quot.mk _ ticks)) value.property
      exact (congrArg (chart target old).value.apply seed).trans
        ((congrArg (fun map => map.apply argument) (seedName_reads target old)).trans
          (element_constant target.family rank _ ticks).symm)
  exact congrArg FamilyMap.value ((name_read target.family rank (source.thenFamily named)).symm.trans
    ((congrArg (nameFamily target.family rank) equals).trans (name_read target.family rank _)))

abbrev RankedArrowOver (rank : Nat) :=
  {arrow : Arrow (candidate base small) (model attached target rank) // arrow.old = old}

/-- Name the full mapping cube in the literal native attachment cotensor. -/
def toRanked (value : (Maps base small target old).At rank) : RankedArrowOver base small target old rank :=
  let named := nameFamily target.family rank (whole base small target old value)
  ⟨⟨⟨old, ⟨named.value, named.over⟩⟩, whole_named base small target old value⟩, rfl⟩

private def rankedName (value : RankedArrowOver base small target old rank) :
    FamilyMap (demand base small target old) (model attached target rank).project (Map.identityMap _) :=
  ⟨value.val.value, fun point => (value.val.display.value.over point).trans
    (congrArg (fun arrow => (arity.change arrow).apply ((candidate base small).project.apply point)) value.property)⟩

private def rankedRead (value : RankedArrowOver base small target old rank) :
    FamilyMap ((forget (candidate base small).total rank).thenMap (candidate base small).project) target.project (arity.change old) :=
  let wide := readFamily target.family rank (rankedName base small target old value)
  ⟨wide.value, wide.over⟩

private abbrev rankedPull (value : RankedArrowOver base small target old rank) :=
  pullTarget target old (rankedRead base small target old value)

private theorem ranked_name_seed (value : RankedArrowOver base small target old rank) :
    (namedSeed base small target old).thenFamily (rankedName base small target old value) =
      (requested target old).thenFamily (constantFamily target.family rank) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (congrArg (fun map => map.apply point) value.val.reads).trans
    (congrArg (fun arrow => ((attached.map arrow).value.thenMap (model attached target rank).name.value).apply point) value.property)

private theorem ranked_read_seed (value : RankedArrowOver base small target old rank) :
    (SignatureNativeUniverseCotensors.pullCube target.family rank (namedSeed base small target old)
      (readFamily target.family rank (rankedName base small target old value))).value =
      (forget (attached.total start) rank).thenMap (request (Y := target) old).value := by
  have compared := (SignatureNativeUniverseCotensors.read_precompose target.family rank (namedSeed base small target old)
      (rankedName base small target old value)).symm.trans
    (congrArg (readFamily target.family rank) (ranked_name_seed base small target old value))
  refine (congrArg FamilyMap.value compared).trans ?_
  apply Map.equal_of_apply_eq
  rintro d ⟨argument, ticks⟩
  induction ticks using Quot.ind with
  | mk ticks =>
    exact (readFamily_apply target.family rank ((requested target old).thenFamily (constantFamily target.family rank))
      argument ticks).trans (element_constant target.family rank ((request (Y := target) old).value.apply argument) ticks)

/-- Recover the whole cubical mapping fibre from a strict arrow to
    the native cotensor, keeping the earlier arrow fixed. -/
def fromRanked (value : RankedArrowOver base small target old rank) : (Maps base small target old).At rank := by
  refine ⟨rankedPull base small target old value, Subtype.ext ?_⟩
  apply Map.equal_of_apply_eq
  rintro d ⟨argument, ticks⟩
  let before := ((candidate base small).name.value.apply argument, ticks)
  apply (targetLift target old).ext
  · exact ((congrArg (fun map => map.apply before) (rankedPull base small target old value).property).trans
      ((candidate base small).name.over argument)).trans
      (congrArg (fun map => map.apply argument) (seedName target old).property).symm
  · exact (congrArg (fun map => map.apply before) (pullTarget_reads target old (rankedRead base small target old value))).trans
      ((congrArg (fun map => map.apply (argument, ticks)) (ranked_read_seed base small target old value)).trans
        (congrArg (fun map => map.apply argument) (seedName_reads target old)).symm)

private theorem whole_fromRanked (value : RankedArrowOver base small target old rank) :
    whole base small target old (fromRanked base small target old value) =
      readFamily target.family rank (rankedName base small target old value) :=
  FamilyMap.equal_of_value_eq (fun point =>
    congrArg (fun map => map.apply point) (pullTarget_reads target old (rankedRead base small target old value)))

theorem toRanked_fromRanked (value : RankedArrowOver base small target old rank) :
    toRanked base small target old (fromRanked base small target old value) = value := by
  apply Subtype.ext
  apply Arrow.ext value.property.symm
  exact congrArg FamilyMap.value
    ((congrArg (nameFamily target.family rank) (whole_fromRanked base small target old value)).trans
      (name_read target.family rank (rankedName base small target old value)))

private theorem rankedName_toRanked (value : (Maps base small target old).At rank) :
    rankedName base small target old (toRanked base small target old value) =
      nameFamily target.family rank (whole base small target old value) :=
  FamilyMap.equal_of_value_eq (fun _ => rfl)

theorem fromRanked_toRanked (value : (Maps base small target old).At rank) :
    fromRanked base small target old (toRanked base small target old value) = value := by
  apply Subtype.ext
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  apply (targetLift target old).ext
  · exact (congrArg (fun map => map.apply point) (rankedPull base small target old (toRanked base small target old value)).property).trans
      (congrArg (fun map => map.apply point) value.val.property).symm
  · exact congrArg (fun (cube : Cube (demand base small target old) target.family rank) => cube.value.apply point)
      ((whole_fromRanked base small target old (toRanked base small target old value)).trans
        ((congrArg (readFamily target.family rank) (rankedName_toRanked base small target old value)).trans
          (read_name target.family rank _)))

def restrictRanked {degree : Nat} (value : RankedArrowOver base small target old rank) (sub : CubeSub rank degree) :
    RankedArrowOver base small target old degree :=
  ⟨value.val.thenDo (restrict attached target sub), (P.models.then_id _).trans value.property⟩

private theorem whole_restrict {degree : Nat} (value : (Maps base small target old).At rank) (sub : CubeSub rank degree) :
    (whole base small target old ((Maps base small target old).restrict value sub)).value =
      (time (candidate base small).total sub).thenMap (whole base small target old value).value := by
  apply Map.equal_of_apply_eq
  intro d point
  rfl

theorem toRanked_restrict {degree : Nat} (value : (Maps base small target old).At rank) (sub : CubeSub rank degree) :
    toRanked base small target old ((Maps base small target old).restrict value sub) =
      restrictRanked base small target old (toRanked base small target old value) sub := by
  apply Subtype.ext
  apply Arrow.ext (P.models.then_id old).symm
  let first := nameFamily target.family degree (whole base small target old ((Maps base small target old).restrict value sub))
  let prior := nameFamily target.family rank (whole base small target old value)
  let next := prior.thenFamily (restrictFamily target.family sub)
  have same : readFamily target.family degree next = readFamily target.family degree first := by
    rw [read_name]
    apply FamilyMap.equal_of_value_eq
    intro d point
    obtain ⟨argument, ticks⟩ := point
    induction ticks using Quot.ind with
    | mk ticks =>
      have actual := (readFamily_apply target.family degree next argument ticks).trans
        (element_restrict target.family sub (prior.value.apply argument) ticks)
      have before := (readFamily_apply target.family rank prior argument (sub.thenDo ticks)).symm.trans
        (congrArg (fun cube : Cube (demand base small target old) target.family rank =>
          cube.value.apply (argument, Quot.mk _ (sub.thenDo ticks))) (read_name target.family rank _))
      exact actual.trans (before.trans
        (congrArg (fun map => map.apply (argument, Quot.mk _ ticks)) (whole_restrict base small target old value sub)).symm)
  exact congrArg FamilyMap.value ((name_read target.family degree first).symm.trans
    ((congrArg (nameFamily target.family degree) same.symm).trans (name_read target.family degree next)))

theorem fromRanked_restrict {degree : Nat} (value : RankedArrowOver base small target old rank) (sub : CubeSub rank degree) :
    fromRanked base small target old (restrictRanked base small target old value sub) =
      (Maps base small target old).restrict (fromRanked base small target old value) sub := by
  have same := toRanked_restrict base small target old (fromRanked base small target old value) sub
  rw [toRanked_fromRanked] at same
  exact (congrArg (fromRanked base small target old) same.symm).trans (fromRanked_toRanked base small target old _)

end Ranked

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentMappingContraction
