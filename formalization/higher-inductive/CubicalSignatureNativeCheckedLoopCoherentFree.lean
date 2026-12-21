import CubicalSignatureNativeCheckedLoopDisplays
import CubicalSignatureNativePrefixCoherentLoopLifting

namespace NatCubical.Glue.Sections.SignatureNativeCheckedLoopCoherentFree

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedPointedLoop (AdmitsPoint installed)
open SignatureNativeCheckedLoopDisplays (Models underlying readAttachment Commutes fromArrow arrow_reads arrows_ext)
open SignatureNativePrefixLoopAttachment (Loop projection mapAlong)
open SignatureNativePrefixUniverseModels (Arrow)
open SignatureNativePrefixRelativeMapSpaces (SliceMap Space atZero fromZero fromZero_atZero)
open SignatureNativePrefixLoopPairLifting (Mono PairLifts)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativePrefixCoherentLoopLifting (contractedLoop restriction)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (accepted : AdmitsPoint site host)
  {source target : Models site host accepted}
  (earlier : P.models.Hom (underlying site host accepted source).old (underlying site host accepted target).old)

private abbrev A := site.input.space (underlying site host accepted source).old
private abbrev sourceDisplay := underlying site host accepted source
private abbrev to := underlying site host accepted target
private abbrev parameterChange := site.input.change earlier
private abbrev domain := (sourceDisplay site host accepted (source := source)).projection

abbrev targetFibre := (to site host accepted (target := target)).family.reindex (parameterChange site host accepted earlier)
private abbrev fibreLift := (to site host accepted (target := target)).family.family.reindexLift (parameterChange site host accepted earlier)
private abbrev includeFibre := ((to site host accepted (target := target)).family.family.reindexFamilyMap (parameterChange site host accepted earlier)).value

private abbrev targetRequest :=
  (mapAlong (parameterChange site host accepted earlier)).value.thenMap (readAttachment site host accepted target).value

private theorem raw_request_at {d : Nat} (point : (SignatureNativePrefixLoopAttachment.attachment (A site host accepted (source := source))).At d) :
    (to site host accepted (target := target)).projection.apply
      ((targetRequest site host accepted earlier).apply point) =
      (parameterChange site host accepted earlier).apply point.1 :=
  (readAttachment site host accepted target).over ((mapAlong (parameterChange site host accepted earlier)).value.apply point)

/-- The target attachment at a fixed earlier arrow is obtained by
    Cartesian lifting from the actual target's checked loop and point. -/
def pulledAttachment :
    FamilyMap (projection (A site host accepted (source := source)))
      (targetFibre site host accepted earlier).family.projection (Map.identityMap _) :=
  ⟨liftMap (fibreLift site host accepted earlier) (projection _) (targetRequest site host accepted earlier)
      (raw_request_at site host accepted earlier),
    fun point => (fibreLift site host accepted earlier).lift_parameter _ _ (raw_request_at site host accepted earlier point)⟩

theorem pulledAttachment_reads :
    (pulledAttachment site host accepted earlier).value.thenMap (includeFibre site host accepted earlier) =
      targetRequest site host accepted earlier :=
  Map.equal_of_apply_eq fun point =>
    (fibreLift site host accepted earlier).lift_value _ _ (raw_request_at site host accepted earlier point)

abbrev sourceLoop := Loop.read (readAttachment site host accepted source)
abbrev requestLoop := Loop.read (pulledAttachment site host accepted earlier)

abbrev restrictionMap :=
  restriction (domain site host accepted (source := source))
    (targetFibre site host accepted earlier).family.projection (sourceLoop site host accepted (source := source))

abbrev requested :=
  fromZero (projection (A site host accepted (source := source)))
    (targetFibre site host accepted earlier).family.projection
    ⟨(pulledAttachment site host accepted earlier).value, Map.equal_of_apply_eq (pulledAttachment site host accepted earlier).over⟩

variable (mono : Mono (sourceLoop site host accepted (source := source)).name.value)
  (lifts : PairLifts (domain site host accepted (source := source))
    (targetFibre site host accepted earlier).family.projection (sourceLoop site host accepted (source := source)).name.value)

/-- The comparison computes all higher relative extensions over the
    original earlier arrow by the concrete pair-lifting construction. -/
def contracted :=
  contractedLoop (domain site host accepted (source := source))
    (targetFibre site host accepted earlier).family.projection (sourceLoop site host accepted (source := source)) mono lifts

private def asOriginal (move : SliceMap (domain site host accepted (source := source))
    (targetFibre site host accepted earlier).family.projection) :
    Arrow (underlying site host accepted source) (underlying site host accepted target) where
  old := earlier
  value := ⟨move.val.thenMap (includeFibre site host accepted earlier), fun point =>
    (((to site host accepted (target := target)).family.family.reindexFamilyMap (parameterChange site host accepted earlier)).over
      (move.val.apply point)).trans (congrArg (parameterChange site host accepted earlier).apply (congrArg (fun map => map.apply point) move.property))⟩

abbrev ZeroFibre :=
  {cube : (Space (domain site host accepted (source := source)) (targetFibre site host accepted earlier).family.projection).At 0 //
    (restrictionMap site host accepted earlier).apply cube = requested site host accepted earlier}

abbrev StrictOver :=
  {move : (installed site host accepted).models.Hom source target // move.old.old.old = earlier}

private theorem triangle_of_restriction
    (move : SliceMap (domain site host accepted (source := source)) (targetFibre site host accepted earlier).family.projection)
    (restricts : (readAttachment site host accepted source).value.thenMap move.val =
      (pulledAttachment site host accepted earlier).value) :
    Commutes site host accepted (asOriginal site host accepted earlier move) := by
  change ((readAttachment site host accepted source).value.thenMap move.val).thenMap
    (includeFibre site host accepted earlier) = targetRequest site host accepted earlier
  exact (congrArg (fun map => map.thenMap (includeFibre site host accepted earlier)) restricts).trans
    (pulledAttachment_reads site host accepted earlier)

private theorem slice_zero (cube : ZeroFibre site host accepted earlier) :
    (readAttachment site host accepted source).value.thenMap
      (atZero (domain site host accepted (source := source)) (targetFibre site host accepted earlier).family.projection cube.val).val =
      (pulledAttachment site host accepted earlier).value := by
  let sourceOver := domain site host accepted (source := source)
  let outputOver := (targetFibre site host accepted earlier).family.projection
  have original := congrArg FamilyMap.value (Loop.name_read (readAttachment site host accepted source))
  exact (congrArg (fun map => map.thenMap (atZero sourceOver outputOver cube.val).val) original).symm.trans
    (congrArg (fun observed => (atZero (projection _) outputOver observed).val) cube.property)

/-- The rank-zero fibre agrees with the actual strict arrows of the
    written telescope over the specified earlier map. -/
def zeroArrow (cube : ZeroFibre site host accepted earlier) : StrictOver site host accepted earlier :=
  let sectionValue := atZero (domain site host accepted (source := source))
    (targetFibre site host accepted earlier).family.projection cube.val
  ⟨fromArrow site host accepted (asOriginal site host accepted earlier sectionValue)
    (triangle_of_restriction site host accepted earlier sectionValue (slice_zero site host accepted earlier cube)), rfl⟩

private theorem arrow_fits (move : StrictOver site host accepted earlier) {d : Nat}
    (cube : (sourceDisplay site host accepted (source := source)).family.family.total.At d) :
    (to site host accepted (target := target)).projection.apply (move.val.old.old.value.value.apply cube) =
      (parameterChange site host accepted earlier).apply ((domain site host accepted (source := source)).apply cube) :=
  (move.val.old.old.value.over cube).trans
    (congrArg (fun name => (site.input.change name).apply ((domain site host accepted (source := source)).apply cube)) move.property)

private def intoFibre (move : StrictOver site host accepted earlier) :
    SliceMap (domain site host accepted (source := source)) (targetFibre site host accepted earlier).family.projection :=
  let chosen := fibreLift site host accepted earlier
  ⟨liftMap chosen (domain site host accepted (source := source)) move.val.old.old.value.value
    (arrow_fits site host accepted earlier move),
    Map.equal_of_apply_eq fun cube => chosen.lift_parameter _ _ (arrow_fits site host accepted earlier move cube)⟩

private theorem intoFibre_reads (move : StrictOver site host accepted earlier) :
    (intoFibre site host accepted earlier move).val.thenMap (includeFibre site host accepted earlier) =
      move.val.old.old.value.value :=
  Map.equal_of_apply_eq fun cube => (fibreLift site host accepted earlier).lift_value _ _
    (arrow_fits site host accepted earlier move cube)

private theorem arrow_slice (move : StrictOver site host accepted earlier) :
    (readAttachment site host accepted source).value.thenMap (intoFibre site host accepted earlier move).val =
      (pulledAttachment site host accepted earlier).value := by
  apply Map.equal_of_apply_eq
  intro d cube
  apply (fibreLift site host accepted earlier).ext
  · exact (congrArg (fun name => name.apply ((readAttachment site host accepted source).value.apply cube))
      (intoFibre site host accepted earlier move).property).trans
      (((readAttachment site host accepted source).over cube).trans
        ((pulledAttachment site host accepted earlier).over cube).symm)
  · have observed := (arrow_reads site host accepted move.val).trans
      (congrArg (fun name => (mapAlong (site.input.change name)).value.thenMap
        (readAttachment site host accepted target).value) move.property)
    exact (congrArg (fun name => name.apply ((readAttachment site host accepted source).value.apply cube))
      (intoFibre_reads site host accepted earlier move)).trans
      ((congrArg (fun name => name.apply cube) observed).trans
        (congrArg (fun name => name.apply cube) (pulledAttachment_reads site host accepted earlier)).symm)

def arrowZero (move : StrictOver site host accepted earlier) : ZeroFibre site host accepted earlier := by
  let sourceOver := domain site host accepted (source := source)
  let outputOver := (targetFibre site host accepted earlier).family.projection
  let lift := intoFibre site host accepted earlier move
  let cube := fromZero sourceOver outputOver lift
  refine ⟨cube, ?_⟩
  let over := projection (A site host accepted (source := source))
  let observed := (restrictionMap site host accepted earlier).apply cube
  have exactMap : atZero over outputOver observed = atZero over outputOver (requested site host accepted earlier) :=
    Subtype.ext ((congrArg (fun name => name.value.thenMap lift.val)
      (Loop.name_read (readAttachment site host accepted source))).trans (arrow_slice site host accepted earlier move))
  exact (fromZero_atZero over outputOver observed).symm.trans
    ((congrArg (fromZero over outputOver) exactMap).trans (fromZero_atZero over outputOver (requested site host accepted earlier)))

theorem zeroArrow_arrowZero (move : StrictOver site host accepted earlier) :
    zeroArrow site host accepted earlier (arrowZero site host accepted earlier move) = move := by
  apply Subtype.ext
  apply arrows_ext
  exact Arrow.ext move.property.symm (intoFibre_reads site host accepted earlier move)

theorem arrowZero_zeroArrow (cube : ZeroFibre site host accepted earlier) :
    arrowZero site host accepted earlier (zeroArrow site host accepted earlier cube) = cube := by
  apply Subtype.ext
  have same : intoFibre site host accepted earlier (zeroArrow site host accepted earlier cube) =
      atZero (domain site host accepted (source := source)) (targetFibre site host accepted earlier).family.projection cube.val := by
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro d point
    apply (fibreLift site host accepted earlier).ext
    · exact (congrArg (fun map => map.apply point)
        (intoFibre site host accepted earlier (zeroArrow site host accepted earlier cube)).property).trans
        (congrArg (fun map => map.apply point)
          (atZero (domain site host accepted (source := source)) (targetFibre site host accepted earlier).family.projection cube.val).property).symm
    · exact congrArg (fun map => map.apply point) (intoFibre_reads site host accepted earlier (zeroArrow site host accepted earlier cube))
  exact (congrArg (fromZero (domain site host accepted (source := source)) (targetFibre site host accepted earlier).family.projection) same).trans
    (fromZero_atZero (domain site host accepted (source := source)) (targetFibre site host accepted earlier).family.projection cube.val)

private def centre : ZeroFibre site host accepted earlier :=
  let proof := contracted site host accepted earlier mono lifts
  ⟨proof.centre.apply (requested site host accepted earlier), proof.sectionAt (requested site host accepted earlier)⟩

/-- The centre of the coherent lifting comparison produces an ordinary
    arrow of the actual checked signature over precisely the earlier map. -/
def chosenArrow : (installed site host accepted).models.Hom source target :=
  (zeroArrow site host accepted earlier (centre site host accepted earlier mono lifts)).val

theorem chosenArrow_over : (chosenArrow site host accepted earlier mono lifts).old.old.old = earlier :=
  (zeroArrow site host accepted earlier (centre site host accepted earlier mono lifts)).property

end
end NatCubical.Glue.Sections.SignatureNativeCheckedLoopCoherentFree
