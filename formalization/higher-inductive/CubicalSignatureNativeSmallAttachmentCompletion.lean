import CubicalSignatureNativeSmallAttachmentModels
import CubicalSignatureNativeSmallKanForward
import CubicalSignatureNativeRelativeKanMappingUniform
import CubicalSignatureNativeFullGuardedJSmallness

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCompletion

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanSmallness (Small nativeModel nativeSeedUnit nativeSeedUnit_over)
open SignatureNativeRelativeKanMappingUniform (nativeContracted)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow category)
open SignatureNativeSmallKanForward (forward forward_seed forward_congr forward_id forward_comp)
open SignatureNativePrefixRelativeMapSpaces (SliceMap atZero fromZero restrict_zero)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} {attached : Attachment arity}

/-- The attachment is named in the seed before a Kan operation is chosen. -/
structure Seed (attached : Attachment arity) (X : P.models.Obj) where
  carrier : Object (arity.space X)
  name : FamilyMap (attached.project X) carrier.project (Map.identityMap _)

def raw (attached : Attachment arity) (X : P.models.Obj) : Seed attached X :=
  ⟨⟨attached.total X, attached.project X⟩, FamilyMap.identityFamily (attached.project X)⟩

def displayed (X : Model attached) : Seed attached X.old :=
  ⟨⟨X.total, X.project⟩, X.name⟩

variable (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))

def completed {X : P.models.Obj} (seed : Seed attached X) (small : Small.{u} seed.carrier.total) : Model attached where
  display := ⟨X, nativeModel seed.carrier (base X) small⟩
  name := ⟨seed.name.value.thenMap (nativeSeedUnit seed.carrier (base X) small), fun point =>
    (congrArg (fun map => map.apply (seed.name.value.apply point)) (nativeSeedUnit_over seed.carrier (base X) small)).trans
      (seed.name.over point)⟩

def unitValue {X : P.models.Obj} (seed : Seed attached X) (small : Small.{u} seed.carrier.total) :=
  nativeSeedUnit seed.carrier (base X) small

theorem unitOver {X : P.models.Obj} (seed : Seed attached X) (small : Small.{u} seed.carrier.total) :
    (unitValue base seed small).thenMap (completed base seed small).project = seed.carrier.project :=
  nativeSeedUnit_over seed.carrier (base X) small

section Forward

variable {X Y : P.models.Obj} {seed : Seed attached X} {target : Seed attached Y}
  (sourceSmall : Small.{u} seed.carrier.total) (targetSmall : Small.{u} target.carrier.total)
  (f : P.models.Hom X Y) (map : FamilyMap seed.carrier.project target.carrier.project (arity.change f))
  (reads : seed.name.value.thenMap map.value = (attached.map f).value.thenMap target.name.value)

/-- Forward completion preserves the constructor names and their whole
    attachment triangle over the actual old-model arrow. -/
def completedMap : Arrow (completed base seed sourceSmall) (completed base target targetSmall) where
  display := ⟨f, forward (base X) sourceSmall (base Y) targetSmall map⟩
  reads := (congrArg seed.name.value.thenMap (forward_seed (base X) sourceSmall (base Y) targetSmall map)).trans
    (congrArg (fun prior => prior.thenMap (unitValue base target targetSmall)) reads)

end Forward

abbrev displaySmall (X : Model attached) : Small.{u} (displayed X).carrier.total := displayedSmall X.family.family (base X.old)

abbrev completionObject (X : Model attached) := completed base (displayed X) (displaySmall base X)

def completionMap {X Y : Model attached} (f : Arrow X Y) : Arrow (completionObject base X) (completionObject base Y) :=
  completedMap base (displaySmall base X) (displaySmall base Y) f.old f.display.value f.reads

def completion : Functor (category attached) (category attached) where
  obj := completionObject base
  map := completionMap base
  map_id X := by
    refine Arrow.ext ?_ ?_
    · rfl
    · let s := displaySmall base X
      let map := (Arrow.id X).display.value
      have exactBase := arity.change_id X.old
      refine (forward_congr (base X.old) s (base X.old) s map exactBase (FamilyMap.identityFamily X.project) rfl).trans ?_
      exact congrArg FamilyMap.value (forward_id (base X.old) s)
  map_comp {X Y Z} f g := by
    refine Arrow.ext ?_ ?_
    · rfl
    · let a := displaySmall base X
      let b := displaySmall base Y
      let c := displaySmall base Z
      have same := forward_congr (base X.old) a (base Z.old) c (f.thenDo g).display.value
        (arity.change_comp f.old g.old) (f.display.value.thenFamily g.display.value) rfl
      exact same.trans (congrArg FamilyMap.value (forward_comp (base X.old) a (base Y.old) b f.display.value
        (base Z.old) c g.display.value))

def unit (X : Model attached) : Arrow X (completionObject base X) where
  display := ⟨P.models.id X.old, ⟨unitValue base (displayed X) (displaySmall base X), fun point =>
    (congrArg (fun map => map.apply point) (unitOver base (displayed X) (displaySmall base X))).trans
      (congrArg (fun map => map.apply (X.project.apply point)) (arity.change_id X.old)).symm⟩⟩
  reads := (congrArg (fun map => map.thenMap (completionObject base X).name.value) (attached.map_id X.old)).symm

theorem unit_natural {X Y : Model attached} (f : Arrow X Y) :
    (unit base X).thenDo (completionMap base f) = f.thenDo (unit base Y) :=
  Arrow.ext ((P.models.id_then f.old).trans (P.models.then_id f.old).symm)
    (forward_seed (base X.old) (displaySmall base X) (base Y.old) (displaySmall base Y) f.display.value)

def unitTransformation : Transformation (RoofNerves.Nerve.identity (category attached)) (completion (attached := attached) base) where
  component := unit base
  natural f := (unit_natural base f).symm

section Retraction

variable (X : Model attached)

private abbrev mapsBack := nativeContracted (displayed X).carrier (displayed X).carrier (base X.old) (displaySmall base X) X.family.kan
private abbrev identityRequest := fromZero X.project X.project ⟨Map.identityMap _, rfl⟩
private abbrev retractionCube := (mapsBack base X).centre.apply (identityRequest X)

private def retractionValue : SliceMap (completionObject base X).project X.project := atZero _ _ (retractionCube base X)

theorem retraction_reads : (unit base X).value.thenMap (retractionValue base X).val = Map.identityMap X.total :=
  (restrict_zero X.project X.project (completionObject base X).project (unit base X).value
    (unitOver base (displayed X) (displaySmall base X)) (retractionCube base X)).symm.trans
    (congrArg (fun cube => (atZero X.project X.project cube).val) ((mapsBack base X).sectionAt (identityRequest X)))

/-- The original chosen Kan operation gives an actual strict retraction
    to the uncompleted display, fixing the whole attachment. -/
def retraction : Arrow (completionObject base X) X where
  display := ⟨P.models.id X.old, ⟨(retractionValue base X).val, fun point =>
    (congrArg (fun map => map.apply point) (retractionValue base X).property).trans
      (congrArg (fun map => map.apply ((completionObject base X).project.apply point)) (arity.change_id X.old)).symm⟩⟩
  reads := (congrArg X.name.value.thenMap (retraction_reads base X)).trans
    (congrArg (fun map => map.thenMap X.name.value) (attached.map_id X.old)).symm

theorem unit_retraction : (unit base X).thenDo (retraction base X) = Arrow.id X :=
  Arrow.ext (P.models.id_then _) (retraction_reads base X)

end Retraction

section Free

variable {X : P.models.Obj} (small : Small.{u} (attached.total X))

abbrev candidate := completed base (raw attached X) small

variable {Y : Model attached} (f : P.models.Hom X Y.old)

def request : FamilyMap (attached.project X) Y.project (arity.change f) := (attached.map f).thenFamily Y.name

/-- The original constructor request canonically maps the completion
    of the raw attachment to the completion of any reachable model. -/
def lift : Arrow (candidate base small) (completionObject base Y) :=
  completedMap base small (displaySmall base Y) f (request f) rfl

theorem lift_seed :
    (candidate base small).name.value.thenMap (lift base small f).value =
      (request f).value.thenMap (unit base Y).value :=
  forward_seed (X := (raw attached X).carrier) (Y := (displayed Y).carrier)
    (base X) small (base Y.old) (displaySmall base Y) (request f)

theorem lift_comp {Z : Model attached} (g : Arrow Y Z) :
    (lift base small f).thenDo (completionMap base g) = lift base small (P.models.thenDo f g.old) := by
  refine Arrow.ext ?_ ?_
  · rfl
  · let b := displaySmall base Y
    let c := displaySmall base Z
    let first := request f
    let next := g.display.value
    let final := request (P.models.thenDo f g.old) (Y := Z)
    have reads : (first.thenFamily next).value = final.value :=
      (congrArg (attached.map f).value.thenMap g.reads).trans
        (congrArg (fun map => map.thenMap Z.name.value) (attached.map_comp f g.old)).symm
    have comp := forward_comp (X := (raw attached X).carrier) (Y := (displayed Y).carrier) (Z := (displayed Z).carrier)
      (base X) small (base Y.old) b first (base Z.old) c next
    have same := forward_congr (X := (raw attached X).carrier) (Y := (displayed Z).carrier)
      (base X) small (base Z.old) c (first.thenFamily next) (arity.change_comp f g.old).symm final reads
    exact (congrArg FamilyMap.value comp).symm.trans same

end Free

section ChangeSeed

variable {X Y Z : P.models.Obj} (firstSize : Small.{u} (attached.total X))
  (nextSize : Small.{u} (attached.total Y)) (lastSize : Small.{u} (attached.total Z))

/-- Move the completed raw generators along a map of earlier models.
    Both the old indexing map and the attached generators are retained. -/
def candidateMap (f : P.models.Hom X Y) : Arrow (candidate base firstSize) (candidate base nextSize) :=
  completedMap base (seed := raw attached X) (target := raw attached Y) firstSize nextSize f (attached.map f) rfl

theorem candidate_id : candidateMap base firstSize firstSize (P.models.id X) = Arrow.id (candidate base firstSize) := by
  refine Arrow.ext ?_ ?_
  · rfl
  · let under := (raw attached X).carrier
    have same := forward_congr (X := under) (Y := under) (base X) firstSize (base X) firstSize (attached.map (P.models.id X))
      (arity.change_id X) (FamilyMap.identityFamily under.project) (attached.map_id X)
    exact same.trans (congrArg FamilyMap.value (forward_id (X := under) (base X) firstSize))

theorem candidate_comp (f : P.models.Hom X Y) (g : P.models.Hom Y Z) :
    (candidateMap base firstSize nextSize f).thenDo (candidateMap base nextSize lastSize g) =
      candidateMap base firstSize lastSize (P.models.thenDo f g) := by
  refine Arrow.ext ?_ ?_
  · rfl
  · let S := (raw attached X).carrier
    let T := (raw attached Y).carrier
    let U := (raw attached Z).carrier
    have comp := forward_comp (X := S) (Y := T) (Z := U)
      (base X) firstSize (base Y) nextSize (attached.map f) (base Z) lastSize (attached.map g)
    have same := forward_congr (X := S) (Y := U) (base X) firstSize (base Z) lastSize
      ((attached.map f).thenFamily (attached.map g)) (arity.change_comp f g).symm
      (attached.map (P.models.thenDo f g)) (attached.map_comp f g).symm
    exact (congrArg FamilyMap.value comp).symm.trans same

theorem lift_source_change {T : Model attached} (f : P.models.Hom X Y) (g : P.models.Hom Y T.old) :
    (candidateMap base firstSize nextSize f).thenDo (lift base nextSize g) = lift base firstSize (P.models.thenDo f g) := by
  refine Arrow.ext ?_ ?_
  · rfl
  · let S := (raw attached X).carrier
    let R := (raw attached Y).carrier
    let D := (displayed T).carrier
    let targetSize := displaySmall base T
    have comp := forward_comp (X := S) (Y := R) (Z := D) (base X) firstSize (base Y) nextSize
      (attached.map f) (base T.old) targetSize (request g)
    have reads : ((attached.map f).thenFamily (request g)).value = (request (P.models.thenDo f g) (Y := T)).value :=
      congrArg (fun map => map.thenMap T.name.value) (attached.map_comp f g).symm
    have same := forward_congr (X := S) (Y := D) (base X) firstSize (base T.old) targetSize
      ((attached.map f).thenFamily (request g)) (arity.change_comp f g).symm (request (P.models.thenDo f g)) reads
    exact (congrArg FamilyMap.value comp).symm.trans same

/-- When the reached raw attachments are small, their completed
    selections are functorial over the entire earlier model category. -/
def candidates (size : ∀ X : P.models.Obj, Small.{u} (attached.total X)) : Functor P.models (category attached) where
  obj X := candidate base (size X)
  map {X Y} f := candidateMap base (size X) (size Y) f
  map_id X := candidate_id base (size X)
  map_comp {X Y Z} f g := (candidate_comp base (size X) (size Y) (size Z) f g).symm

end ChangeSeed
end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCompletion
