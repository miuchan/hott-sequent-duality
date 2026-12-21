import CubicalSignatureNativeMarkedSpanReindexing
import CubicalSignatureNativeCartesianSpanRoofFibre
import CubicalSignatureCocycleNerveInitiality

namespace NatCubical.Glue.Sections.SignatureNativeNonCartesianSpanRoofRefinement

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeVaryingReedySpans (JointSpan includeFixed)
open SignatureNativeVaryingSignedSpanCategory (Marked)
open SignatureNativeMarkedSpanReindexing (object project project_marked factor factor_reads factor_earlier factor_unique reindexVertical_marked)
open SignatureNativeCartesianSpanRoofFibre (Roof fixedEnds)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

private abbrev models := SignatureNativeVaryingReedySpans.category ends

variable {X Y : JointSpan ends} {earlier : P.models.Obj}
  {leftModel rightModel : ReedySpan (fixedEnds (ends := ends) (W := earlier))}
  (left : (models (ends := ends)).Hom ((includeFixed ends earlier).obj leftModel) X)
  (right : (models (ends := ends)).Hom ((includeFixed ends earlier).obj rightModel) Y)

private abbrev source := SignatureNativeCartesianSpanRoofFibre.category (left := left) (right := right)
private abbrev goal := Cocycle.category (D := models (ends := ends)) (Marked ends) X Y

/-- Read the roofs over the given earlier apex in the original total
    roof category, retaining every refinement. -/
def original : Functor (source left right) (goal (X := X) (Y := Y)) where
  obj roof := ⟨(includeFixed ends earlier).obj roof.apex, roof.incoming, roof.outgoing, roof.incoming_mark⟩
  map f := ⟨f.value.val, f.left, f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {new : P.models.Obj} (h : P.models.Hom new earlier) (mark : P.Marked h)
  (relative : ∀ side, UniformFillers (over := matchingMap (interpretedArrow (ends side) h)) Cofibrations.original)

private abbrev old (roof : Roof left right) := (includeFixed ends earlier).obj roof.apex

private abbrev newApex (roof : Roof left right) := object (old left right roof) h relative mark
private abbrev bridge (roof : Roof left right) := project (old left right roof) h relative mark

private def newRoof (roof : Roof left right) : Cocycle (D := models (ends := ends)) (Marked ends) X Y :=
  ⟨newApex left right h mark relative roof,
    (models (ends := ends)).thenDo (bridge left right h mark relative roof) roof.incoming,
    (models (ends := ends)).thenDo (bridge left right h mark relative roof) roof.outgoing,
    (P.adjoinUniverse S).composeMarked (project_marked (old left right roof) h relative mark) roof.incoming_mark⟩

private abbrev across {R T : (source left right).Obj} (f : (source left right).Hom R T) :=
  (models (ends := ends)).thenDo (bridge left right h mark relative R) f.value.val

private theorem reindex_fits {R T : (source left right).Obj} (f : (source left right).Hom R T) :
    (across left right h mark relative f).middle.old = P.models.thenDo (P.models.id new) h :=
  (congrArg (P.models.thenDo h) f.value.property).trans
    ((P.models.then_id h).trans (P.models.id_then h).symm)

private def change {R T : (source left right).Obj} (f : (source left right).Hom R T) :
    (models (ends := ends)).Hom (newApex left right h mark relative R) (newApex left right h mark relative T) :=
  factor (old left right T) h relative mark (across left right h mark relative f) (P.models.id new) (reindex_fits left right h mark relative f)

private theorem change_reads {R T : (source left right).Obj} (f : (source left right).Hom R T) :
    (models (ends := ends)).thenDo (change left right h mark relative f) (bridge left right h mark relative T) = across left right h mark relative f :=
  factor_reads (old left right T) h relative mark _ _ _

private theorem change_earlier {R T : (source left right).Obj} (f : (source left right).Hom R T) :
    (change left right h mark relative f).middle.old = P.models.id new :=
  factor_earlier (old left right T) h relative mark _ _ _

/-- Reindex the actual roofs along a genuinely marked earlier
    refinement. The two sign maps may be non-Cartesian, and the
    refinement maps in the source are the original strict ones. -/
def reindex : Functor (source left right) (goal (X := X) (Y := Y)) where
  obj := newRoof left right h mark relative
  map {_ _} f := ⟨change left right h mark relative f,
    ((models (ends := ends)).assoc _ _ _).symm.trans
      ((congrArg (fun before => (models (ends := ends)).thenDo before _) (change_reads left right h mark relative f)).trans
        (((models (ends := ends)).assoc _ _ _).trans ((congrArg ((models (ends := ends)).thenDo _) f.left)))),
    ((models (ends := ends)).assoc _ _ _).symm.trans
      ((congrArg (fun before => (models (ends := ends)).thenDo before _) (change_reads left right h mark relative f)).trans
        (((models (ends := ends)).assoc _ _ _).trans ((congrArg ((models (ends := ends)).thenDo _) f.right))))⟩
  map_id roof := Cocycle.Refinement.ext (D := models (ends := ends)) (Marked ends)
    (factor_unique (old left right roof) h relative mark (across left right h mark relative ((source left right).id roof))
      (P.models.id new) (reindex_fits left right h mark relative ((source left right).id roof))
      ((models (ends := ends)).id (newApex left right h mark relative roof)) rfl
      (((models (ends := ends)).id_then _).trans ((models (ends := ends)).then_id _).symm)).symm
  map_comp {A B C} f g := by
    apply Cocycle.Refinement.ext (D := models (ends := ends)) (Marked ends)
    let K := models (ends := ends)
    let before := change left right h mark relative f
    let after := change left right h mark relative g
    let previous := bridge left right h mark relative C
    have earlier :
        (K.thenDo before after).middle.old = P.models.id new :=
      (congrArg (fun old => P.models.thenDo old after.middle.old) (change_earlier left right h mark relative f)).trans
        ((congrArg (P.models.thenDo (P.models.id new)) (change_earlier left right h mark relative g)).trans
          (P.models.id_then _))
    have reads : K.thenDo (K.thenDo before after) previous =
        across left right h mark relative ((source left right).thenDo f g) :=
      (K.assoc _ _ _).trans ((congrArg (K.thenDo before) (change_reads left right h mark relative g)).trans
        ((K.assoc _ _ _).symm.trans
          ((congrArg (fun map => K.thenDo map g.value.val) (change_reads left right h mark relative f)).trans (K.assoc _ _ _))))
    change (change left right h mark relative ((source left right).thenDo f g)) = K.thenDo before after
    exact (factor_unique (old left right C) h relative mark (across left right h mark relative ((source left right).thenDo f g))
      (P.models.id new) (reindex_fits left right h mark relative ((source left right).thenDo f g))
      (K.thenDo before after) earlier reads).symm

/-- Marked refinements of the original roofs remain marked under
    this non-Cartesian reindexing. The mixed pullback square cancels
    to the literal pullback of the old marked vertical apex arrow. -/
theorem map_marked {R T : (source left right).Obj} (f : (source left right).Hom R T)
    (covered : Marked ends f.value.val) :
    Marked ends ((reindex left right h mark relative).map f).value :=
  reindexVertical_marked h mark relative f.value.val f.value.property covered

/-- The new apex map gives the original marked comparison on each
    roof and on every refinement of roofs. -/
def comparison : Transformation (reindex left right h mark relative) (original left right) where
  component roof := ⟨bridge left right h mark relative roof, rfl, rfl⟩
  natural f := Cocycle.Refinement.ext (D := models (ends := ends)) (Marked ends) (change_reads left right h mark relative f)

theorem comparison_marked (roof : (source left right).Obj) :
    Marked ends ((comparison left right h mark relative).component roof).value :=
  project_marked (old left right roof) h relative mark

theorem incoming_old (roof : (source left right).Obj) :
    ((reindex left right h mark relative).obj roof).left.middle.old = P.models.thenDo h left.middle.old :=
  congrArg (P.models.thenDo h) roof.incoming_old

theorem outgoing_old (roof : (source left right).Obj) :
    ((reindex left right h mark relative).obj roof).right.middle.old = P.models.thenDo h right.middle.old :=
  congrArg (P.models.thenDo h) roof.outgoing_old

/-- The actual marked apex comparison is a simplicial homotopy on
    the whole input fibre nerve, with every original ordinal restriction. -/
def homotopy :=
  Nerve.transformationHomotopy (comparison left right h mark relative)

section MarkedRefinements

private def narrow {D : PrincipalMatching.SortCategory.{u+1,u+1}} (weak : ∀ {A B}, D.Hom A B → Prop)
    (identities : ∀ A, weak (D.id A))
    (composition : ∀ {A B C} {f : D.Hom A B} {g : D.Hom B C}, weak f → weak g → weak (D.thenDo f g)) :
    PrincipalMatching.SortCategory.{u+1,u+1} where
  Obj := D.Obj
  Hom A B := {f : D.Hom A B // weak f}
  id A := ⟨D.id A, identities A⟩
  thenDo f g := ⟨D.thenDo f.val g.val, composition f.property g.property⟩
  id_then f := Subtype.ext (D.id_then f.val)
  then_id f := Subtype.ext (D.then_id f.val)
  assoc f g h := Subtype.ext (D.assoc f.val g.val h.val)

private abbrev sourceMarked {A B : (source left right).Obj} (f : (source left right).Hom A B) :=
  Marked ends f.value.val

private abbrev goalMarked {A B : (goal (X := X) (Y := Y)).Obj}
    (f : (goal (X := X) (Y := Y)).Hom A B) :=
  Marked ends f.value

/-- Marks on the original vertical span refinements over this earlier
    roof, with the old identity and both strict triangles still stored. -/
def markedSource :=
  narrow (@sourceMarked _ _ _ _ _ _ _ _ _ left right)
    (fun roof => (P.adjoinUniverse S).identityMarked (old left right roof).span.middle)
    (fun {_ _ _} {_ _} first next => (P.adjoinUniverse S).composeMarked first next)

/-- The original marked refinements of varying spans, between actual
    roofs at these endpoints. -/
def markedGoal :=
  narrow (@goalMarked _ _ _ _ X Y) (fun roof => (P.adjoinUniverse S).identityMarked roof.apex.span.middle)
    (fun {_ _ _} {_ _} first next => (P.adjoinUniverse S).composeMarked first next)

def markedOriginal : Functor (markedSource left right) (markedGoal (X := X) (Y := Y)) where
  obj := (original left right).obj
  map f := ⟨(original left right).map f.val, f.property⟩
  map_id A := Subtype.ext ((original left right).map_id A)
  map_comp f g := Subtype.ext ((original left right).map_comp f.val g.val)

/-- The same reindexing is an actual functor of original marked
    refinements, without changing the object class. -/
def markedReindex : Functor (markedSource left right) (markedGoal (X := X) (Y := Y)) where
  obj := (reindex left right h mark relative).obj
  map f := ⟨(reindex left right h mark relative).map f.val, map_marked left right h mark relative f.val f.property⟩
  map_id A := Subtype.ext ((reindex left right h mark relative).map_id A)
  map_comp f g := Subtype.ext ((reindex left right h mark relative).map_comp f.val g.val)

def markedComparison : Transformation (markedReindex left right h mark relative) (markedOriginal left right) where
  component roof := ⟨(comparison left right h mark relative).component roof, comparison_marked left right h mark relative roof⟩
  natural f := Subtype.ext ((comparison left right h mark relative).natural f.val)

/-- The original marked refinements and the reindexed marked refinements
    give the same realized map via their actual marked comparison. -/
def markedHomotopy :=
  Nerve.transformationHomotopy (markedComparison left right h mark relative)

end MarkedRefinements

end
end NatCubical.Glue.Sections.SignatureNativeNonCartesianSpanRoofRefinement
