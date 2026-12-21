import CubicalSignatureNativeAttachmentAnchoredRefinements
import CubicalSignatureNativeAttachmentAnchoredRightMarking
import CubicalSignatureNativeFullGuardedJSmallness
import CubicalSignatureNativePreservingPathFactorization
import CubicalSignatureGuardedHomotopyZigzags

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentDenominatorRefinements

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeAttachmentAnchoredRefinements
open SignatureNativeAttachmentAnchoredFactor
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativePreservingPathFactorization (compose_keeps)
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Transformation)
open GuardedHomotopyZigzags (SimplicialZigzag)
open RoofNerves

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity}
  {X Y : Model attached} {smallX : Small.{u} X.total}

abbrev Roof (X Y : Model attached) := Cocycle (D := category attached) (Marked attached) X Y

abbrev roofs (X Y : Model attached) := Cocycle.category (D := category attached) (Marked attached) X Y

/-- A roof together with a complete name on the graph anchor of its denominator. -/
structure NamedRoof (smallX : Small.{u} X.total) (Y : Model attached) where
  original : Roof X Y
  smallApex : Small.{u} original.apex.total
  name : Name original.left smallApex smallX

/-- The underlying original refinement can be arbitrary. The additional
    equation checks its action on the complete chosen anchor name. -/
structure Move (first next : NamedRoof smallX Y) where
  original : Cocycle.Refinement (D := category attached) (Marked attached) first.original next.original
  fits : compatible first.original.left first.smallApex smallX next.original.left next.smallApex
    original.value original.left first.name next.name

namespace Move

theorem ext {a b : NamedRoof smallX Y} {first next : Move a b}
    (same : first.original = next.original) : first = next := by
  cases first
  cases next
  cases same
  rfl

def identity (roof : NamedRoof smallX Y) : Move roof roof :=
  ⟨Cocycle.Refinement.identity (D := category attached) (Marked attached) roof.original,
    compatible_id roof.original.left roof.smallApex smallX roof.name⟩

def compose {a b c : NamedRoof smallX Y} (first : Move a b) (next : Move b c) : Move a c :=
  ⟨Cocycle.Refinement.compose (D := category attached) (Marked attached) first.original next.original,
    compatible_comp a.original.left a.smallApex smallX b.original.left b.smallApex first.original.value
      first.original.left a.name b.name first.fits c.original.left c.smallApex next.original.value
      next.original.left c.name next.fits⟩

end Move

abbrev namedCategory (smallX : Small.{u} X.total) (Y : Model attached) : SortCategory where
  Obj := NamedRoof smallX Y
  Hom := Move
  id := Move.identity
  thenDo := Move.compose
  id_then edge := Move.ext ((roofs X Y).id_then edge.original)
  then_id edge := Move.ext ((roofs X Y).then_id edge.original)
  assoc a b c := Move.ext ((roofs X Y).assoc a.original b.original c.original)

variable (smallX Y)

def forget : Functor (namedCategory smallX Y) (roofs X Y) where
  obj roof := roof.original
  map edge := edge.original
  map_id _ := rfl
  map_comp _ _ := rfl

variable {smallX Y}

namespace NamedRoof

abbrev anchorProject (roof : NamedRoof smallX Y) :=
  anchorLeft roof.original.left roof.smallApex smallX roof.name.value roof.name.reads

abbrev intoFactor (roof : NamedRoof smallX Y) :=
  into roof.original.left roof.smallApex smallX roof.name.value

abbrev factorProject (roof : NamedRoof smallX Y) :=
  left roof.original.left roof.smallApex smallX roof.name.value roof.name.reads

abbrev factorDenominator (roof : NamedRoof smallX Y) :=
  right roof.original.left roof.smallApex smallX roof.name.value roof.name.reads

def anchorRoof (roof : NamedRoof smallX Y) : Roof X Y :=
  ⟨roof.name.anchorModel, roof.anchorProject.thenDo roof.original.left,
    roof.anchorProject.thenDo roof.original.right,
    (hypercovers attached).composition
      (anchor_marked roof.original.left roof.smallApex smallX roof.name.value roof.name.reads) roof.original.cover⟩

def factorRoof (roof : NamedRoof smallX Y) : Roof X Y :=
  ⟨roof.name.factorModel, roof.factorDenominator, roof.factorProject.thenDo roof.original.right,
    right_marked roof.original.left roof.smallApex smallX roof.name.value roof.name.reads roof.original.cover⟩

theorem factor_denominator_preserves (roof : NamedRoof smallX Y) :
    roof.factorDenominator.display.value.Preserves roof.name.factorModel.family.kan X.family.kan :=
  right_preserves roof.original.left roof.smallApex smallX roof.name.value roof.name.reads

def toOriginal (roof : NamedRoof smallX Y) : Cocycle.Refinement (D := category attached) (Marked attached) roof.anchorRoof roof.original :=
  ⟨roof.anchorProject, rfl, rfl⟩

def toFactor (roof : NamedRoof smallX Y) : Cocycle.Refinement (D := category attached) (Marked attached) roof.anchorRoof roof.factorRoof :=
  ⟨roof.intoFactor,
    into_right roof.original.left roof.smallApex smallX roof.name.value roof.name.reads,
    ((category attached).assoc roof.intoFactor roof.factorProject roof.original.right).symm.trans
      (congrArg (fun arrow => arrow.thenDo roof.original.right)
        (into_left roof.original.left roof.smallApex smallX roof.name.value roof.name.reads))⟩

end NamedRoof

namespace Move

private theorem triangle {A B C Z E : Model attached} (arrow : Arrow A B) (back : Arrow B C)
    (project : Arrow A Z) (oldProject : Arrow Z C) (first : Arrow Z E) (next : Arrow C E)
    (track : arrow.thenDo back = project.thenDo oldProject) (read : oldProject.thenDo next = first) :
    arrow.thenDo (back.thenDo next) = project.thenDo first :=
  ((category attached).assoc arrow back next).symm.trans
    ((congrArg (fun map => map.thenDo next) track).trans
      (((category attached).assoc project oldProject next).trans (congrArg project.thenDo read)))

def onAnchor {a b : NamedRoof smallX Y} (edge : Move a b) :
    Cocycle.Refinement (D := category attached) (Marked attached) a.anchorRoof b.anchorRoof := by
  let arrow := anchorArrow a.original.left a.smallApex smallX b.original.left b.smallApex
    edge.original.value edge.original.left a.name b.name edge.fits
  have track := anchor_arrow_left a.original.left a.smallApex smallX b.original.left b.smallApex
    edge.original.value edge.original.left a.name b.name edge.fits
  refine ⟨arrow, ?_, ?_⟩
  · exact triangle arrow b.anchorProject a.anchorProject edge.original.value a.original.left b.original.left track edge.original.left
  · exact triangle arrow b.anchorProject a.anchorProject edge.original.value a.original.right b.original.right track edge.original.right

def onFactor {a b : NamedRoof smallX Y} (edge : Move a b) :
    Cocycle.Refinement (D := category attached) (Marked attached) a.factorRoof b.factorRoof := by
  let arrow := factorArrow a.original.left a.smallApex smallX b.original.left b.smallApex
    edge.original.value edge.original.left a.name b.name edge.fits
  have track := factor_arrow_left a.original.left a.smallApex smallX b.original.left b.smallApex
    edge.original.value edge.original.left a.name b.name edge.fits
  refine ⟨arrow, factor_arrow_right a.original.left a.smallApex smallX b.original.left b.smallApex
    edge.original.value edge.original.left a.name b.name edge.fits, ?_⟩
  exact triangle arrow b.factorProject a.factorProject edge.original.value a.original.right b.original.right track edge.original.right

end Move

variable (smallX Y)

def anchors : Functor (namedCategory smallX Y) (roofs X Y) where
  obj := NamedRoof.anchorRoof
  map := Move.onAnchor
  map_id roof := Cocycle.Refinement.ext (D := category attached) (Marked attached)
    (anchor_arrow_id roof.original.left roof.smallApex smallX roof.name)
  map_comp {a b c} first next := Cocycle.Refinement.ext (D := category attached) (Marked attached)
    (anchor_arrow_comp a.original.left a.smallApex smallX b.original.left b.smallApex first.original.value
      first.original.left a.name b.name first.fits c.original.left c.smallApex next.original.value
      next.original.left c.name next.fits).symm

def factors : Functor (namedCategory smallX Y) (roofs X Y) where
  obj := NamedRoof.factorRoof
  map := Move.onFactor
  map_id roof := Cocycle.Refinement.ext (D := category attached) (Marked attached)
    (factor_arrow_id roof.original.left roof.smallApex smallX roof.name)
  map_comp {a b c} first next := Cocycle.Refinement.ext (D := category attached) (Marked attached)
    (factor_arrow_comp a.original.left a.smallApex smallX b.original.left b.smallApex first.original.value
      first.original.left a.name b.name first.fits c.original.left c.smallApex next.original.value
      next.original.left c.name next.fits).symm

/-- The denominator comparison acts on complete refinement chains. -/
def toOriginal : Transformation (anchors Y smallX) (forget Y smallX) where
  component := NamedRoof.toOriginal
  natural {a b} edge := Cocycle.Refinement.ext (D := category attached) (Marked attached)
    (anchor_arrow_left a.original.left a.smallApex smallX b.original.left b.smallApex edge.original.value
      edge.original.left a.name b.name edge.fits)

def toFactors : Transformation (anchors Y smallX) (factors Y smallX) where
  component := NamedRoof.toFactor
  natural {a b} edge := Cocycle.Refinement.ext (D := category attached) (Marked attached)
    (anchor_arrow_into a.original.left a.smallApex smallX b.original.left b.smallApex edge.original.value
      edge.original.left a.name b.name edge.fits)

def originalHomotopy := Nerve.transformationHomotopy (toOriginal Y smallX)

def factorHomotopy := Nerve.transformationHomotopy (toFactors Y smallX)

section Initial

variable (X) (smallArity : ∀ A, Small.{u} (arity.space A))

private theorem smallModel (A : Model attached) (smallArity : ∀ B, Small.{u} (arity.space B)) : Small.{u} A.total :=
  displayedSmall A.family.family (smallArity A.old)

private abbrev sourceSmall (X : Model attached) (smallArity : ∀ B, Small.{u} (arity.space B)) := smallModel X smallArity

private def nameRoof (roof : Roof X Y) : NamedRoof (sourceSmall X smallArity) Y :=
  ⟨roof, smallModel roof.apex smallArity, Name.initial roof.left (smallModel roof.apex smallArity) (sourceSmall X smallArity)⟩

/-- In the geometric attachment category, the canonical initial names
    make the entire reduction natural in arbitrary original refinements. -/
def initial : Functor (roofs X Y) (namedCategory (sourceSmall X smallArity) Y) where
  obj := nameRoof X Y smallArity
  map {a b} edge := ⟨edge, initial_compatible a.left (smallModel a.apex smallArity) (sourceSmall X smallArity)
    b.left (smallModel b.apex smallArity) edge.value edge.left⟩
  map_id _ := Move.ext rfl
  map_comp _ _ := Move.ext rfl

/-- The full subcategory on roofs whose marked left leg preserves the
    chosen Kan operations. Refinements are the original strict ones. -/
abbrev preservingRoofs (X Y : Model attached) : SortCategory where
  Obj := {roof : Roof X Y // roof.left.display.value.Preserves roof.apex.family.kan X.family.kan}
  Hom a b := (roofs X Y).Hom a.val b.val
  id a := (roofs X Y).id a.val
  thenDo a b := (roofs X Y).thenDo a b
  id_then a := (roofs X Y).id_then a
  then_id a := (roofs X Y).then_id a
  assoc a b c := (roofs X Y).assoc a b c

def inclusion : Functor (preservingRoofs X Y) (roofs X Y) where
  obj := Subtype.val
  map edge := edge
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev initialAnchors := (initial X Y smallArity).comp (anchors Y (sourceSmall X smallArity))

private abbrev initialFactors := (initial X Y smallArity).comp (factors Y (sourceSmall X smallArity))

def replace : Functor (roofs X Y) (preservingRoofs X Y) where
  obj roof := ⟨(initialFactors X Y smallArity).obj roof, (nameRoof X Y smallArity roof).factor_denominator_preserves⟩
  map edge := (initialFactors X Y smallArity).map edge
  map_id := (initialFactors X Y smallArity).map_id
  map_comp := (initialFactors X Y smallArity).map_comp

private def restrictedAnchors : Functor (preservingRoofs X Y) (preservingRoofs X Y) where
  obj roof := ⟨(initialAnchors X Y smallArity).obj roof.val,
    let named := nameRoof X Y smallArity roof.val
    compose_keeps attached (anchor_preserves roof.val.left named.smallApex (sourceSmall X smallArity)
      named.name.value named.name.reads) roof.property⟩
  map edge := (initialAnchors X Y smallArity).map edge
  map_id a := (initialAnchors X Y smallArity).map_id a.val
  map_comp a b := (initialAnchors X Y smallArity).map_comp a b

private def ambientOriginal : Transformation (initialAnchors X Y smallArity) (Nerve.identity (roofs X Y)) where
  component roof := (toOriginal Y (sourceSmall X smallArity)).component ((initial X Y smallArity).obj roof)
  natural edge := (toOriginal Y (sourceSmall X smallArity)).natural ((initial X Y smallArity).map edge)

private def ambientFactor : Transformation (initialAnchors X Y smallArity) ((replace X Y smallArity).comp (inclusion X Y)) where
  component roof := (toFactors Y (sourceSmall X smallArity)).component ((initial X Y smallArity).obj roof)
  natural edge := (toFactors Y (sourceSmall X smallArity)).natural ((initial X Y smallArity).map edge)

private def restrictedOriginal : Transformation (restrictedAnchors X Y smallArity)
    (Nerve.identity (preservingRoofs X Y)) where
  component roof := (ambientOriginal X Y smallArity).component roof.val
  natural edge := (ambientOriginal X Y smallArity).natural edge

private def restrictedFactor : Transformation (restrictedAnchors X Y smallArity)
    ((inclusion X Y).comp (replace X Y smallArity)) where
  component roof := (ambientFactor X Y smallArity).component roof.val
  natural edge := (ambientFactor X Y smallArity).natural edge

/-- The ambient composite is homotopic to the identity on the whole
    refinement nerve, through the common anchor functor. -/
theorem ambientComparison : SimplicialZigzag ((replace X Y smallArity).comp (inclusion X Y))
    (Nerve.identity (roofs X Y)) :=
  .trans (.reverse (.step (Nerve.transformationHomotopy (ambientFactor X Y smallArity))))
    (.step (Nerve.transformationHomotopy (ambientOriginal X Y smallArity)))

/-- The same comparison stays within the preserving-denominator full
    subcategory when the input denominator already preserves Kan. -/
theorem preservingComparison : SimplicialZigzag ((inclusion X Y).comp (replace X Y smallArity))
    (Nerve.identity (preservingRoofs X Y)) :=
  .trans (.reverse (.step (Nerve.transformationHomotopy (restrictedFactor X Y smallArity))))
    (.step (Nerve.transformationHomotopy (restrictedOriginal X Y smallArity)))

end Initial

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentDenominatorRefinements
