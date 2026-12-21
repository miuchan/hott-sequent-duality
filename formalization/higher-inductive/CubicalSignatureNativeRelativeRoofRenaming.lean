import CubicalSignatureNativeRelativeRoofRenderingMaps

namespace NatCubical.Glue.Sections.SignatureNativeRelativeRoofRenaming

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category Profile request index)
open SignatureNativeRelativeRoofRendering (Rendering roofOf rawLeft rawRight)
open SignatureNativeRelativeRoofRenderingMaps (Move rawFamily)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  {R : (category arity cell X Y).Obj} {E : Context.{u}}
  (project : Map E (Profile arity cell R)) (seed : Map R.apex.total E)

abbrev rawOriginal := R.apex.name.value.thenMap seed

/-- A new name over the complete original exterior profile of the roof. -/
structure Name where
  value : Map ((attachment arity cell).total R.apex.old) E
  fixes : value.thenMap project = (rawOriginal arity cell seed).thenMap project

theorem Name.ext {first next : Name arity cell project seed} (same : first.value = next.value) : first = next := by
  cases first
  cases next
  cases same
  rfl

def original : Name arity cell project seed := ⟨rawOriginal arity cell seed, rfl⟩

variable {project seed} {kan : Kan Cofibrations.original (project.thenMap (index arity cell R))}
  {reads : seed.thenMap project = request arity cell R}
  (render : Rendering arity cell R project kan seed reads) (name : Name arity cell project seed)

private abbrev before := roofOf arity cell seed reads render

def model : Model (attachment arity cell) where
  display := (before arity cell render).apex.display
  name := ⟨name.value.thenMap render.chart.encode.value, fun point =>
    (render.chart.encode.over _).trans ((congrArg (index arity cell R).apply
      (congrArg (fun move : Map ((attachment arity cell).total R.apex.old) (Profile arity cell R) => move.apply point)
        (name.fixes.trans (congrArg R.apex.name.value.thenMap reads)))).trans
        (R.apex.name.over point))⟩

private def left : Arrow (model arity cell render name) X where
  display := (before arity cell render).left.display
  reads := by
    let leg := (SignatureNativeRoofExteriorProfiles.left arity cell R).value
    let erase := fun (map : Map E E) => ((rawOriginal arity cell seed).thenMap map).thenMap (rawLeft arity cell project).value
    exact (congrArg (fun map => (name.value.thenMap map).thenMap (rawLeft arity cell project).value)
      render.chart.encode_decode).trans ((congrArg (fun map => map.thenMap leg) name.fixes).trans
      ((congrArg erase render.chart.encode_decode).symm.trans (before arity cell render).left.reads))

private def right : Arrow (model arity cell render name) Y where
  display := (before arity cell render).right.display
  reads := by
    let leg := (SignatureNativeRoofExteriorProfiles.right arity cell R).value
    let erase := fun (map : Map E E) => ((rawOriginal arity cell seed).thenMap map).thenMap (rawRight arity cell project).value
    exact (congrArg (fun map => (name.value.thenMap map).thenMap (rawRight arity cell project).value)
      render.chart.encode_decode).trans ((congrArg (fun map => map.thenMap leg) name.fixes).trans
      ((congrArg erase render.chart.encode_decode).symm.trans (before arity cell render).right.reads))

/-- Only the complete name changes. Both actual displayed legs and
    the inherited marking keep their original interpretation. -/
def roof : (category arity cell X Y).Obj :=
  ⟨model arity cell render name, left arity cell render name, right arity cell render name, render.marked⟩

theorem original_roof : roof arity cell render (original arity cell project seed) = before arity cell render := rfl

section Maps

variable {T : (category arity cell X Y).Obj} {F : Context.{u}}
  {target : Map F (Profile arity cell T)} {targetSeed : Map T.apex.total F}
  {targetKan : Kan Cofibrations.original (target.thenMap (index arity cell T))}
  {targetReads : targetSeed.thenMap target = request arity cell T}
  (next : Rendering arity cell T target targetKan targetSeed targetReads) (nextName : Name arity cell target targetSeed)
  (edge : (category arity cell X Y).Hom R T) (move : Move arity cell edge project target seed targetSeed)
  (compatible : name.value.thenMap move.value = ((attachment arity cell).map edge.value.old).value.thenMap nextName.value)

private abbrev originalArrow := SignatureNativeRelativeRoofRenderingMaps.arrow arity cell render next edge move

/-- A strict whole-name comparison reuses the original displayed map
    and both original refinement triangles. -/
def map : (category arity cell X Y).Hom (roof arity cell render name) (roof arity cell next nextName) where
  value := ⟨(originalArrow arity cell render next edge move).display,
    (congrArg (fun value => (name.value.thenMap value).thenMap (move.value.thenMap next.chart.encode.value))
      render.chart.encode_decode).trans (congrArg (fun value => value.thenMap next.chart.encode.value) compatible)⟩
  left :=
    let exactLeg := SignatureNativeRelativeRoofRenderingMaps.arrow_left arity cell render next edge move
    Arrow.ext (congrArg (fun f : Arrow (before arity cell render).apex X => f.old) exactLeg)
      (congrArg (fun f : Arrow (before arity cell render).apex X => f.value) exactLeg)
  right :=
    let exactLeg := SignatureNativeRelativeRoofRenderingMaps.arrow_right arity cell render next edge move
    Arrow.ext (congrArg (fun f : Arrow (before arity cell render).apex Y => f.old) exactLeg)
      (congrArg (fun f : Arrow (before arity cell render).apex Y => f.value) exactLeg)

theorem map_preserves (preserves : (rawFamily arity cell edge move).Preserves kan targetKan) :
    (map arity cell render name next nextName edge move compatible).value.display.value.Preserves render.chart.family.kan next.chart.family.kan :=
  SignatureNativeRelativeRoofRenderingMaps.map_preserves arity cell render next edge move preserves

end Maps

end
end NatCubical.Glue.Sections.SignatureNativeRelativeRoofRenaming
