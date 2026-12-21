import CubicalGlueFibreExtension
import CubicalPresheafFilling
import CubicalSignatureNativePointedEndpointFilling

namespace NatCubical.Glue.Sections.GlueSectionFibreExtension

open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)

universe u v

noncomputable section

variable {context : Presheaf.{u}} {face : Face context} (data : Data.{u,v} context face)
  (project : Map data.Base data.Part)
  (projectOver : project.thenMap data.partOver = data.baseOver)
  (split : data.forward.thenMap project = Map.identityMap data.Part)
  (partKan : Kan Cofibrations.original data.partOver)

variable {d : Nat} {base : data.Base.At d} {extent : Extent d}
  (boundary : Data.FibreBoundary (data := data) base extent)
  (allowed : Cofibrations.original.allows extent)

/-- Project the original wall paths to the part family. Its cap is the
    image of the given base element under the uniform projection. -/
def partBox : Box data.partOver d where
  parameter := context.restrict (data.baseOver.apply base) CubeSub.weaken
  extent := extent
  cap := project.apply base
  side := boundary.path.map project
  capAt := (congrArg (fun map => map.apply base) projectOver).trans
    (restrict_weaken_close context (data.baseOver.apply base) false).symm
  sideAt := by
    intro e sub visible
    refine (congrArg (fun map => map.apply (boundary.path.value sub visible)) projectOver).trans
      ((boundary.pathAt sub visible).trans ?_)
    rw [context.compose, weaken_lift]
  lower := by
    intro e sub visible
    exact (project.natural (boundary.path.value sub visible) (CubeSub.close false)).trans
      ((congrArg project.apply (boundary.lower sub visible)).trans (project.natural base sub).symm)

theorem partBox_pull {e : Nat} (sub : CubeSub d e) :
    (partBox data project projectOver boundary).pull sub = partBox data project projectOver (boundary.pull sub) := by
  apply Box.ext_components
  · exact (restrict_weaken_lift context (data.baseOver.apply base) sub).trans
      (congrArg (context.restrict · CubeSub.weaken) (data.baseOver.natural base sub))
  · rfl
  · exact project.natural base sub
  · intros
    rfl

private abbrev filling := partKan.deriveFilling (fun dim => Extent.newest_allowed dim false)

private abbrev partLine := (filling data partKan).fill (partBox data project projectOver boundary) allowed

private abbrev piece := data.Part.restrict (partLine data project projectOver partKan boundary allowed) (CubeSub.close true)

private theorem partLine_pull {e : Nat} (sub : CubeSub d e) :
    data.Part.restrict (partLine data project projectOver partKan boundary allowed) sub.lift =
      partLine data project projectOver partKan (boundary.pull sub) (Cofibrations.original.pull allowed sub) :=
  ((filling data partKan).natural (partBox data project projectOver boundary) allowed sub).trans
    ((filling data partKan).fill_equal (partBox_pull data project projectOver boundary sub) _ _)

include split in
private theorem piece_wall {e : Nat} (sub : CubeSub d e) (visible : extent.holds sub) :
    data.Part.restrict (piece data project projectOver partKan boundary allowed) sub = boundary.piece.value sub visible := by
  have ends := Box.end_restrict (partLine data project projectOver partKan boundary allowed) sub true
  have onSide := (filling data partKan).onSide (partBox data project projectOver boundary) allowed sub visible
  exact ends.trans ((congrArg (data.Part.restrict · (CubeSub.close true)) onSide).trans
    ((project.natural (boundary.path.value sub visible) (CubeSub.close true)).trans
      ((congrArg project.apply (boundary.upper sub visible)).trans
        (congrArg (fun map => map.apply (boundary.piece.value sub visible)) split))))

private theorem piece_pull {e : Nat} (sub : CubeSub d e) :
    data.Part.restrict (piece data project projectOver partKan boundary allowed) sub =
      piece data project projectOver partKan (boundary.pull sub) (Cofibrations.original.pull allowed sub) :=
  (Box.end_restrict (partLine data project projectOver partKan boundary allowed) sub true).trans
    (congrArg (data.Part.restrict · (CubeSub.close true)) (partLine_pull data project projectOver partKan boundary allowed sub))

private def request : RelativeEnds project d where
  named := partLine data project projectOver partKan boundary allowed
  point side := if side then data.forward.apply (piece data project projectOver partKan boundary allowed) else base
  atEnd side := by
    cases side with
    | false => exact ((filling data partKan).lower (partBox data project projectOver boundary) allowed).symm
    | true => exact congrArg (fun map => map.apply (piece data project projectOver partKan boundary allowed)) split

private abbrev wall (boundary : Data.FibreBoundary (data := data) base extent) : Partial (paths data.Base) extent :=
  ⟨boundary.path.value, boundary.path.natural, boundary.path.congruent⟩

/-- The original wall is a wall of lifts of the chosen part line with
    the prescribed base and forward value as its two complete ends. -/
private theorem request_fits :
    CubeLifting.OnCube (relativeEndsMap project) (request data project projectOver split partKan boundary allowed) (wall data boundary) := by
  intro e sub visible
  apply RelativeEnds.ext project
  · exact ((filling data partKan).onSide (partBox data project projectOver boundary) allowed sub visible).symm
  · funext side
    cases side with
    | false => exact boundary.lower sub visible
    | true =>
      exact (boundary.upper sub visible).trans
        ((congrArg data.forward.apply (piece_wall data project projectOver split partKan boundary allowed sub visible).symm).trans
          (data.forward.natural _ sub).symm)

private theorem request_pull {e : Nat} (sub : CubeSub d e) :
    (relativeEnds project).restrict (request data project projectOver split partKan boundary allowed) sub =
      request data project projectOver split partKan (boundary.pull sub) (Cofibrations.original.pull allowed sub) := by
  apply RelativeEnds.ext project
  · exact partLine_pull data project projectOver partKan boundary allowed sub
  · funext side
    cases side with
    | false => rfl
    | true =>
      exact (data.forward.natural _ sub).trans
        (congrArg data.forward.apply (piece_pull data project projectOver partKan boundary allowed sub))

variable (uniform : UniformFillers (over := project) Cofibrations.original)

private def lifted := (relativeEndsUniform project uniform).lifts extent allowed
  (request data project projectOver split partKan boundary allowed) (wall data boundary)
  (request_fits data project projectOver split partKan boundary allowed)

private theorem lift_same {e : Nat} {extent : Extent e} {one next : RelativeEnds project e}
    (same : one = next) (allowed : Cofibrations.original.allows extent) (wall : Partial (paths data.Base) extent)
    (before : CubeLifting.OnCube (relativeEndsMap project) one wall)
    (after : CubeLifting.OnCube (relativeEndsMap project) next wall) :
    ((relativeEndsUniform project uniform).lifts extent allowed one wall before).value =
      ((relativeEndsUniform project uniform).lifts extent allowed next wall after).value := by
  cases same
  rfl

private theorem lifted_pull {e : Nat} (sub : CubeSub d e) :
    data.Base.restrict (lifted data project projectOver split partKan boundary allowed uniform).value sub.lift =
      (lifted data project projectOver split partKan (boundary.pull sub) (Cofibrations.original.pull allowed sub) uniform).value := by
  let chosen := request data project projectOver split partKan boundary allowed
  let later := request data project projectOver split partKan (boundary.pull sub) (Cofibrations.original.pull allowed sub)
  let fits : CubeLifting.OnCube (relativeEndsMap project) chosen (wall data boundary) :=
    request_fits data project projectOver split partKan boundary allowed
  let after : CubeLifting.OnCube (relativeEndsMap project) later (wall data (boundary.pull sub)) :=
    request_fits data project projectOver split partKan (boundary.pull sub) (Cofibrations.original.pull allowed sub)
  let eq := request_pull data project projectOver split partKan boundary allowed sub
  have before : CubeLifting.OnCube (relativeEndsMap project) ((relativeEnds project).restrict chosen sub)
      ((wall data boundary).pull sub) := eq.symm ▸ after
  exact ((relativeEndsUniform project uniform).natural allowed chosen (wall data boundary) fits sub before).trans
    (lift_same data project uniform eq _ _ before after)

private def point : Data.FibrePoint (data := data) base where
  piece := piece data project projectOver partKan boundary allowed
  path := (lifted data project projectOver split partKan boundary allowed uniform).value
  pathAt := (congrArg (fun map => map.apply (lifted data project projectOver split partKan boundary allowed uniform).value)
    projectOver).symm.trans
    ((congrArg (fun value : RelativeEnds project d => data.partOver.apply value.named)
      (lifted data project projectOver split partKan boundary allowed uniform).over).trans
        ((filling data partKan).atParameter (partBox data project projectOver boundary) allowed))
  lower := congrArg (fun value : RelativeEnds project d => value.point false)
    (lifted data project projectOver split partKan boundary allowed uniform).over
  upper := congrArg (fun value : RelativeEnds project d => value.point true)
    (lifted data project projectOver split partKan boundary allowed uniform).over

/-- A section of a uniform projection has CCHM homotopy-fibre extension.
    The actual part family supplies its full Kan fill. The uniform
    projection then lifts that line with both endpoints prescribed. -/
def extension : Data.FibreExtension (data := data) (cof := Cofibrations.original) where
  extend _ _ _ allowed boundary := point data project projectOver split partKan boundary allowed uniform
  pieceBoundary _ _ _ allowed boundary sub visible :=
    piece_wall data project projectOver split partKan boundary allowed sub visible
  pathBoundary _ _ _ allowed boundary sub visible :=
    (lifted data project projectOver split partKan boundary allowed uniform).agrees sub visible
  pieceNatural _ _ _ allowed boundary sub _ := piece_pull data project projectOver partKan boundary allowed sub
  pathNatural _ _ _ allowed boundary sub _ := lifted_pull data project projectOver split partKan boundary allowed uniform sub

end
end NatCubical.Glue.Sections.GlueSectionFibreExtension
