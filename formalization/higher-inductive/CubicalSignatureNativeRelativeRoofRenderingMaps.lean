import CubicalSignatureNativeRelativeRoofRendering
import CubicalSignatureNativeReedyRoofBoundaryKan
import CubicalSignatureComposedKanPreservation

namespace NatCubical.Glue.Sections.SignatureNativeRelativeRoofRenderingMaps

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks pairChange)
open SignatureNativeRoofExteriorProfiles (category Profile index request profiles carriers requests)
open SignatureNativeRelativeRoofRendering (Rendering roofOf unit rawLeft rawRight)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}

private abbrev Roofs (X Y : Model (attachment arity cell)) := category arity cell X Y

variable {R T : (Roofs arity cell X Y).Obj}

section Move

variable (edge : (Roofs arity cell X Y).Hom R T)
  {E F : Context.{u}} (project : Map E (Profile arity cell R)) (targetProject : Map F (Profile arity cell T))
  (seed : Map R.apex.total E) (targetSeed : Map T.apex.total F)

/-- An actual raw refinement remembers the entire profile and the exact original unit. -/
structure Move where
  value : Map E F
  pair : value.thenMap targetProject = project.thenMap (SignatureNativeRoofExteriorProfiles.move arity cell edge)
  seed : seed.thenMap value = edge.value.value.thenMap targetSeed

variable {seed targetSeed project targetProject}
  (f : Move arity cell edge project targetProject seed targetSeed)

def profileFamily : FamilyMap project targetProject (SignatureNativeRoofExteriorProfiles.move arity cell edge) where
  value := f.value
  over point := congrArg (fun map : Map E (Profile arity cell T) => map.apply point) f.pair

/-- The same raw refinement over the original apex arity. -/
abbrev rawFamily : FamilyMap (project.thenMap (index arity cell R)) (targetProject.thenMap (index arity cell T))
    (arity.change edge.value.old) :=
  SignatureComposedKanPreservation.map (pairChange arity cell R T edge) (profileFamily arity cell edge f)

end Move

section Prefix

variable {shape : BrownDiagramMatching.Shape (Roofs arity cell X Y)} {rank : Nat}
  (diagram : SignatureNativeRelativeReedyReplacement.Prefix shape (carriers arity cell X Y)
    (profiles arity cell X Y) (requests arity cell X Y) rank)
  {i j : shape.Node} (edge : shape.Edge i j)
  (here : shape.rank i < rank) (there : shape.rank j < rank)

/-- Extract the exact raw edge, full profile equation and original unit
    equation from the relative completion table. -/
def prefixMove : Move arity cell (shape.arrow edge)
    (diagram.entry i here).over (diagram.entry j there).over (diagram.entry i here).unit (diagram.entry j there).unit :=
  ⟨diagram.move edge here there, diagram.over edge here there, diagram.natural edge here there⟩

theorem prefix_rawFamily :
    rawFamily arity cell (shape.arrow edge) (prefixMove arity cell diagram edge here there) =
      SignatureNativeCoherentReedyKan.edgeFamily
        (SignatureNativeReedyProfiledFilling.inputDiagram (SignatureNativeReedyRoofBoundaryKan.indices arity cell) diagram)
        edge here there :=
  FamilyMap.equal_of_value_eq fun _ => rfl

end Prefix

section Render

variable {E F : Context.{u}} {project : Map E (Profile arity cell R)} {targetProject : Map F (Profile arity cell T)}
  {chosen : Kan Cofibrations.original (project.thenMap (index arity cell R))}
  {targetChosen : Kan Cofibrations.original (targetProject.thenMap (index arity cell T))}
  {seed : Map R.apex.total E} {targetSeed : Map T.apex.total F}
  {reads : seed.thenMap project = request arity cell R}
  {targetReads : targetSeed.thenMap targetProject = request arity cell T}
  (before : Rendering arity cell R project chosen seed reads)
  (after : Rendering arity cell T targetProject targetChosen targetSeed targetReads)
  (edge : (Roofs arity cell X Y).Hom R T) (f : Move arity cell edge project targetProject seed targetSeed)

private abbrev comparisonMap :=
  before.chart.decode.thenFamily ((rawFamily arity cell edge f).thenFamily after.chart.encode)

private theorem reads_name :
    (roofOf arity cell seed reads before).apex.name.value.thenMap (comparisonMap arity cell before after edge f).value =
      ((attachment arity cell).map edge.value.old).value.thenMap (roofOf arity cell targetSeed targetReads after).apex.name.value :=
  (congrArg (fun m => (((R.apex.name.value.thenMap seed).thenMap m).thenMap f.value).thenMap after.chart.encode.value)
      before.chart.encode_decode).trans
    ((congrArg (fun m => (R.apex.name.value.thenMap m).thenMap after.chart.encode.value) f.seed).trans
      (congrArg (fun m => (m.thenMap targetSeed).thenMap after.chart.encode.value) edge.value.reads))

/-- Read a relative refinement on the literal chosen displays, including the full name equation. -/
def arrow : Arrow (roofOf arity cell seed reads before).apex (roofOf arity cell targetSeed targetReads after).apex where
  display := ⟨edge.value.old, comparisonMap arity cell before after edge f⟩
  reads := reads_name arity cell before after edge f

theorem arrow_decode :
    (arrow arity cell before after edge f).value.thenMap after.chart.decode.value =
      before.chart.decode.value.thenMap f.value :=
  congrArg (fun m => ((before.chart.decode.value.thenMap f.value).thenMap m)) after.chart.encode_decode

theorem arrow_left :
    (arrow arity cell before after edge f).thenDo (roofOf arity cell targetSeed targetReads after).left = (roofOf arity cell seed reads before).left :=
  Arrow.ext (congrArg (fun (value : Arrow R.apex X) => value.old) edge.left)
    ((congrArg (fun m => m.thenMap (rawLeft arity cell (roof := T) targetProject).value) (arrow_decode arity cell before after edge f)).trans
      (congrArg (fun m => ((before.chart.decode.value.thenMap m).thenMap
        (SignatureNativeRoofExteriorProfiles.left arity cell T).value)) f.pair))

theorem arrow_right :
    (arrow arity cell before after edge f).thenDo (roofOf arity cell targetSeed targetReads after).right = (roofOf arity cell seed reads before).right :=
  Arrow.ext (congrArg (fun (value : Arrow R.apex Y) => value.old) edge.right)
    ((congrArg (fun m => m.thenMap (rawRight arity cell (roof := T) targetProject).value) (arrow_decode arity cell before after edge f)).trans
      (congrArg (fun m => ((before.chart.decode.value.thenMap m).thenMap
        (SignatureNativeRoofExteriorProfiles.right arity cell T).value)) f.pair))

def map : (Roofs arity cell X Y).Hom (roofOf arity cell seed reads before) (roofOf arity cell targetSeed targetReads after) :=
  ⟨arrow arity cell before after edge f, arrow_left arity cell before after edge f, arrow_right arity cell before after edge f⟩

theorem map_decode :
    (map arity cell before after edge f).value.value.thenMap after.chart.decode.value =
      before.chart.decode.value.thenMap f.value :=
  arrow_decode arity cell before after edge f

theorem unit_natural :
    (unit arity cell before.chart seed reads).thenDo (arrow arity cell before after edge f) =
      edge.value.thenDo (unit arity cell after.chart targetSeed targetReads) :=
  Arrow.ext ((P.models.id_then _).trans (P.models.then_id _).symm)
    ((congrArg (fun m => (seed.thenMap m).thenMap (f.value.thenMap after.chart.encode.value)) before.chart.encode_decode).trans
      (congrArg (fun m => m.thenMap after.chart.encode.value) f.seed))

theorem refinement_natural :
    (Roofs arity cell X Y).thenDo (SignatureNativeRelativeRoofRendering.refinement arity cell seed reads before)
      (map arity cell before after edge f) =
    (Roofs arity cell X Y).thenDo edge (SignatureNativeRelativeRoofRendering.refinement arity cell targetSeed targetReads after) :=
  Cocycle.Refinement.ext (@Marks K P arity cell) (unit_natural arity cell before after edge f)

/-- The raw operation and both inverse chart maps retain the exact chosen Kan operation. -/
theorem map_preserves (keeps : (rawFamily arity cell edge f).Preserves chosen targetChosen) :
    (map arity cell before after edge f).value.display.value.Preserves
      (roofOf arity cell seed reads before).apex.family.kan (roofOf arity cell targetSeed targetReads after).apex.family.kan :=
  FamilyMap.Preserves.thenFamily before.chart.decode_preserves (FamilyMap.Preserves.thenFamily keeps after.chart.encode_preserves)

/-- Pass a single composition equation through the exact roof charts.
    The raw refinement can have unrestricted behaviour on other boxes. -/
theorem map_preserves_at {d : Nat} (box : Box (roofOf arity cell seed reads before).apex.project d)
    (ok : Cofibrations.original.allows box.extent)
    (keeps : (rawFamily arity cell edge f).value.apply (chosen.compose (before.chart.decode.mapBox box) ok) =
      targetChosen.compose ((rawFamily arity cell edge f).mapBox (before.chart.decode.mapBox box)) ok) :
    (map arity cell before after edge f).value.value.apply
        ((roofOf arity cell seed reads before).apex.family.kan.compose box ok) =
      (roofOf arity cell targetSeed targetReads after).apex.family.kan.compose
        ((map arity cell before after edge f).value.display.value.mapBox box) ok := by
  let raw := rawFamily arity cell edge f
  let read := before.chart.decode
  let write := after.chart.encode
  let physical := read.mapBox box
  have beforeOutput := before.chart.decode_preserves box ok
  have afterOutput := after.chart.encode_preserves (raw.mapBox physical) ok
  have sameBox : write.mapBox (raw.mapBox physical) = (comparisonMap arity cell before after edge f).mapBox box :=
    (FamilyMap.mapBox_then raw write physical).trans (FamilyMap.mapBox_then read (raw.thenFamily write) box)
  exact (congrArg (fun cube => write.value.apply (raw.value.apply cube)) beforeOutput).trans
    ((congrArg write.value.apply keeps).trans (afterOutput.trans
      (after.chart.family.kan.compose_equal sameBox ok ok)))

end Render

section Laws

variable {E : Context.{u}} {project : Map E (Profile arity cell R)}
  {chosen : Kan Cofibrations.original (project.thenMap (index arity cell R))}
  {seed : Map R.apex.total E} {reads : seed.thenMap project = request arity cell R}
  (before : Rendering arity cell R project chosen seed reads)
  (f : Move arity cell ((Roofs arity cell X Y).id R) project project seed seed)

theorem map_id (identity : f.value = Map.identityMap _) :
    map arity cell before before ((Roofs arity cell X Y).id R) f = (Roofs arity cell X Y).id (roofOf arity cell seed reads before) :=
  Cocycle.Refinement.ext (@Marks K P arity cell)
    (Arrow.ext rfl ((congrArg (fun m => (before.chart.decode.value.thenMap m).thenMap before.chart.encode.value)
      identity).trans before.chart.decode_encode))

variable {U : (Roofs arity cell X Y).Obj} {F G : Context.{u}}
  {targetProject : Map F (Profile arity cell T)} {lastProject : Map G (Profile arity cell U)}
  {targetChosen : Kan Cofibrations.original (targetProject.thenMap (index arity cell T))}
  {lastChosen : Kan Cofibrations.original (lastProject.thenMap (index arity cell U))}
  {targetSeed : Map T.apex.total F} {lastSeed : Map U.apex.total G}
  {targetReads : targetSeed.thenMap targetProject = request arity cell T}
  {lastReads : lastSeed.thenMap lastProject = request arity cell U}
  (after : Rendering arity cell T targetProject targetChosen targetSeed targetReads)
  (last : Rendering arity cell U lastProject lastChosen lastSeed lastReads)
  (first : (Roofs arity cell X Y).Hom R T) (next : (Roofs arity cell X Y).Hom T U)
  (g : Move arity cell first project targetProject seed targetSeed)
  (h : Move arity cell next targetProject lastProject targetSeed lastSeed)
  (overall : Move arity cell ((Roofs arity cell X Y).thenDo first next) project lastProject seed lastSeed)

theorem map_comp (composes : overall.value = g.value.thenMap h.value) :
    map arity cell before last ((Roofs arity cell X Y).thenDo first next) overall =
      (Roofs arity cell X Y).thenDo (map arity cell before after first g) (map arity cell after last next h) :=
  Cocycle.Refinement.ext (@Marks K P arity cell)
    (Arrow.ext rfl ((congrArg (fun m => (before.chart.decode.value.thenMap m).thenMap last.chart.encode.value)
      composes).trans ((congrArg (fun m => (((before.chart.decode.value.thenMap g.value).thenMap m).thenMap h.value).thenMap
        last.chart.encode.value) after.chart.encode_decode).symm)))

end Laws

end
end NatCubical.Glue.Sections.SignatureNativeRelativeRoofRenderingMaps
