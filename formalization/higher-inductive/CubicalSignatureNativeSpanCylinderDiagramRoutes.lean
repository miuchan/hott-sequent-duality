import CubicalSignatureNativeSpanCylinderRoutes
import CubicalSignatureNativeMarkedTransportRowLifts

namespace NatCubical.Glue.Sections.SignatureNativeSpanCylinderDiagramRoutes

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingTransportRoutes (Way)
open SignatureNativeVaryingSpanLineSampling (sample)
open SignatureNativeVaryingSpanCylinder (spanFunctor)
open SignatureNativeSpanCylinderRoutes
  (SignedCylinderMap render render_track readCylinder readCylinder_earlier render_injective render_post read_render render_read_value)
open SignatureNativeMarkedTransportRowLifts (earlierLine earlierSpan)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeSignedSpanCylinder (Clock)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open SignatureMarkedRowCartesianLifts (transformation_ext)

universe u j

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev lines := SignatureNativePrefixCodeLineModels.category ends

section Pre

variable {X Z : JointSpan ends} {Y : Model ends} (move : (spans (ends := ends)).Hom X Z) (route : Way Z Y)

private abbrev input (V : JointSpan ends) (side : Bool) := (V.span.leg side).value.value
private abbrev raw := SignatureNativeVaryingSpanCylinder.arrow ends move
private abbrev composed := (spans (ends := ends)).thenDo move route

/-- Precomposition by any original varying span map acts on the
strict cylinder reading. The actual signed endpoint arrows and
entire generalized clock are both retained. -/
theorem render_pre :
    (render (composed move route)).display.value =
      (raw move).total.value.thenMap (render route).display.value := by
  apply SignatureNativeSignedSpanCylinder.ext (input X)
  · intro side
    have mapped := congrArg (fun m => m.total.value)
      (SignatureNativeVaryingSpanCylinder.arrow_signed ends move side)
    have source := (render (composed move route)).signs side
    have target := (render route).signs side
    exact source.trans
      ((congrArg (fun e => e.thenMap (Y.includeEnd side).value) ((ends side).map_comp move.middle.old route.middle.old)).trans
        ((congrArg ((ends side).change move.middle.old).value.thenMap target.symm).trans
          (congrArg (fun m => m.thenMap (render route).display.value) mapped.symm)))
  · have mapped := SignatureNativeSignedSpanCylinder.map_track (input X) (input Z)
      move.middle.value.value (fun side => ((ends side).change move.middle.old).value)
      (fun side => congrArg (fun a => a.value.value) (move.signed side).symm)
    refine Eq.trans ?_ (congrArg (fun m => m.thenMap (render route).display.value) mapped).symm
    exact Map.equal_of_apply_eq fun _ => rfl

end Pre

section Diagrams

variable {J : SortCategory.{j,j}} (F : Functor J (spans (ends := ends))) (G : Functor J (lines (ends := ends)))

private abbrev target := G.comp (transport ends)

/-- A strict natural family of genuine maps of raw signed cylinders
into original lines, retaining the actual earlier transformation. -/
structure SignedDiagramMap where
  earlier : Transformation (F.comp (earlierSpan ends)) (G.comp (earlierLine ends))
  component : ∀ i, SignedCylinderMap (Z := F.obj i) (Y := G.obj i) (earlier.component i)
  natural : ∀ {i k} (f : J.Hom i k),
    (SignatureNativeVaryingSpanCylinder.arrow ends (F.map f)).total.value.thenMap (component k).display.value =
      (component i).display.value.thenMap (G.map f).native.value.value

/-- Render a strict family of varying span routes on their entire
literal signed cylinders. This works with arbitrary horizontal
arrows of both diagrams. -/
def renderDiagram (route : Transformation F (target G)) : SignedDiagramMap F G where
  earlier := ⟨fun i => (route.component i).middle.old,
    fun f => congrArg (fun m => m.middle.old) (route.natural f)⟩
  component i := render (route.component i)
  natural {i k} f :=
    (render_pre (F.map f) (route.component k)).symm.trans
      ((congrArg (fun a => (render a).display.value) (route.natural f)).trans
        (render_post (route.component i) (G.map f)))

/-- Reading at the generic clock reconstructs a strict natural
route on every original varying span of the horizontal diagram. -/
def readDiagram (map : SignedDiagramMap F G) : Transformation F (target G) where
  component i := readCylinder (map.component i)
  natural {i k} f := by
    let first := readCylinder (map.component i)
    let next := readCylinder (map.component k)
    apply render_injective
    · exact map.earlier.natural f
    · exact (render_pre (F.map f) next).trans
        ((congrArg ((SignatureNativeVaryingSpanCylinder.arrow ends (F.map f)).total.value).thenMap
          (render_read_value (map.component k))).trans
          ((map.natural f).trans
            (((congrArg (fun m => m.thenMap (G.map f).native.value.value) (render_read_value (map.component i))).symm).trans
              (render_post first (G.map f)).symm)))

theorem read_render_diagram (route : Transformation F (target G)) :
    readDiagram F G (renderDiagram F G route) = route :=
  transformation_ext fun i => read_render (route.component i)

private theorem signedMap_ext {i : J.Obj} {e : P.models.Hom (F.obj i).span.middle.old (G.obj i).old}
    {first next : SignedCylinderMap (Z := F.obj i) (Y := G.obj i) e}
    (same : first.display.value = next.display.value) : first = next := by
  cases first
  cases next
  cases FamilyMap.equal_of_value_eq (fun p => congrArg (fun m => m.apply p) same)
  rfl

private theorem diagram_ext {first next : SignedDiagramMap F G}
    (earlier : first.earlier = next.earlier) (contents : HEq first.component next.component) : first = next := by
  cases first
  cases next
  cases earlier
  cases contents
  rfl

theorem render_read_diagram (map : SignedDiagramMap F G) :
    renderDiagram F G (readDiagram F G map) = map := by
  let re := renderDiagram F G (readDiagram F G map)
  have earlier : re.earlier = map.earlier := transformation_ext fun i => readCylinder_earlier (map.component i)
  have same : re.component = map.component := funext fun i => signedMap_ext F G (render_read_value (map.component i))
  exact diagram_ext F G earlier (heq_of_eq same)

end Diagrams

end
end NatCubical.Glue.Sections.SignatureNativeSpanCylinderDiagramRoutes
