import CubicalSignatureNativeVaryingSpanLineSampling
import CubicalSignatureNativeVaryingTransportRoutes
import CubicalSignatureNativeVaryingSpanCylinder

namespace NatCubical.Glue.Sections.SignatureNativeSpanCylinderRoutes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingSpanLineSampling (sample sample_over sample_natural sample_signed sample_target)
open SignatureNativeVaryingTransportRoutes (Way Trajectory route route_reads route_read)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap readLine nameLine name_readLine)
open SignatureNativeCodeLineGeometry (read_nameLine)
open SignatureNativePrefixCylinders (cylinder)
open SignatureNativeCodeLineTransportSpans (clock clock_endpoint)
open SignatureNativeVaryingCodeLineSpans (clock_change)
open SignatureNativePathInputRule (Clock newestClock evaluateCube_generic)
open RelativeMapHomotopy (endPosition)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativeVaryingSpanCylinder (display endpointDisplay signedArrow)
open SignatureNativeSignedSpanCylinder (descend descend_signed descend_track track project_signed project_track)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (endpoint)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {Z : JointSpan ends} {Y : Model ends}

private abbrev old (Z : JointSpan ends) := Z.span.middle.old
private abbrev over := (display ends Z.span).data.project
private abbrev input (side : Bool) := (endpointDisplay ends Z.span side).data.project
private abbrev embed (side : Bool) := (signedArrow ends Z.span side).total.value
private abbrev leg (side : Bool) := (Z.span.leg side).value.value
private abbrev support := Z.span.middle.total
private abbrev cover (Z : JointSpan ends) := track (fun side => (Z.span.leg side).value.value)

/-- A map from the original double mapping cylinder to the receiving
    line with its strict prescribed signed equations. The source
    cylinder has its original raw display. -/
structure SignedCylinderMap (f : P.models.Hom (old Z) Y.old) where
  display : FamilyMap (over (Z := Z)) Y.native.projection ((cylinder S).change f)
  signs : ∀ side, (embed (Z := Z) side).thenMap display.value =
    ((ends side).change f).value.thenMap (Y.includeEnd side).value

private abbrev endProjection (Z : JointSpan ends) (side : Bool) := (endpointDisplay ends Z.span side).data.project

private theorem leg_base (side : Bool) :
    (leg (Z := Z) side).thenMap (endProjection Z side) = Z.span.middle.projection :=
  Map.equal_of_apply_eq fun p => ((Z.span.leg side).value.over p).trans
    ((congrArg (fun a => (S.change a).apply p.1) (Z.span.overId side)).trans
      (congrArg (fun m => m.apply p.1) (S.change_id Z.span.middle.old)))

theorem base_track {d : Nat} (p : (support (Z := Z)).At d) (t : Clock.{u}.At d) :
    (over (Z := Z)).apply ((cover Z).apply (p, t)) = (Z.span.middle.projection.apply p, t.down) :=
  congrArg (fun (m : Map (Product (support (Z := Z)) Clock.{u}) _) => m.apply (p, t))
    (project_track (leg (Z := Z)) Z.span.middle.projection (endProjection Z) (leg_base (Z := Z)))

section Render

variable (g : Way Z Y)

private def sampleTrack : Map (Product (support (Z := Z)) Clock.{u}) Y.native.total :=
  ⟨fun p => sample g p.1 p.2.down, fun p sub => sample_natural g p.1 p.2.down sub⟩

private abbrev sampleEnd (side : Bool) :=
  ((ends side).change g.middle.old).value.thenMap (Y.includeEnd side).value

private theorem sample_agrees (side : Bool) :
    (leg (Z := Z) side).thenMap (sampleEnd g side) =
      (SignatureNativeAttachmentCylinder.atClock (support (Z := Z)) side).thenMap (sampleTrack g) :=
  Map.equal_of_apply_eq fun p => (sample_signed g side p).symm

private abbrev rendering := descend (leg (Z := Z)) (sampleEnd g) (sampleTrack g) (sample_agrees g)

private theorem rendering_over :
    (rendering g).thenMap Y.native.projection = (over (Z := Z)).thenMap ((cylinder S).change g.middle.old) := by
  apply SignatureNativeSignedSpanCylinder.ext (leg (Z := Z))
  · intro side
    apply Map.equal_of_apply_eq
    intro d x
    have old := (Y.includeEnd side).over (((ends side).change g.middle.old).value.apply x)
    have arity := ((ends side).change g.middle.old).over x
    have named : (rendering g).apply ((embed (Z := Z) side).apply x) = (sampleEnd g side).apply x :=
      congrArg (fun m => m.apply x) (descend_signed (leg (Z := Z)) (sampleEnd g) (sampleTrack g) (sample_agrees g) side)
    exact (congrArg Y.native.projection.apply named).trans
      (old.trans ((congrArg (endpointMap (S.space Y.old) side).apply arity).trans
        ((congrArg ((cylinder S).change g.middle.old).apply ((signedArrow ends Z.span side).total.over x)).symm)))
  · exact Map.equal_of_apply_eq fun x => (sample_over g x.1 x.2.down).trans
      (congrArg ((cylinder S).change g.middle.old).apply (base_track x.1 x.2)).symm

/-- A full native span route evaluates on the entire cylinder,
    retaining both prescribed signed faces exactly. -/
def render : SignedCylinderMap (Z := Z) (Y := Y) g.middle.old :=
  ⟨⟨rendering g, fun p => congrArg (fun m => m.apply p) (rendering_over g)⟩,
    descend_signed _ _ _ _⟩

theorem render_track : (cover Z).thenMap (render g).display.value = sampleTrack g := rfl

end Render

section Read

variable {f : P.models.Hom (old Z) Y.old} (raw : SignedCylinderMap (Z := Z) (Y := Y) f)

private def intoTrack : Map (Cylinder (support (Z := Z))) (Product (support (Z := Z)) Clock.{u}) :=
  ⟨fun p => (p.1, ⟨p.2⟩), fun _ _ => rfl⟩

private abbrev onTrack := (intoTrack (Z := Z)).thenMap ((cover Z).thenMap raw.display.value)
private abbrev readTrack := readLine (onTrack raw)

private theorem read_over {d : Nat} (p : (support (Z := Z)).At d) :
    Y.native.projection.apply ((readTrack raw).value p) =
      (clock (S.space Y.old)).line ((S.change f).apply (Z.span.middle.projection.apply p)) := by
  let probe : (Product (support (Z := Z)) Clock.{u}).At (d+1) :=
    (Z.span.middle.total.restrict p CubeSub.weaken, ⟨newestClock d⟩)
  exact (raw.display.over ((cover Z).apply probe)).trans
    ((congrArg ((cylinder S).change f).apply (base_track probe.1 probe.2)).trans
      (Prod.ext ((congrArg (S.change f).apply (Z.span.middle.projection.natural p CubeSub.weaken).symm).trans
        ((S.change f).natural (Z.span.middle.projection.apply p) CubeSub.weaken).symm) rfl))

private theorem read_signed (side : Bool) {d : Nat} (p : (support (Z := Z)).At d) :
    (endpoint Y.native.total side).apply ((readTrack raw).value p) =
      (Y.includeEnd side).value.apply (((ends side).change f).value.apply ((leg (Z := Z) side).apply p)) := by
  have edge : (cover Z).apply (p, ⟨endPosition side⟩) =
      (embed (Z := Z) side).apply ((leg (Z := Z) side).apply p) :=
    congrArg (fun m => m.apply p) (SignatureNativeSignedSpanCylinder.track_signed (leg (Z := Z)) side)
  exact ((readTrack raw).end_at p side).trans
    ((congrArg raw.display.value.apply edge).trans
      (congrArg (fun m => m.apply ((leg (Z := Z) side).apply p)) (raw.signs side)))

/-- Read the generic clock of the actual raw cylinder and construct
    the strict varying span route on its original apex. -/
def readCylinder : Way Z Y :=
  route (f := f) {
    whole := ⟨(readTrack raw).value, (readTrack raw).natural⟩
    over := read_over raw
    signed := read_signed raw }

theorem readCylinder_earlier : (readCylinder raw).middle.old = f := rfl

private theorem readCylinder_trajectory {d : Nat} (p : (support (Z := Z)).At d) :
    (SignatureNativeLinePathSpans.trajectory (clock (S.space Y.old)) Y.native.family).apply
      ((readCylinder raw).middle.value.value.apply p) = (readTrack raw).value p :=
  route_reads _ p

theorem read_render (g : Way Z Y) : readCylinder (render g) = g := by
  apply SignatureNativeVaryingSignedSpanCategory.Move.ext ends
  refine SignatureNativePrefixUniverseModels.Arrow.ext rfl (Map.equal_of_apply_eq ?_)
  intro d p
  let read := SignatureNativeLinePathSpans.trajectory (clock (S.space Y.old)) Y.native.family
  apply SignatureNativeLinePathSpans.ext (clock (S.space Y.old)) Y.native.family ((g.middle.value.over p).symm)
  refine (readCylinder_trajectory (render g) p).trans ?_
  change sample g (Z.span.middle.total.restrict p CubeSub.weaken) (newestClock d) = read.apply (g.middle.value.value.apply p)
  have moved := ((g.middle.value.value.thenMap read).natural p CubeSub.weaken).symm
  exact (congrArg (fun line => SignatureNativePathInputRule.evaluateCube Y.native.total line (newestClock d)) moved).trans
    (evaluateCube_generic Y.native.total (read.apply (g.middle.value.value.apply p)))

theorem read_value_eq {g : P.models.Hom (old Z) Y.old}
    (other : SignedCylinderMap (Z := Z) (Y := Y) g) (same : f = g)
    (whole : raw.display.value = other.display.value) :
    readCylinder raw = readCylinder other := by
  cases same
  have mapEqual : raw.display = other.display :=
    FamilyMap.equal_of_value_eq fun x => congrArg (fun m => m.apply x) whole
  cases raw
  cases other
  cases mapEqual
  rfl

theorem render_read_value : (render (readCylinder raw)).display.value = raw.display.value := by
  apply SignatureNativeSignedSpanCylinder.ext (leg (Z := Z))
  · intro side
    exact ((render (readCylinder raw)).signs side).trans (raw.signs side).symm
  · apply Map.equal_of_apply_eq
    intro d p
    let chart := (p.1, p.2.down)
    change sample (readCylinder raw) p.1 p.2.down = raw.display.value.apply ((cover Z).apply p)
    have reads := congrArg (fun line => SignatureNativePathInputRule.evaluateCube Y.native.total line p.2.down)
      (readCylinder_trajectory raw p.1)
    exact reads.trans (congrArg (fun m => m.apply chart) (name_readLine (onTrack raw)))

end Read

/-- The old arrow and the actual map of raw cylinders determine the
    entire original trajectory route. -/
theorem render_injective {g h : Way Z Y} (same : g.middle.old = h.middle.old)
    (whole : (render g).display.value = (render h).display.value) : g = h :=
  (read_render g).symm.trans ((read_value_eq (render g) (render h) same whole).trans (read_render h))

/-- Evaluating a strict span route on the raw cylinder commutes with
    postcomposition by the actual signed line arrow. -/
theorem render_post {V : Model ends} (g : Way Z Y) (m : Arrow Y V) :
    (render ((SignatureNativeVaryingReedySpans.category ends).thenDo g ((transport ends).map m))).display.value =
      (render g).display.value.thenMap m.native.value.value := by
  apply SignatureNativeSignedSpanCylinder.ext (leg (Z := Z))
  · intro side
    apply Map.equal_of_apply_eq
    intro d p
    let n := ((ends side).change g.middle.old).value.apply p
    let next := render ((SignatureNativeVaryingReedySpans.category ends).thenDo g ((transport ends).map m))
    have readFirst := congrArg (fun m => m.apply p) (next.signs side)
    have readLast := congrArg (fun map => m.native.value.value.apply (map.apply p)) ((render g).signs side)
    have comp := congrArg (fun map => (V.includeEnd side).value.apply (map.apply p)) ((ends side).map_comp g.middle.old m.native.old)
    exact readFirst.trans (comp.trans ((congrArg (fun map => map.apply n) (m.atEnd side)).symm.trans readLast.symm))
  · exact Map.equal_of_apply_eq fun p => sample_target g m p.1 p.2.down

end
end NatCubical.Glue.Sections.SignatureNativeSpanCylinderRoutes
