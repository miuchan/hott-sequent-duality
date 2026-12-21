import CubicalSignatureNativeCheckedTorusFifthStrict
import CubicalSignatureNativeTorusCheckedHornNames
import CubicalSignatureNativeCheckedTorusShapeModels

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusWedgeAgreement

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive)
open SignatureNativeTorusCheckedFillers (data loop loop_end)
open SignatureNativeTorusJTransport (loopName)
open SignatureNativeTorusCheckedHornNames (wedgeMap selected selected_reads selected_over)
open SignatureNativeTorusHornAttachment (Names namedWedge axis)
open SignatureNativeCheckedTorusFreeModel (wedgeCube_first wedgeCube_second circleCube_clock circleCube_vertex)
open SignatureNativeRawTorusProduct (Wedge ClockSquare sharedPoint vertex clock)
open SignatureNativePathInputRule (Clock)
open SignatureNativeTorusSquareCubeChart (nameBlock nameBlock_mk)
open SignatureNativeUniverseCotensors (join)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativePrefixLoopAttachment (Loop maps_iff)
open SignatureNativeWedgeAttachmentMaps (readLoop wedgeName wedgeName_read readLoop_path_natural)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeCheckedLoopArrows (read_projects)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths applyPaths)
open SignatureNativeCodeLinePullbacks (nameLine)

universe u

noncomputable section

section Lexical

variable {host : Host.{u}} {scope : Scope.{u}} (r : PrefixRead host scope)

private abbrev E := (data r).total

/-- The wedge part of the actual checker-selected whole horn names. -/
def lexicalWedge : FamilyMap (snd Wedge.{u} scope.total) (data r).over (Map.identityMap _) where
  value := wedgeMap r
  over probe :=
    (congrArg (fun (name : Map (Product Wedge.{u} scope.total) (E r)) =>
      (data r).over.apply (name.apply probe)) (congrArg Names.onWedge (selected_reads r))).symm.trans
      (congrArg (fun map => map.apply (namedWedge.apply probe.1, probe.2)) (selected_over r))

/-- Restrict the checker-selected whole horn seed to the original
    wedge before reading either named loop. -/
theorem lexical_seed :
    (tensor namedWedge.{u} (Map.identityMap scope.total)).thenMap (selected r) = (lexicalWedge r).value :=
  congrArg Names.onWedge (selected_reads r)

private theorem lexical_point {d : Nat} (p : scope.total.At d) :
    (wedgeMap r).apply (sharedPoint.{u}.apply PUnit.unit, p) = (data r).point.apply p :=
  (congrArg (fun map => map.apply (vertex.apply PUnit.unit, genericCube d)) (wedgeCube_first r p)).trans
    ((congrArg (fun map => map.apply (PUnit.unit, genericCube d)) (circleCube_vertex r false p)).trans
      (nameMap_generic ((data r).point.apply p)))

private theorem lexical_axis (side : Bool) {d : Nat} (tick : Clock.{u}.At d) (p : scope.total.At d) :
    (wedgeMap r).apply ((axis side).apply tick, p) =
      (nameBlock (E r) (n := 1) (d := d) ((loop r side).line p)).apply (tick, genericCube d) := by
  cases side
  · exact (congrArg (fun map => map.apply (clock.apply tick, genericCube d)) (wedgeCube_first r p)).trans
      (congrArg (fun map => map.apply (tick, genericCube d)) (circleCube_clock r false p))
  · exact (congrArg (fun map => map.apply (clock.apply tick, genericCube d)) (wedgeCube_second r p)).trans
      (congrArg (fun map => map.apply (tick, genericCube d)) (circleCube_clock r true p))

private def lexicalLoop (side : Bool) : Loop (data r).over :=
  Loop.ofRelative (loop r side) (data r).point (Map.equal_of_apply_eq fun p => (data r).atPoint p) (loop_end r side)

theorem lexical_read_loop (side : Bool) :
    readLoop (lexicalWedge r) side = lexicalLoop r side := by
  apply Loop.ext
  · exact Map.equal_of_apply_eq fun p => lexical_point r p
  · apply Map.equal_of_apply_eq
    rintro d ⟨p, tick⟩
    induction tick using Quot.ind with
    | mk tick =>
      exact (lexical_axis r side ⟨Quot.mk _ tick⟩ p).trans
        ((nameBlock_mk (E r) (n := 1) (d := d) ((loop r side).line p) tick CubeSub.identity).trans
          (congrArg ((E r).restrict ((loop r side).line p))
            (funext (Fin.cases rfl (fun _ => rfl)))))

/-- The checked wedge reads each original stored loop as a complete
    path, including every exterior parameter. -/
theorem lexical_read_path (side : Bool) :
    (readLoop (lexicalWedge r) side).pathMap = loopName r side :=
  (congrArg Loop.pathMap (lexical_read_loop r side)).trans
    (Map.equal_of_apply_eq fun p => congrArg (fun line => line.line p)
      (Loop.asRelative_ofRelative (loop r side) (data r).point
        (Map.equal_of_apply_eq fun p => (data r).atPoint p) (loop_end r side)))

end Lexical

section WedgeComparison

variable {A E : Context.{u}} {overE : Map E A}

private theorem name_congr {a b a' b' : Loop overE} (left : a = a') (right : b = b')
    (point : a.point = b.point) (point' : a'.point = b'.point) :
    wedgeName a b point = wedgeName a' b' point' := by
  cases left
  cases right
  rfl

/-- A wedge name is determined by the two complete attached loops. -/
theorem wedge_path_ext {first next : FamilyMap (snd Wedge.{u} A) overE (Map.identityMap A)}
    (same : ∀ side, (readLoop first side).pathMap = (readLoop next side).pathMap) : first = next := by
  have loops (side : Bool) : readLoop first side = readLoop next side := by
    have images := (maps_iff (Map.identityMap A) (Map.identityMap E) (readLoop first side) (readLoop next side)).mpr
      (same side)
    have agrees : (readLoop first side).name = (readLoop next side).name :=
      FamilyMap.equal_of_value_eq fun p => congrArg (fun map => map.apply p) images
    exact (Loop.read_name (readLoop first side)).symm.trans
      ((congrArg Loop.read agrees).trans (Loop.read_name (readLoop next side)))
  have rename := name_congr (loops false) (loops true)
    (SignatureNativeWedgeAttachmentMaps.readLoop_point first false true)
    (SignatureNativeWedgeAttachmentMaps.readLoop_point next false true)
  exact (wedgeName_read first).symm.trans (rename.trans (wedgeName_read next))

end WedgeComparison

namespace Native

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader chosen_family)
open SignatureNativeCheckedTorusFifthCoherentTransport (nativeBoundary family_exact)
open SignatureNativeCheckedTorusSynchronization (native_sync)
open SignatureNativeCheckedTorusFifthStrict.Native (checked)
open SignatureNativeCheckedTorusLoops (display)
open SignatureNativeCheckedTorusWedge (attached read readFunctor read_loop)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeCheckedTorusShapeModels (shapeModels geometricBoundary forgetPrefix forget_reads)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusWedgeEquivalences (globularWedge)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (converts : Reflexive host)

private def retagWedge {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G)
    (name : FamilyMap (snd Wedge.{u} A) F.family.projection (Map.identityMap A)) :
    FamilyMap (snd Wedge.{u} A) G.family.projection (Map.identityMap A) where
  value := name.value.thenMap (readSame same.symm)
  over p := (congrArg (fun move => move.apply (name.value.apply p)) (read_projects same.symm)).trans (name.over p)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

private abbrev decoder (X : (installed site host converts).models.Obj) := (checked site host converts X).reader
private abbrev chart (X : (installed site host converts).models.Obj) := actualChart site host converts X
private abbrev alignment (X : (installed site host converts).models.Obj) :=
  family_exact (nativeBoundary site host converts X) (checkedReader site host converts)
    (chart site host converts X) (chosen_family site host converts X)

variable (X : (installed site host converts).models.Obj)

/-- Transport the actual rechecked lexical wedge name to the chosen
    native display, preserving its original parameter projection. -/
def transportedName :
    FamilyMap (snd Wedge.{u} (site.input.space (display site host converts X).old))
      (display site host converts X).projection (Map.identityMap _) :=
  retagWedge (alignment site host converts X) (lexicalWedge (decoder site host converts X))

private theorem transported_loop (side : Bool) :
    (readLoop (transportedName site host converts X) side).pathMap =
      (nativeBoundary site host converts X).loop side := by
  let source := lexicalWedge (decoder site host converts X)
  let target := transportedName site host converts X
  let into := readSame (alignment site host converts X).symm
  exact (readLoop_path_natural (Map.identityMap _) into source target side rfl).symm.trans
    ((congrArg (fun name => name.thenMap (applyPaths into)) (lexical_read_path (decoder site host converts X) side)).trans
      ((native_sync site host converts X).loops side))

private theorem native_read_loop (side : Bool) :
    (readLoop (read site host converts X).name side).pathMap =
      (nativeBoundary site host converts X).loop side := by
  cases side
  · exact congrArg Loop.pathMap (read_loop site host converts X false)
  · exact congrArg Loop.pathMap (read_loop site host converts X true)

/-- The literal native wedge and the checked lexical wedge have the
    same whole name in the chosen display at every generalized probe. -/
theorem native_name :
    transportedName site host converts X = (read site host converts X).name :=
  wedge_path_ext fun side => (transported_loop site host converts X side).trans (native_read_loop site host converts X side).symm


theorem native_seed :
    ((tensor namedWedge.{u} (Map.identityMap _)).thenMap (selected (decoder site host converts X))).thenMap
      (readSame (alignment site host converts X).symm) = (read site host converts X).name.value :=
  (congrArg (fun name => name.thenMap (readSame (alignment site host converts X).symm))
    (lexical_seed (decoder site host converts X))).trans
    (congrArg FamilyMap.value (native_name site host converts X))

def nativeWedge : Model (attached site) where
  display := display site host converts X
  name := transportedName site host converts X

theorem native_wedge : nativeWedge site host converts X = (readFunctor site host converts).obj X :=
  congrArg (Model.mk (display site host converts X)) (native_name site host converts X)

variable (Y : (shapeModels site Globular.{u}).Obj)

private abbrev recovered := (forgetPrefix site host converts globularWedge).obj Y

/-- A recorded model of the literal globular shape has exactly the
    original checked wedge of its recovered native prefix. Equality
    of these displayed models retains both the chosen display and
    the whole wedge-first name. -/
theorem recorded_wedge :
    nativeWedge site host converts (recovered site host converts Y) =
      (geometricBoundary site globularWedge).obj Y :=
  (native_wedge site host converts (recovered site host converts Y)).trans
    (congrArg (fun (read : Functor (shapeModels site Globular.{u}) _) => read.obj Y)
      (forget_reads site host converts globularWedge))

end Native

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusWedgeAgreement
