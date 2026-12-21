import CubicalSignatureNativeRawTorusProduct
import CubicalSignatureNativeCheckedTorusMappingSpaces
import CubicalSignatureNativeGuardedCornerChange
import CubicalSignatureNativePrefixAttachmentTestMaps
import CubicalSignatureNativePrefixAttachmentHomotopyPullback
import CubicalSignatureNativeVariableBaseAttachmentLifting

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusFreeModel

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data loop loop_end)
open SignatureNativePointedChoiceFilling (Cube maps restrict)
open SignatureNativeGuardedCellFilling (inclusion)
open SignatureNativeGuardedCellCorners (onePoint precompose Goal)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (clockGuard_iff)
open SignatureNativeTorusSquareCubeChart (nameBlock nameBlock_restrict liftExterior_zero liftExterior_succ)
open SignatureNativeUniverseCotensors (join)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)


private abbrev total := (data reader).total

private def pointCube {d : Nat} (parameter : scope.total.At d) : Cube onePoint.{u+1} (total reader) d where
  apply point := (nameMap ((data reader).point.apply parameter)).apply point.2
  natural point sub := (nameMap ((data reader).point.apply parameter)).natural point.2 sub

private abbrev loopCube {d : Nat} (order : Bool) (parameter : scope.total.At d) : Cube Clock.{u} (total reader) d :=
  nameBlock (total reader) (n := 1) (d := d) ((loop reader order).line parameter)

private theorem pointCube_natural {d e : Nat} (parameter : scope.total.At d) (sub : CubeSub d e) :
    restrict (pointCube reader parameter) sub = pointCube reader (scope.total.restrict parameter sub) := by
  apply Map.equal_of_apply_eq
  rintro probe ⟨_, outside⟩
  induction outside using Quot.inductionOn with
  | _ outside =>
    exact ((total reader).compose ((data reader).point.apply parameter) sub outside).symm.trans
      (congrArg (fun value => (total reader).restrict value outside) ((data reader).point.natural parameter sub))

private theorem loopCube_natural {d e : Nat} (order : Bool) (parameter : scope.total.At d) (sub : CubeSub d e) :
    restrict (loopCube reader order parameter) sub = loopCube reader order (scope.total.restrict parameter sub) := by
  have named := nameBlock_restrict (total reader) (n := 1) (d := d) ((loop reader order).line parameter) sub
  rw [liftExterior_succ, liftExterior_zero] at named
  exact named.trans (congrArg (nameBlock (total reader) (n := 1) (d := e)) ((loop reader order).natural parameter sub))

private theorem loopAtPoint {d : Nat} (order side : Bool) (parameter : scope.total.At d) :
    (total reader).restrict ((loop reader order).line parameter) (CubeSub.close side) = (data reader).point.apply parameter :=
  congrArg (fun map => map.apply parameter) (loop_end reader order side)

private theorem axisFits {d : Nat} (order : Bool) (parameter : scope.total.At d) :
    (precompose SignatureNativeRawTorusProduct.toVertex (total reader)).apply (pointCube reader parameter) =
      (precompose (inclusion clockGuard) (total reader)).apply (loopCube reader order parameter) := by
  apply Map.equal_of_apply_eq
  intro e point
  obtain ⟨side, seen⟩ := (clockGuard_iff.{u} point.1.val.down).mp point.1.property
  have signed : point.1.val = SignatureNativeRawTorusProduct.signed side := congrArg ULift.up seen
  rcases point with ⟨site, outside⟩
  induction outside using Quot.inductionOn with
  | _ outside =>
    have actual : (loopCube reader order parameter).apply (site.val, Quot.mk _ outside) =
        (total reader).restrict ((data reader).point.apply parameter) outside := by
      have same : join (n := d) ((CubeSub.close side : CubeSub 1 0).thenDo (fun _ => .bottom : CubeSub 0 e)) outside =
          (CubeSub.close side : CubeSub (d+1) d).thenDo outside := by
        funext axis
        exact Fin.cases (by cases side <;> rfl) (fun _ => rfl) axis
      have signedName : SignatureNativeRawTorusProduct.signed.{u} (d := e) side =
          ⟨Quot.mk _ ((CubeSub.close side : CubeSub 1 0).thenDo (fun _ => .bottom : CubeSub 0 e))⟩ := by
        cases side <;> exact congrArg ULift.up (congrArg (Quot.mk _) (funext (Fin.cases rfl (fun bad => bad.elim0))))
      rw [show site.val = SignatureNativeRawTorusProduct.signed side from signed, signedName]
      change (total reader).restrict ((loop reader order).line parameter) _ = _
      rw [same, ← (total reader).compose, loopAtPoint]
    exact actual.symm

def circleCube {d : Nat} (order : Bool) (parameter : scope.total.At d) : Cube SignatureNativeRawTorusProduct.Circle.{u} (total reader) d :=
  SignatureNativeRawTorusProduct.circleDescend (pointCube reader parameter) (loopCube reader order parameter) (axisFits reader order parameter)

theorem circleCube_vertex {d : Nat} (order : Bool) (parameter : scope.total.At d) :
    (precompose SignatureNativeRawTorusProduct.vertex (total reader)).apply (circleCube reader order parameter) = pointCube reader parameter :=
  SignatureNativeAttachmentMappingFamilies.joinCube_seed _ _ _ _ (axisFits reader order parameter)

theorem circleCube_clock {d : Nat} (order : Bool) (parameter : scope.total.At d) :
    (precompose SignatureNativeRawTorusProduct.clock (total reader)).apply (circleCube reader order parameter) = loopCube reader order parameter :=
  SignatureNativeAttachmentMappingFamilies.joinCube_cell _ _ _ _ (axisFits reader order parameter)

private theorem circleCube_natural {d e : Nat} (order : Bool) (parameter : scope.total.At d) (sub : CubeSub d e) :
    restrict (circleCube reader order parameter) sub = circleCube reader order (scope.total.restrict parameter sub) :=
  SignatureNativeAttachmentMappingFamilies.joinCube_ext (inclusion clockGuard) SignatureNativeRawTorusProduct.toVertex
    ((congrArg (fun cube => restrict cube sub) (circleCube_vertex reader order parameter)).trans
      ((pointCube_natural reader parameter sub).trans (circleCube_vertex reader order (scope.total.restrict parameter sub)).symm))
    ((congrArg (fun cube => restrict cube sub) (circleCube_clock reader order parameter)).trans
      ((loopCube_natural reader order parameter sub).trans (circleCube_clock reader order (scope.total.restrict parameter sub)).symm))

private theorem wedgeFits {d : Nat} (parameter : scope.total.At d) :
    (precompose SignatureNativeRawTorusProduct.vertex (total reader)).apply (circleCube reader false parameter) =
      (precompose SignatureNativeRawTorusProduct.vertex (total reader)).apply (circleCube reader true parameter) :=
  (circleCube_vertex reader false parameter).trans (circleCube_vertex reader true parameter).symm

def wedgeCube {d : Nat} (parameter : scope.total.At d) : Cube SignatureNativeRawTorusProduct.Wedge.{u} (total reader) d :=
  SignatureNativeRawTorusProduct.wedgeCube (circleCube reader false parameter) (circleCube reader true parameter) (wedgeFits reader parameter)

theorem wedgeCube_first {d : Nat} (parameter : scope.total.At d) :
    (precompose SignatureNativeRawTorusProduct.firstAxis (total reader)).apply (wedgeCube reader parameter) = circleCube reader false parameter :=
  SignatureNativeRawTorusProduct.wedgeCube_first _ _ (wedgeFits reader parameter)

theorem wedgeCube_second {d : Nat} (parameter : scope.total.At d) :
    (precompose SignatureNativeRawTorusProduct.secondAxis (total reader)).apply (wedgeCube reader parameter) = circleCube reader true parameter :=
  SignatureNativeRawTorusProduct.wedgeCube_second _ _ (wedgeFits reader parameter)

def wedgeRequest : Map scope.total (maps SignatureNativeRawTorusProduct.Wedge.{u} (total reader)) where
  apply := wedgeCube reader
  natural parameter sub := SignatureNativeRawTorusProduct.wedgeCube_ext
    ((congrArg (fun cube => restrict cube sub) (wedgeCube_first reader parameter)).trans
      ((circleCube_natural reader false parameter sub).trans (wedgeCube_first reader (scope.total.restrict parameter sub)).symm))
    ((congrArg (fun cube => restrict cube sub) (wedgeCube_second reader parameter)).trans
      ((circleCube_natural reader true parameter sub).trans (wedgeCube_second reader (scope.total.restrict parameter sub)).symm))

open SignatureNativeRawTorusProduct (Boundary squareBoundary boundaryToWedge kFace jFace signed_onFace
  geometricSquare squareGuardIso squareGuardIso_inclusion geometricSquare_k geometricSquare_j firstAxis secondAxis clock clock_end)
open SignatureNativeGuardedCornerChange (Change)
open SignatureNativeTorusCells.SquareBoundaryChart (face guardCube_k guardCube_j)
open SignatureNativeTorusCells.SquareMappingSpans (BoundaryFamily)

private def chart : Change squareBoundary.{u} face.{u} :=
  ⟨geometricSquare, squareGuardIso, squareGuardIso_inclusion⟩

private def rawK (side : Bool) : Map Clock.{u} Boundary.{u} where
  apply point := ⟨(kFace side).apply point, .inr (signed_onFace.{u} side)⟩
  natural point sub := Subtype.ext ((kFace side).natural point sub)

private def rawJ (side : Bool) : Map Clock.{u} Boundary.{u} where
  apply point := ⟨(jFace side).apply point, .inl (signed_onFace.{u} side)⟩
  natural point sub := Subtype.ext ((jFace side).natural point sub)

private theorem oldK (side : Bool) : (rawK side).thenMap boundaryToWedge = clock.thenMap firstAxis :=
  Map.equal_of_apply_eq fun _ => Subtype.ext (Prod.ext rfl (clock_end side))

private theorem oldJ (side : Bool) : (rawJ side).thenMap boundaryToWedge = clock.thenMap secondAxis :=
  Map.equal_of_apply_eq fun _ => Subtype.ext (Prod.ext (clock_end side) rfl)

private theorem chartK {d : Nat} (site : CubeSub 1 d) (side : Bool) :
    (squareGuardIso.forward.apply ((rawK.{u} side).apply ⟨Quot.mk _ site⟩)).val =
      ⟨Quot.mk _ ((CubeSub.close side : CubeSub 2 1).thenDo site)⟩ :=
  (congrArg (fun map => map.apply ((rawK side).apply ⟨Quot.mk _ site⟩)) squareGuardIso_inclusion).trans
    (congrArg (fun map => map.apply ⟨Quot.mk _ site⟩) (geometricSquare_k side))

private theorem chartJ {d : Nat} (site : CubeSub 1 d) (side : Bool) :
    (squareGuardIso.forward.apply ((rawJ.{u} side).apply ⟨Quot.mk _ site⟩)).val =
      ⟨Quot.mk _ ((SquareAxes.closeJ 0 side).thenDo site)⟩ :=
  (congrArg (fun map => map.apply ((rawJ side).apply ⟨Quot.mk _ site⟩)) squareGuardIso_inclusion).trans
    (congrArg (fun map => map.apply ⟨Quot.mk _ site⟩) (geometricSquare_j side))

private def requestGoal : Map scope.total (Goal squareBoundary.{u} (data reader).over) :=
  (SignatureNativeCheckedTorusMappingSpaces.original reader).request.thenMap
    (SignatureNativeGuardedCornerChange.goal chart (data reader).over)

private theorem fitsOnK {d e : Nat} (parameter : scope.total.At d) (side : Bool)
    (site : CubeSub 1 e) (outside : CubeSub d e) :
    (wedgeCube reader parameter).apply (boundaryToWedge.apply ((rawK side).apply ⟨Quot.mk _ site⟩), Quot.mk _ outside) =
      ((requestGoal reader).apply parameter).val.2.apply ((rawK side).apply ⟨Quot.mk _ site⟩, Quot.mk _ outside) := by
  have name := chartK.{u} site side
  have active : (face.{u}).Holds ⟨Quot.mk _ ((CubeSub.close side : CubeSub 2 1).thenDo site)⟩ :=
    name ▸ (squareGuardIso.{u}.forward.apply ((rawK.{u} side).apply ⟨Quot.mk _ site⟩)).property
  let mould := (SignatureNativeCheckedTorusMappingSpaces.original reader).chart parameter
  have compiled : ((requestGoal reader).apply parameter).val.2.apply ((rawK side).apply ⟨Quot.mk _ site⟩, Quot.mk _ outside) =
      (total reader).restrict ((loop reader false).line parameter) (join (n := d) site outside) :=
    (congrArg (fun shape => (SignatureNativeTorusCells.SquareBoundaryChart.guardCube mould).apply (shape, Quot.mk _ outside)) (Subtype.ext name)).trans
      (guardCube_k mould side site outside active)
  exact (congrArg (fun map => (wedgeCube reader parameter).apply (map.apply ⟨Quot.mk _ site⟩, Quot.mk _ outside)) (oldK side)).trans
    ((congrArg (fun cube => cube.apply (clock.apply ⟨Quot.mk _ site⟩, Quot.mk _ outside)) (wedgeCube_first reader parameter)).trans
      ((congrArg (fun cube => cube.apply (⟨Quot.mk _ site⟩, Quot.mk _ outside)) (circleCube_clock reader false parameter)).trans compiled.symm))

private theorem fitsOnJ {d e : Nat} (parameter : scope.total.At d) (side : Bool)
    (site : CubeSub 1 e) (outside : CubeSub d e) :
    (wedgeCube reader parameter).apply (boundaryToWedge.apply ((rawJ side).apply ⟨Quot.mk _ site⟩), Quot.mk _ outside) =
      ((requestGoal reader).apply parameter).val.2.apply ((rawJ side).apply ⟨Quot.mk _ site⟩, Quot.mk _ outside) := by
  have name := chartJ.{u} site side
  have active : (face.{u}).Holds ⟨Quot.mk _ ((SquareAxes.closeJ 0 side).thenDo site)⟩ :=
    name ▸ (squareGuardIso.{u}.forward.apply ((rawJ.{u} side).apply ⟨Quot.mk _ site⟩)).property
  let mould := (SignatureNativeCheckedTorusMappingSpaces.original reader).chart parameter
  have compiled : ((requestGoal reader).apply parameter).val.2.apply ((rawJ side).apply ⟨Quot.mk _ site⟩, Quot.mk _ outside) =
      (total reader).restrict ((loop reader true).line parameter) (join (n := d) site outside) :=
    (congrArg (fun shape => (SignatureNativeTorusCells.SquareBoundaryChart.guardCube mould).apply (shape, Quot.mk _ outside)) (Subtype.ext name)).trans
      (guardCube_j mould side site outside active)
  exact (congrArg (fun map => (wedgeCube reader parameter).apply (map.apply ⟨Quot.mk _ site⟩, Quot.mk _ outside)) (oldJ side)).trans
    ((congrArg (fun cube => cube.apply (clock.apply ⟨Quot.mk _ site⟩, Quot.mk _ outside)) (wedgeCube_second reader parameter)).trans
      ((congrArg (fun cube => cube.apply (⟨Quot.mk _ site⟩, Quot.mk _ outside)) (circleCube_clock reader true parameter)).trans compiled.symm))

/-- The two raw loops at every parameter satisfy exactly the original
    checked boundary, in the strict chart of the raw square. -/
def request : SignatureNativeAttachmentMappingFamilies.Request squareBoundary boundaryToWedge (data reader).over scope.total where
  old := wedgeRequest reader
  new := requestGoal reader
  fits := by
    apply Map.equal_of_apply_eq
    intro d parameter
    apply Map.equal_of_apply_eq
    rintro e ⟨site, outside⟩
    change (wedgeCube reader parameter).apply (boundaryToWedge.apply site, outside) =
      ((requestGoal reader).apply parameter).val.2.apply (site, outside)
    induction outside using Quot.inductionOn with
    | _ outside =>
      rcases site.property with left | right
      · obtain ⟨side, seen⟩ := (clockGuard_iff.{u} site.val.1.down).mp left
        have exactSite : site = (rawJ side).apply site.val.2 := Subtype.ext (Prod.ext (congrArg ULift.up seen) rfl)
        let x := site.val.2.down
        have reads : site.val.2 = ⟨x⟩ := rfl
        rw [reads] at exactSite
        rw [exactSite]
        induction x using Quot.inductionOn with
        | _ x => exact fitsOnJ reader parameter side x outside
      · obtain ⟨side, seen⟩ := (clockGuard_iff.{u} site.val.2.down).mp right
        have exactSite : site = (rawK side).apply site.val.1 := Subtype.ext (Prod.ext rfl (congrArg ULift.up seen))
        let x := site.val.1.down
        have reads : site.val.1 = ⟨x⟩ := rfl
        rw [reads] at exactSite
        rw [exactSite]
        induction x using Quot.inductionOn with
        | _ x => exact fitsOnK reader parameter side x outside

/-- Whole relative maps out of the literal raw torus, at all exterior
    parameters of the original written point and loop prefix. -/
abbrev RawMaps := SignatureNativeAttachmentMappingFamilies.Extensions squareBoundary boundaryToWedge (data reader).over (request reader)

def rawIso : Iso (SignatureNativeCheckedTorusMappingSpaces.original reader).Witnesses (RawMaps reader) where
  forward := (SignatureNativeGuardedCornerChange.fibreIso chart (data reader).over (SignatureNativeCheckedTorusMappingSpaces.original reader).request).forward.thenMap
    (SignatureNativeAttachmentMappingFamilies.iso squareBoundary boundaryToWedge (data reader).over (request reader)).backward
  backward := (SignatureNativeAttachmentMappingFamilies.iso squareBoundary boundaryToWedge (data reader).over (request reader)).forward.thenMap
    (SignatureNativeGuardedCornerChange.fibreIso chart (data reader).over (SignatureNativeCheckedTorusMappingSpaces.original reader).request).backward
  backward_forward parameter := by
    let first := SignatureNativeGuardedCornerChange.fibreIso chart (data reader).over (SignatureNativeCheckedTorusMappingSpaces.original reader).request
    let next := SignatureNativeAttachmentMappingFamilies.iso squareBoundary boundaryToWedge (data reader).over (request reader)
    exact (congrArg first.backward.apply (next.forward_backward (first.forward.apply parameter))).trans
      (first.backward_forward parameter)
  forward_backward parameter := by
    let first := SignatureNativeGuardedCornerChange.fibreIso chart (data reader).over (SignatureNativeCheckedTorusMappingSpaces.original reader).request
    let next := SignatureNativeAttachmentMappingFamilies.iso squareBoundary boundaryToWedge (data reader).over (request reader)
    exact (congrArg next.backward.apply (first.forward_backward (next.forward.apply parameter))).trans
      (next.backward_forward parameter)

private def baseCube (shape : Context.{u}) {d : Nat} (parameter : scope.total.At d) : Cube shape scope.total d where
  apply point := (nameMap parameter).apply point.2
  natural point sub := (nameMap parameter).natural point.2 sub

private theorem pointCube_over {d : Nat} (parameter : scope.total.At d) :
    (pointCube reader parameter).thenMap (data reader).over = baseCube onePoint parameter := by
  apply Map.equal_of_apply_eq
  rintro e ⟨_, outside⟩
  induction outside using Quot.inductionOn with
  | _ outside => exact (((data reader).over.natural ((data reader).point.apply parameter) outside).symm.trans
      (congrArg (fun point => scope.total.restrict point outside) ((data reader).atPoint parameter)))

private theorem loopCube_over {d : Nat} (order : Bool) (parameter : scope.total.At d) :
    (loopCube reader order parameter).thenMap (data reader).over = baseCube Clock parameter := by
  apply Map.equal_of_apply_eq
  rintro e ⟨⟨clock⟩, outside⟩
  induction clock using Quot.inductionOn with
  | _ clock =>
    induction outside using Quot.inductionOn with
    | _ outside =>
      change (data reader).over.apply ((total reader).restrict ((loop reader order).line parameter) (join (n := d) clock outside)) =
        scope.total.restrict parameter outside
      rw [← (data reader).over.natural, (loop reader order).lineAt, scope.total.compose]
      exact congrArg (scope.total.restrict parameter) (SignatureNativeUniverseCotensors.clocks_join clock outside)

private theorem circleCube_over {d : Nat} (order : Bool) (parameter : scope.total.At d) :
    (circleCube reader order parameter).thenMap (data reader).over = baseCube SignatureNativeRawTorusProduct.Circle parameter :=
  SignatureNativeAttachmentMappingFamilies.joinCube_ext (inclusion clockGuard) SignatureNativeRawTorusProduct.toVertex
    ((congrArg (fun cube => cube.thenMap (data reader).over) (circleCube_vertex reader order parameter)).trans
      (pointCube_over reader parameter))
    ((congrArg (fun cube => cube.thenMap (data reader).over) (circleCube_clock reader order parameter)).trans
      (loopCube_over reader order parameter))

theorem wedgeCube_over {d : Nat} (parameter : scope.total.At d) :
    (wedgeCube reader parameter).thenMap (data reader).over = baseCube SignatureNativeRawTorusProduct.Wedge parameter :=
  SignatureNativeRawTorusProduct.wedgeCube_ext
    ((congrArg (fun cube => cube.thenMap (data reader).over) (wedgeCube_first reader parameter)).trans
      (circleCube_over reader false parameter))
    ((congrArg (fun cube => cube.thenMap (data reader).over) (wedgeCube_second reader parameter)).trans
      (circleCube_over reader true parameter))

private theorem rawMaps_over {d : Nat} (map : (RawMaps reader).At d) :
    map.val.2.thenMap (data reader).over = baseCube SignatureNativeRawTorusProduct.Torus map.val.1 := by
  have onWedge : (precompose SignatureNativeRawTorusProduct.wedge (total reader)).apply map.val.2 = wedgeCube reader map.val.1 :=
    congrArg Prod.fst map.property
  exact SignatureNativeAttachmentMappingFamilies.joinCube_ext
    SignatureNativeRawTorusProduct.boundaryInclusion boundaryToWedge
    ((congrArg (fun cube => cube.thenMap (data reader).over) onWedge).trans (wedgeCube_over reader map.val.1))
    (congrArg Prod.snd map.property)

open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixDerivedArityReplacement (Factor Model)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion contraction_weak)
open SignatureNativePrefixAttachmentHomotopyPullback (toPoint)

abbrev rawProjection := toPoint SignatureNativeRawTorusProduct.Torus.{u}

/-- Choose a test-fibrant replacement of the actual raw cell object. Its
    unit retains the original generators by their strict composites. -/
def fibrantTorus {test : Tests.{u}} (model : Model test) : Factor test rawProjection.{u} :=
  Classical.choice (model.factor rawProjection)

variable {test : Tests.{u}} (replacement : Factor test rawProjection.{u})

private def replaceRequest : Map (RawMaps reader)
    (SignatureNativeVariableBaseAttachmentLifting.Requests replacement.unit (data reader).over) where
  apply map := ⟨(baseCube replacement.middle map.val.1, map.val.2), rawMaps_over reader map⟩
  natural map sub := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    apply Map.equal_of_apply_eq
    rintro _ ⟨_, outside⟩
    induction outside using Quot.inductionOn with
    | _ outside => exact (scope.total.compose map.val.1 sub outside).symm

/-- A map from the fibrant torus still reads as a full actual relative
    map from the raw torus, with the named prefix and result base fixed. -/
abbrev ReplacementMaps :=
  (SignatureNativeVariableBaseAttachmentLifting.corner replacement.unit (data reader).over).pullback
    (replaceRequest reader replacement)

abbrev restrictReplacement : Map (ReplacementMaps reader replacement) (RawMaps reader) :=
  (SignatureNativeVariableBaseAttachmentLifting.corner replacement.unit (data reader).over).pullbackProjection
    (replaceRequest reader replacement)

def replacement_contract (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (fibrant : test.relative (data reader).over) :
    PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators.ContractedFibres
      (restrictReplacement reader replacement) :=
  SignatureNativeVariableBaseAttachmentLifting.contract replacement.unit (data reader).over lifting cartesian
    replacement.mono replacement.weak fibrant (replaceRequest reader replacement)

theorem replacement_weak (laws : Laws test) (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (fibrant : test.relative (data reader).over) : test.weak (restrictReplacement reader replacement) :=
  contraction_weak laws _ (replacement_contract reader replacement lifting cartesian fibrant)

/-- The full relative mapping space from the test-fibrant free cell model
    compares to the witnesses of the actual checked globular relation. -/
theorem free_comparison (laws : Laws test) (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (fibrant : test.relative (data reader).over) :
    test.weak (restrictReplacement reader replacement) ∧ test.weak (rawIso reader).backward ∧
    (test.weak (SignatureNativeCheckedTorusMappingSpaces.collapse reader).start ∧
      test.weak (SignatureNativeCheckedTorusMappingSpaces.collapse reader).finish) ∧
    (test.weak (SignatureNativeCheckedTorusMappingSpaces.rotate reader).start ∧
      test.weak (SignatureNativeCheckedTorusMappingSpaces.rotate reader).finish) := by
  let chart := rawIso reader
  have undo : chart.backward.thenMap chart.forward = Map.identityMap _ := Map.equal_of_apply_eq chart.forward_backward
  have redo : chart.forward.thenMap chart.backward = Map.identityMap _ := Map.equal_of_apply_eq chart.backward_forward
  exact ⟨replacement_weak reader replacement laws lifting cartesian fibrant,
    laws.inverseWeak chart.backward chart.forward (undo.symm ▸ laws.identity _) (redo.symm ▸ laws.identity _),
    SignatureNativeCheckedTorusMappingSpaces.full_comparison reader laws⟩

section Generators

open SignatureNativeRawTorusProduct (Torus torusVertex firstLoop secondLoop square squareGenerator loopGenerator
  liftedCubeMap square_k square_j geometricSquare)
open SignatureNativeTorusCells (Loops Cell Relation)

private theorem generator_face (sub : CubeSub 2 1)
    (leg : Map Clock.{u} SignatureNativeRawTorusProduct.ClockSquare.{u})
    (names : leg.thenMap geometricSquare.forward = liftedCubeMap sub) :
    SignatureNativeRawTorusProduct.ClockSquare.restrict squareGenerator sub = leg.apply loopGenerator := by
  have named : ((representable 2).restrict (genericCube 2) sub) = (cubeMap sub).apply (genericCube 1) := by
    change Quot.mk _ ((CubeSub.identity : CubeSub 2 2).thenDo sub) = Quot.mk _ (sub.thenDo CubeSub.identity)
    rw [cube_left_identity, cube_right_identity]
  have nameRead := (congrArg (fun map => map.apply loopGenerator) names).trans (congrArg ULift.up named.symm)
  exact (geometricSquare.backward.natural ⟨genericCube 2⟩ sub).trans
    ((congrArg geometricSquare.backward.apply nameRead.symm).trans (geometricSquare.backward_forward (leg.apply loopGenerator)))

private theorem clock_endpoint (sign : Bool) : Clock.{u}.restrict loopGenerator (CubeSub.close sign) =
    SignatureNativeRawTorusProduct.signed sign := by
  change ULift.up (Quot.mk _ ((CubeSub.identity : CubeSub 1 1).thenDo (CubeSub.close sign))) = _
  rw [cube_left_identity]
  cases sign <;> exact congrArg ULift.up (congrArg (Quot.mk _) (funext (Fin.cases rfl (fun bad => bad.elim0))))

private theorem raw_first_end (sign : Bool) : Torus.{u}.restrict (firstLoop.apply loopGenerator) (CubeSub.close sign) =
    torusVertex.apply PUnit.unit :=
  (firstLoop.natural loopGenerator (CubeSub.close sign)).trans
    ((congrArg firstLoop.apply (clock_endpoint sign)).trans (congrArg
      (fun point => SignatureNativeRawTorusProduct.wedge.apply (firstAxis.apply point)) (clock_end sign)))

private theorem raw_second_end (sign : Bool) : Torus.{u}.restrict (secondLoop.apply loopGenerator) (CubeSub.close sign) =
    torusVertex.apply PUnit.unit :=
  (secondLoop.natural loopGenerator (CubeSub.close sign)).trans
    ((congrArg secondLoop.apply (clock_endpoint sign)).trans (congrArg
      (fun point => SignatureNativeRawTorusProduct.wedge.apply (secondAxis.apply point)) (clock_end sign)))

private theorem raw_k (sign : Bool) : Torus.{u}.restrict (square.apply squareGenerator) (CubeSub.close sign) =
    firstLoop.apply loopGenerator :=
  (square.natural squareGenerator (CubeSub.close sign)).trans
    ((congrArg square.apply (generator_face (CubeSub.close sign) (kFace sign) (geometricSquare_k sign))).trans
      (congrArg (fun map => map.apply loopGenerator) (square_k sign)))

private theorem raw_j (sign : Bool) : Torus.{u}.restrict (square.apply squareGenerator) (SquareAxes.closeJ 0 sign) =
    secondLoop.apply loopGenerator :=
  (square.natural squareGenerator (SquareAxes.closeJ 0 sign)).trans
    ((congrArg square.apply (generator_face (SquareAxes.closeJ 0 sign) (jFace sign) (geometricSquare_j sign))).trans
      (congrArg (fun map => map.apply loopGenerator) (square_j sign)))

variable {Z : Context.{u}} (project : Map Z onePoint.{u+1}) (unit : Map Torus.{u} Z)

/-- The two loops of any replacement are the actual images of the two
    original raw loop generators. -/
def namedLoops : Loops project (d := 0) PUnit.unit where
  point := unit.apply (torusVertex.apply PUnit.unit)
  pointAt := by cases project.apply (unit.apply (torusVertex.apply PUnit.unit)); rfl
  first := unit.apply (firstLoop.apply loopGenerator)
  next := unit.apply (secondLoop.apply loopGenerator)
  firstAt := by cases project.apply (unit.apply (firstLoop.apply loopGenerator)); rfl
  nextAt := by cases project.apply (unit.apply (secondLoop.apply loopGenerator)); rfl
  firstEnd sign := (unit.natural _ _).trans (congrArg unit.apply (raw_first_end sign))
  nextEnd sign := (unit.natural _ _).trans (congrArg unit.apply (raw_second_end sign))

def namedCell : Cell (namedLoops project unit) where
  value := unit.apply (square.apply squareGenerator)
  atBase := by cases project.apply (unit.apply (square.apply squareGenerator)); rfl
  horizontal sign := (unit.natural _ _).trans (congrArg unit.apply (raw_k sign))
  vertical sign := (unit.natural _ _).trans (congrArg unit.apply (raw_j sign))

/-- With chosen original Kan on the replacement, the image of the raw
    square supplies the globular relation on its original loop labels. -/
def namedRelation (kan : Kan Cofibrations.original project) : Relation (namedLoops project unit) kan :=
  (namedCell project unit).relation kan

end Generators

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusFreeModel
