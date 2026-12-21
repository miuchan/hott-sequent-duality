import CubicalSignatureNativeCheckedClockChoiceTelescope
import CubicalSignatureNativeClockChoiceCoherence
import CubicalSignatureNativeCheckedOpeningCartesian

namespace NatCubical.Glue.Sections.SignatureNativeCheckedExternalClockChoices

open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters forget)
open SignatureNativePrescribedChoiceCubes (Choice choices)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeCheckedClockChoiceComposition (Chart)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u x y

noncomputable section
set_option maxHeartbeats 1600000

section Cubes

variable {S A T B : Context.{u}} {p : Map S A} {q : Map T B}
  (square : Chart p q) {localClass oldClass : Cofibrations}
  (here : CofibrantParameterFace localClass A) (old : CofibrantParameterFace oldClass B)
  (anchor : Map B T) (fits : anchor.thenMap q = Map.identityMap B)

private abbrev hereWall := (inclusion here).thenMap (square.choose anchor fits)
private abbrev oldWall := (inclusion old).thenMap anchor

def parameterMap (rank : Nat) : Map (Parameters A rank) (Parameters B rank) where
  apply point := (square.request.apply point.1, point.2)
  natural point sub := Prod.ext (square.request.natural point.1 sub) rfl

private def fillAt {rank : Nat} (chosen : Choice (projection := q) old (Map.identityMap B) (oldWall old anchor) rank) :
    Map (Parameters A rank) S :=
  liftMap square.lift (forget A rank) ((parameterMap square rank).thenMap chosen.cube)
    (fun point => chosen.projects ((parameterMap square rank).apply point))

private theorem fillAt_member {rank : Nat}
    (chosen : Choice (projection := q) old (Map.identityMap B) (oldWall old anchor) rank)
    {d : Nat} (point : (Parameters A rank).At d) :
    square.member.value.apply ((fillAt square old anchor chosen).apply point) =
      chosen.cube.apply ((parameterMap square rank).apply point) :=
  square.lift.lift_value _ _ (chosen.projects ((parameterMap square rank).apply point))

variable (keeps : ∀ {d} (point : A.At d), here.Holds point → old.Holds (square.request.apply point))

/-- A Cartesian matching square transports every cube of prescribed
    choices, retaining the original members and the full exterior
    cubical parameter. -/
def mapChoices :
    Map (choices (projection := q) old (Map.identityMap B) (oldWall old anchor))
      (choices (projection := p) here (Map.identityMap A) (hereWall square here anchor fits)) where
  apply chosen :=
    { cube := fillAt square old anchor chosen
      projects point := square.lift.lift_parameter _ _ (chosen.projects ((parameterMap square _).apply point))
      fixed point := by
        apply square.lift.ext
        · exact (square.lift.lift_parameter _ _ (chosen.projects ((parameterMap square _).apply (point.1.val, point.2)))).trans
            (congrArg (fun map => map.apply point.1.val) (square.choose_request anchor fits)).symm
        · exact (fillAt_member square old anchor chosen (point.1.val, point.2)).trans
            ((chosen.fixed (⟨square.request.apply point.1.val, keeps point.1.val point.1.property⟩, point.2)).trans
              (congrArg (fun map => map.apply point.1.val) (square.choose_member anchor fits)).symm) }
  natural chosen sub := Choice.ext (Map.equal_of_apply_eq fun _ => rfl)

theorem mapChoices_reads {rank : Nat}
    (chosen : (choices (projection := q) old (Map.identityMap B) (oldWall old anchor)).At rank) :
    ((mapChoices square here old anchor fits keeps).apply chosen).cube.thenMap square.member.value =
      (parameterMap square rank).thenMap chosen.cube :=
  Map.equal_of_apply_eq (fillAt_member square old anchor chosen)

end Cubes

section Native

open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativeCheckedClockChoiceTelescope (Kind)
open SignatureNativeCheckedOpeningCartesian (Cartesian)
open SignatureNativePiClockComparison (evaluate evaluate_pre GraphArguments SignedChoiceAgreement)
open SignatureNativeCompactPiPathAssembly (evaluate_constant)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeClockGraphPrescription (drawRequest cofibrations)
open SignatureNativeClockChoiceCoherence (boundaryFace space pointProjection uniformSpace contracted)
open SignatureNativePiAdjoinedGraph (image observedFace_holds least original_allowed)
open SignatureNativeSignedClockFilling (clock)
open SignatureNativeRelativeClockSections (signedFace)
open SignatureNativePrefixSignedClockSystems (single_holds)
open PrincipalMatching (SortCategory)
open RoofLocalization (Functor)
open DependentProduct (ArgumentSection matchingArgument)
open BrownDenominators (UniformFillers ContractedFibres)
open SignatureNativeCheckedClockChoiceReindex (reindexedClockUniform reindexedOrdinary reindexedSigned
  reindexedGraph reindexedSignedAgreement)
open SignatureNativeThinIndexClockSections (signedMap signed_base_read)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S D : Shape P} (entry : Endpoint D) (motion : Motions entry) (site : Morphism S D) {X Y : C.Obj} (f : C.Hom X Y)

private abbrev localEntry := reindex entry site
private abbrev localMotion := reindexMotions entry site motion
private abbrev oldClock := Kind.matching f entry motion .clock
private abbrev newClock := Kind.matching f (localEntry entry site) (localMotion entry motion site) .clock
private abbrev clockChart := Kind.chart f entry motion site .clock

private abbrev draw (E : Endpoint D) (f : C.Hom X Y) :=
  drawRequest (V := E.family Y) (D.motion f) (D.motion_graph f)

private abbrev drawLocal :=
  drawRequest (V := (localEntry entry site).family Y) (S.motion f) (S.motion_graph f)

private abbrev oldBoundary := boundaryFace (V := entry.family Y) (D.motion f) (D.motion_graph f)
private abbrev newBoundary := boundaryFace (V := (localEntry entry site).family Y) (S.motion f) (S.motion_graph f)

private theorem graph_evaluate {d : Nat} (point : (S.space X).At d)
    (time : (Cylinder (S.space (P f).apex)).At d) (agrees : time.1 = (S.change (P f).graph).apply point) :
    (evaluate (S.motion f)).apply time = (S.change f).apply point := by
  have identity := (evaluate_pre (S.change (P f).graph) (S.motion f)).symm.trans
    ((congrArg evaluate (S.motion_graph f)).trans (evaluate_constant (S.change f)))
  have coordinate : time = (cylinderMap (S.change (P f).graph)).apply (point, time.2) := Prod.ext agrees rfl
  exact (congrArg (evaluate (S.motion f)).apply coordinate).trans
    (congrArg (fun map => map.apply (point, time.2)) identity)

variable {d : Nat} (point : (Kind.Request .clock f (localEntry entry site)).At d)

private theorem graph_forwards :
    (image (drawLocal entry site f)).holds point →
      (image (draw entry f)).holds ((clockChart entry motion site f).request.apply point) := by
  rintro ⟨⟨oldRequest, tick⟩, rfl⟩
  let earlier := Kind.chart f entry motion site .ordinary
  refine ⟨(earlier.request.apply oldRequest, tick), Subtype.ext ?_⟩
  have names := Kind.chart_request .ordinary f entry motion site oldRequest
  have values := Kind.chart_request .clock f entry motion site ((drawLocal entry site f).apply (oldRequest, tick))
  have coordinates : ((draw entry f).apply (earlier.request.apply oldRequest, tick)).val =
      (((site.map (P f).apex).apply ((S.change (P f).graph).apply oldRequest.val.1), tick),
        (includeFamily entry site Y).value.apply oldRequest.val.2) := by
    apply Prod.ext
    · apply Prod.ext
      · exact (congrArg (D.change (P f).graph).apply (congrArg Prod.fst names)).trans
          (congrArg (fun map => map.apply oldRequest.val.1) (site.natural (P f).graph))
      · rfl
    · have targetRead : (earlier.request.apply oldRequest).val.2 =
          (includeFamily entry site Y).value.apply oldRequest.val.2 :=
        congrArg (fun pair : (D.space X).At d × (entry.family Y).family.total.At d => pair.2) names
      exact targetRead
  exact coordinates.trans values.symm

private theorem graph_backwards (cartesian : Cartesian (P f).graph site) :
    (image (draw entry f)).holds ((clockChart entry motion site f).request.apply point) →
      (image (drawLocal entry site f)).holds point := by
  rintro ⟨⟨oldRequest, tick⟩, read⟩
  have names := Kind.chart_request .clock f entry motion site point
  have projectApex : (site.map (P f).apex).apply point.val.1.1 =
      (D.change (P f).graph).apply oldRequest.val.1 :=
    (congrArg (fun vals => vals.1.1) ((congrArg Subtype.val read).trans names)).symm
  let request := (⟨(oldRequest.val.1, point.val.1.1), projectApex⟩ :
    ((site.map (P f).apex).pullback (D.change (P f).graph)).At d)
  let localPoint := cartesian.unpack.apply request
  have apex : (S.change (P f).graph).apply localPoint = point.val.1.1 :=
    congrArg (fun map => map.apply request) cartesian.unpack_right
  let localRequest : (Kind.Request .ordinary f (localEntry entry site)).At d :=
    ⟨(localPoint, point.val.2), point.property.trans (graph_evaluate f localPoint point.val.1 apex.symm)⟩
  exact ⟨(localRequest, point.val.1.2), Subtype.ext (Prod.ext (Prod.ext apex rfl) rfl)⟩

private theorem sign_iff (side : Bool) :
    (signedFace (clock (V := (localEntry entry site).family Y) (S.motion f)) side).Holds point ↔
      (signedFace (clock (V := entry.family Y) (D.motion f)) side).Holds
        ((clockChart entry motion site f).request.apply point) := by
  have read := congrArg (fun vals => vals.1.2) (Kind.chart_request .clock f entry motion site point)
  exact (single_holds.{u} side ((clock (V := (localEntry entry site).family Y) (S.motion f)).apply point)).trans
    ((iff_of_eq (congrArg (fun coordinate => coordinate = RelativeMapHomotopy.endPosition side) read.symm)).trans
      (single_holds.{u} side ((clock (V := entry.family Y) (D.motion f)).apply
        ((clockChart entry motion site f).request.apply point))).symm)

/-- The original two signed faces and the stationary request graph
    are exactly the pullback of the ambient prescribed boundary. The
    sole reflection hypothesis is Cartesianity at the graph arrow. -/
theorem boundary_iff (cartesian : Cartesian (P f).graph site) :
    (newBoundary entry site f).Holds point ↔ (oldBoundary entry f).Holds
      ((clockChart entry motion site f).request.apply point) := by
  have graph := (observedFace_holds (image (drawLocal entry site f)) point).trans
    ((Iff.intro (graph_forwards entry motion site f point) (graph_backwards entry motion site f point cartesian)).trans
      (observedFace_holds (image (draw entry f)) ((clockChart entry motion site f).request.apply point)).symm)
  exact or_congr (or_congr (sign_iff entry motion site f point false) (sign_iff entry motion site f point true)) graph


private theorem graph_extent (cartesian : Cartesian (P f).graph site) :
    Extent.atParameter (image (drawLocal entry site f)) point =
      Extent.atParameter (image (draw entry f)) ((clockChart entry motion site f).request.apply point) := by
  apply Extent.ext_holds
  intro e sub
  let restricted := (Kind.Request .clock f (localEntry entry site)).restrict point sub
  change (image (drawLocal entry site f)).holds restricted ↔
    (image (draw entry f)).holds ((Kind.Request .clock f entry).restrict ((clockChart entry motion site f).request.apply point) sub)
  exact (Iff.intro (graph_forwards entry motion site f restricted) (graph_backwards entry motion site f restricted cartesian)).trans
    (iff_of_eq (congrArg ((image (draw entry f)).holds) ((clockChart entry motion site f).request.natural point sub).symm))

private abbrev OldClass := cofibrations (V := entry.family Y) (D.motion f) (D.motion_graph f)
private abbrev NewClass := cofibrations (V := (localEntry entry site).family Y) (S.motion f) (S.motion_graph f)

include motion in
/-- Every added local graph extent is the extent of an actual
    ambient request, and the original extent rules are preserved. -/
theorem allowed (cartesian : Cartesian (P f).graph site)
    {rank : Nat} {extent : Extent rank} (permitted : (NewClass entry site f).allows extent) :
    (OldClass entry f).allows extent := by
  refine least (image (drawLocal entry site f)) (OldClass entry f) (fun old => original_allowed _ old) ?_ permitted
  intro d localPoint
  have ambient : (OldClass entry f).allows (Extent.atParameter (image (draw entry f))
      ((clockChart entry motion site f).request.apply localPoint)) := .observed _
  exact (graph_extent entry motion site f localPoint cartesian).symm ▸ ambient

variable (cartesian : Cartesian (P f).graph site) (anchor : ArgumentSection (oldClock entry motion f))

abbrev localAnchor := Kind.transport f entry motion site .clock anchor

/-- Natural transport of the entire relative clock choice presheaf. -/
def nativeChoices :
    Map (space (D.motion f) (motion.value f) (motion.projects f) (D.motion_graph f) anchor)
      (space (S.motion f) ((localMotion entry motion site).value f) ((localMotion entry motion site).projects f)
        (S.motion_graph f) (localAnchor entry motion site f anchor)) :=
  mapChoices (clockChart entry motion site f) (newBoundary entry site f) (oldBoundary entry f)
    anchor.choose anchor.reads (fun point => (boundary_iff entry motion site f point cartesian).mp)

theorem nativeChoices_reads {rank : Nat}
    (chosen : (space (D.motion f) (motion.value f) (motion.projects f) (D.motion_graph f) anchor).At rank) :
    ((nativeChoices entry motion site f cartesian anchor).apply chosen).cube.thenMap
      (clockChart entry motion site f).member.value =
      (parameterMap (clockChart entry motion site f) rank).thenMap chosen.cube :=
  mapChoices_reads (clockChart entry motion site f) (newBoundary entry site f) (oldBoundary entry f)
    anchor.choose anchor.reads (fun point => (boundary_iff entry motion site f point cartesian).mp) chosen

variable (ambient : UniformFillers (over := matchingArgument (oldClock entry motion f)) (OldClass entry f))

/-- Pull back original whole-clock fillers and retain the particular
    local class generated by the actual stationary graph. -/
def nativeUniform : UniformFillers (over := matchingArgument (newClock entry motion site f)) (NewClass entry site f) :=
  let pulled := reindexedClockUniform entry motion site f ambient
  { lifts := fun extent permit => pulled.lifts extent (allowed entry motion site f cartesian permit)
    natural := fun permit => pulled.natural (allowed entry motion site f cartesian permit) }

def nativeChoiceUniform :
    UniformFillers (over := pointProjection (S.motion f) ((localMotion entry motion site).value f)
      ((localMotion entry motion site).projects f) (S.motion_graph f) (localAnchor entry motion site f anchor))
      (NewClass entry site f) :=
  uniformSpace (S.motion f) ((localMotion entry motion site).value f) ((localMotion entry motion site).projects f)
    (S.motion_graph f) (localAnchor entry motion site f anchor) (nativeUniform entry motion site f cartesian ambient)

def nativeContracted :
    ContractedFibres (pointProjection (S.motion f) ((localMotion entry motion site).value f)
      ((localMotion entry motion site).projects f) (S.motion_graph f) (localAnchor entry motion site f anchor)) :=
  contracted (S.motion f) ((localMotion entry motion site).value f) ((localMotion entry motion site).projects f)
    (S.motion_graph f) (localAnchor entry motion site f anchor) (nativeUniform entry motion site f cartesian ambient)


section CheckedExternal

open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureKaposiKovacsDeclarativeTelescope (TypeDerives)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExternalBindings (checkedExternal bindChecked_old binding_square)

variable {scope : Scope.{u}} (prior : Site P scope) {host : Host.{u}} {token : Nat}
  {body : RawType} {formed : TypeForm scope.total} (written : TypeDerives host scope (.externalProduct token body) formed)

private abbrev domain := (checkedExternal written).domain

/-- The actual opened scope and arity selected by the checked external
    product formation, retaining its host-selected external family. -/
abbrev opened := prior.externalBinder (domain written)

def oldProfile : Morphism (opened prior written).input prior.input :=
  bindChecked_old prior.parameter written

theorem read_profile (Z : C.Obj) :
    ((oldProfile prior written).map Z).thenMap (prior.parameter.map Z) =
      ((opened prior written).parameter.map Z).thenMap (domain written).family.projection :=
  binding_square prior.parameter (domain written) Z

variable (entry₀ : Endpoint prior.input) (motion₀ : Motions entry₀)
  {M N : C.Obj} (g : C.Hom M N)

def graphCartesian : Cartesian (P g).graph (oldProfile prior written) :=
  SignatureNativeCheckedOpeningCartesian.externalBinder (P g).graph prior.parameter (domain written)

theorem checkedBoundary {d : Nat}
    (point : (Kind.Request .clock g (localEntry entry₀ (oldProfile prior written))).At d) :
    (newBoundary entry₀ (oldProfile prior written) g).Holds point ↔
      (oldBoundary entry₀ g).Holds ((clockChart entry₀ motion₀ (oldProfile prior written) g).request.apply point) :=
  boundary_iff entry₀ motion₀ (oldProfile prior written) g point (graphCartesian prior written g)

variable (anchor₀ : ArgumentSection (oldClock entry₀ motion₀ g))

/-- An actual checked external product transports all ranks of the
    originally prescribed relative choice space. -/
def checkedChoices :=
  nativeChoices entry₀ motion₀ (oldProfile prior written) g (graphCartesian prior written g) anchor₀

theorem checkedChoices_reads {rank : Nat}
    (chosen : (space (prior.input.motion g) (motion₀.value g) (motion₀.projects g) (prior.input.motion_graph g) anchor₀).At rank) :
    ((checkedChoices prior written entry₀ motion₀ g anchor₀).apply chosen).cube.thenMap
      (clockChart entry₀ motion₀ (oldProfile prior written) g).member.value =
      (parameterMap (clockChart entry₀ motion₀ (oldProfile prior written) g) rank).thenMap chosen.cube :=
  nativeChoices_reads entry₀ motion₀ (oldProfile prior written) g (graphCartesian prior written g) anchor₀ chosen

theorem checkedGraph (ordinary : ArgumentSection (entry₀.change g))
    (graph : GraphArguments (prior.input.motion g) (motion₀.value g) (motion₀.projects g)
      (entry₀.change (P g).graph) (entry₀.change g) anchor₀ ordinary) :
    GraphArguments ((opened prior written).input.motion g)
      ((localMotion entry₀ motion₀ (oldProfile prior written)).value g)
      ((localMotion entry₀ motion₀ (oldProfile prior written)).projects g)
      ((localEntry entry₀ (oldProfile prior written)).change (P g).graph)
      ((localEntry entry₀ (oldProfile prior written)).change g)
      (localAnchor entry₀ motion₀ (oldProfile prior written) g anchor₀)
      (reindexedOrdinary entry₀ (oldProfile prior written) g ordinary) :=
  reindexedGraph entry₀ motion₀ (oldProfile prior written) g ordinary anchor₀ graph

theorem checkedSigned (side : Bool) (signed : ArgumentSection (signedMap entry₀ g side))
    (equation : SignedChoiceAgreement (prior.input.motion g) (motion₀.value g) (motion₀.projects g)
      side (signedMap entry₀ g side) (signed_base_read (S := prior.input) g side) anchor₀ signed) :
    SignedChoiceAgreement ((opened prior written).input.motion g)
      ((localMotion entry₀ motion₀ (oldProfile prior written)).value g)
      ((localMotion entry₀ motion₀ (oldProfile prior written)).projects g) side
      (signedMap (localEntry entry₀ (oldProfile prior written)) g side)
      (signed_base_read (S := (opened prior written).input) g side)
      (localAnchor entry₀ motion₀ (oldProfile prior written) g anchor₀)
      (reindexedSigned entry₀ (oldProfile prior written) g side signed) :=
  reindexedSignedAgreement entry₀ motion₀ (oldProfile prior written) g anchor₀ side signed equation

variable (ambient₀ : UniformFillers (over := matchingArgument (oldClock entry₀ motion₀ g)) (OldClass entry₀ g))

def checkedUniform :=
  nativeUniform entry₀ motion₀ (oldProfile prior written) g (graphCartesian prior written g) ambient₀

def checkedChoiceUniform :=
  nativeChoiceUniform entry₀ motion₀ (oldProfile prior written) g (graphCartesian prior written g) anchor₀ ambient₀

def checkedContracted :=
  nativeContracted entry₀ motion₀ (oldProfile prior written) g (graphCartesian prior written g) anchor₀ ambient₀

end CheckedExternal

end Native

end
end NatCubical.Glue.Sections.SignatureNativeCheckedExternalClockChoices
