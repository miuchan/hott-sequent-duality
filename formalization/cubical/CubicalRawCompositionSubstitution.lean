import CubicalLexicalSubstitutionGeometry
import CubicalRawKanHeadReduction
import CubicalRawPathAbstractionSubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.CompositionSubstitution

open FormationCompiler (Comparison Derivation)
open MixedSubstitution (Code liftDimension)
open Russell.UATransport (intervalProduct)
open DependentPaths (Ambient)
open DependentKan (Exterior Sides Valid endpointComparison sideComparison)
open PathAbstractionSubstitution (operandRequirement pullIso pullSelected)

variable {context next : Presheaf.{0}} {arity count nextCount : Nat}
variable {scope : Telescope context count} {target : Telescope next nextCount}

section RenamedWall

variable {change : Map next context} {oldFace : Exterior context} {localFace : Exterior next}
variable {oldLine : Ambient context} {localLine : Ambient next}

/-- The genuine mixed cut on an entire wall, with the fresh dimension lifted
after its exterior face. The equality just names the written target guard. -/
def wallChange (named : localFace = oldFace.pull change) :
    Map (intervalProduct localFace.face.context) (intervalProduct oldFace.face.context) := by
  cases named
  exact liftDimension (oldFace.face.contextMap change)

def wallCode (code : Code next scope change) (named : localFace = oldFace.pull change) :
    Code (intervalProduct localFace.face.context) (.dimension (.face scope oldFace.face)) (wallChange named) := by
  cases named
  exact (code.underFace oldFace.face).underDimension

def wallComparison (line : Comparison localLine oldLine (liftDimension change))
    (named : localFace = oldFace.pull change) :
    Comparison (localLine.reindex localFace.includeInterval) (oldLine.reindex oldFace.includeInterval) (wallChange named) := by
  cases named
  exact sideComparison line oldFace

variable {oldFaces : Fin arity → Exterior context} {localFaces : Fin arity → Exterior next}
variable (line : Comparison localLine oldLine (liftDimension change))
variable (named : localFaces = fun i => (oldFaces i).pull change)
variable {cap : Section (oldLine.reindex (DependentPaths.endpointSite context false))} {sides : Sides oldFaces oldLine}
variable {localCap : Section (localLine.reindex (DependentPaths.endpointSite next false))} {localSides : Sides localFaces localLine}
variable (valid : Valid oldFaces cap sides)
variable (capReads : Section.Compares (endpointComparison line false) cap localCap)
variable (wallReads : ∀ i, Section.Compares (wallComparison line (congrFun named i)) (sides i) (localSides i))

include line named valid capReads wallReads in
theorem valid_of_wall_reads : Valid localFaces localCap localSides := by
  cases named
  exact DependentKan.valid_substitute line valid capReads wallReads

theorem box_of_wall_reads (site : next.At d) :
    line.map.mapBox (DependentKan.box (valid_of_wall_reads line named valid capReads wallReads) site) =
      DependentKan.box valid (change.apply site) := by
  cases named
  exact DependentKan.box_substitute line valid capReads wallReads site

theorem compose_of_wall_reads : Section.Compares (endpointComparison line true) (DependentKan.compose valid)
    (DependentKan.compose (valid_of_wall_reads line named valid capReads wallReads)) := by
  cases named
  exact DependentKan.compose_substitute line valid capReads wallReads

end RenamedWall

variable {lexical : LexicalSubstitution count scope.dimensionCount nextCount target.dimensionCount}
variable (geometry : LexicalSubstitution.Geometry scope target lexical)
variable (written : WrittenComposition scope arity)

abbrev rebuiltLine := written.formed.rebuild (liftDimension geometry.map)

def writtenGuards (i : Fin arity) := (written.guard i).subst lexical.dimension

abbrev writtenFaces (i : Fin arity) := Exterior.scoped target (writtenGuards (lexical := lexical) written i)

theorem writtenFaces_pull : writtenFaces (lexical := lexical) written = fun i => (written.faces i).pull geometry.map :=
  funext (fun i => geometry.scopedExterior (written.guard i))

def moved (boundary : DependentKan.BoundaryCheck (writtenFaces (lexical := lexical) written) (rebuiltLine geometry written).value) :
    WrittenComposition target arity :=
  ⟨_, (rebuiltLine geometry written).tree, writtenGuards (lexical := lexical) written, boundary⟩

variable {geometry written}
variable {base registry : Conversions} {cap : Raw scope} {walls : (i : Fin arity) → Raw (written.sideScope i)}
variable (input : written.Inputs base cap walls)
variable (boundary : DependentKan.BoundaryCheck (writtenFaces (lexical := lexical) written) (rebuiltLine geometry written).value)

def pushedWall (i : Fin arity) : Raw ((moved geometry written boundary).sideScope i) :=
  .substitute ((moved geometry written boundary).sideScope i)
    (wallCode geometry.code (congrFun (writtenFaces_pull geometry written) i)) (walls i)

def pushed : Raw target :=
  .compose (moved geometry written boundary) (.substitute target geometry.code cap) (pushedWall (walls := walls) boundary)

abbrev capCompare := endpointComparison (rebuiltLine geometry written).comparison false

abbrev wallCompare (i : Fin arity) :=
  wallComparison (rebuiltLine geometry written).comparison (congrFun (writtenFaces_pull geometry written) i)

abbrev resultCompare := endpointComparison (rebuiltLine geometry written).comparison true

def capRequirement : ConversionRequirement :=
  operandRequirement input.lower (capCompare (geometry := geometry) (written := written))
    (moved geometry written boundary).capFormation

def wallRequirement (i : Fin arity) : ConversionRequirement :=
  operandRequirement (input.side i) (wallCompare (geometry := geometry) (written := written) i)
    ((moved geometry written boundary).sideFormation i)

variable (keeps : base.Extends registry)
variable (capOffer : registry.readKey (capRequirement input boundary).key = some (capRequirement input boundary).answer)
variable (wallOffers : ∀ i, registry.readKey (wallRequirement input boundary i).key = some (wallRequirement input boundary i).answer)

def checkedCap : SelectedArgument registry (moved geometry written boundary).capFormation (.substitute target geometry.code cap) :=
  pullSelected input.lower target geometry.code (capCompare (geometry := geometry) (written := written))
    (moved geometry written boundary).capFormation keeps capOffer

def checkedWall (i : Fin arity) : SelectedArgument registry ((moved geometry written boundary).sideFormation i)
    (pushedWall (walls := walls) boundary i) :=
  pullSelected (input.side i) ((moved geometry written boundary).sideScope i)
    (wallCode geometry.code (congrFun (writtenFaces_pull geometry written) i)) (wallCompare (geometry := geometry) (written := written) i)
    ((moved geometry written boundary).sideFormation i) keeps (wallOffers i)

private theorem checkedCap_reads : Section.Compares (capCompare (geometry := geometry) (written := written))
    input.lower.checked.member (checkedCap input boundary keeps capOffer).checked.member :=
  Section.recover_compares _ _

private theorem checkedWall_reads (i : Fin arity) : Section.Compares (wallCompare (geometry := geometry) (written := written) i)
    (input.side i).checked.member (checkedWall input boundary keeps wallOffers i).checked.member :=
  Section.recover_compares _ _

/-- The written cap and all written walls independently recheck after the cut.
Their exact target boundary is derived from the original checked composition. -/
def rechecked : (moved geometry written boundary).Inputs registry (.substitute target geometry.code cap)
    (pushedWall (walls := walls) boundary) :=
  let lower := checkedCap input boundary keeps capOffer
  let sides := checkedWall input boundary keeps wallOffers
  let valid := valid_of_wall_reads (rebuiltLine geometry written).comparison (writtenFaces_pull geometry written)
    input.valid (checkedCap_reads input boundary keeps capOffer) (checkedWall_reads input boundary keeps wallOffers)
  ⟨lower, sides, (boundary.exact _ _).mpr valid⟩

/-- Exact whole-box reading of the rechecked syntax, including every active
wall at every generalized restriction of a target site. -/
theorem rechecked_box (site : next.At d) :
    (rebuiltLine geometry written).comparison.map.mapBox
      (DependentKan.box (rechecked input boundary keeps capOffer wallOffers).valid site) =
      DependentKan.box input.valid (geometry.map.apply site) :=
  box_of_wall_reads (rebuiltLine geometry written).comparison (writtenFaces_pull geometry written) input.valid
    (checkedCap_reads input boundary keeps capOffer) (checkedWall_reads input boundary keeps wallOffers) site

/-- Actual elaboration of the head with the cut pushed under every face and
fresh dimension, with the result transported by the chosen Kan comparison. -/
theorem recheck_pushed :
    Elaborates registry (pushed (cap := cap) (walls := walls) boundary) (rechecked input boundary keeps capOffer wallOffers).elaborate ∧
    Section.Compares (resultCompare (geometry := geometry) (written := written)) input.elaborate.checked.member
      (rechecked input boundary keeps capOffer wallOffers).elaborate.checked.member :=
  ⟨(rechecked input boundary keeps capOffer wallOffers).elaborates,
    compose_of_wall_reads (rebuiltLine geometry written).comparison (writtenFaces_pull geometry written) input.valid
      (checkedCap_reads input boundary keeps capOffer) (checkedWall_reads input boundary keeps wallOffers)⟩

def restoration : ConversionRequirement :=
  ⟨⟨next, (moved geometry written boundary).resultType, written.resultType.reindex geometry.map,
    (moved geometry written boundary).resultFormation, .pull written.resultFormation geometry.map⟩,
    (resultCompare (geometry := geometry) (written := written)).iso⟩

include input keeps capOffer wallOffers in
/-- After the canonical upper-endpoint conversion, pushing the actual cuts
into a checked box and writing the cut outside it infer the same member at
the same literal pulled formation. -/
theorem recheck_routes
    (restore : registry.readKey (restoration boundary).key = some (restoration boundary).answer) :
    ∃ outside inside,
      (Raw.substitute target geometry.code (.compose written cap walls)).infer registry = some outside ∧
      (Raw.ascribe (.pull written.resultFormation geometry.map) (pushed (cap := cap) (walls := walls) boundary)).infer registry = some inside ∧
      outside.inferredMember = inside.inferredMember := by
  let original := input.elaborate
  let checked := (rechecked input boundary keeps capOffer wallOffers).elaborate
  let goal := Derivation.pull written.resultFormation geometry.map
  let iso := (resultCompare (geometry := geometry) (written := written)).iso
  let selected : TypedAt target (written.resultType.reindex geometry.map) :=
    ⟨convert iso checked.checked.member, .convert goal iso checked.checked.derivation⟩
  have selectedRead : checked.coerceTo registry goal = some selected :=
    (checked.coerceTo_exact registry goal selected).mpr ⟨iso, restore, rfl⟩
  have before : Elaborates registry (.substitute target geometry.code (.compose written cap walls))
      (Typed.substitute target geometry.code original) :=
    .substitute target geometry.code (input.elaborates.extendConversionRegistry keeps)
  have after : Elaborates registry (.ascribe goal (pushed (cap := cap) (walls := walls) boundary)) ⟨_, selected⟩ :=
    .ascribe goal (recheck_pushed input boundary keeps capOffer wallOffers).1 selectedRead
  exact ⟨_, _, (Raw.infer_iff _ _ _).mpr before, (Raw.infer_iff _ _ _).mpr after,
    congrArg (fun value => InferredMember.mk _ value goal)
      (CutFreeJudgement.convert_to_pull (resultCompare (geometry := geometry) (written := written))
        (recheck_pushed input boundary keeps capOffer wallOffers).2).symm⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.CompositionSubstitution
