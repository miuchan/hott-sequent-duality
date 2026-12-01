import CubicalHomotopyParameter
import CubicalFibreExtensionOnChart

namespace NatCubical.Glue.Sections.RelativeMapHomotopy

open BoundSides (CubeSub)

universe u v

/-- Add an actual representable interval parameter to a relative context. -/
def intervalBase (context : Presheaf.{v}) : Presheaf.{v} where
  At d := context.At d × (representable 1).At d
  restrict value sub := (context.restrict value.1 sub, (representable 1).restrict value.2 sub)
  identity value := Prod.ext (context.identity value.1) ((representable 1).identity value.2)
  compose value first next := Prod.ext (context.compose value.1 first next) ((representable 1).compose value.2 first next)
  congruent := by
    intro d e value first next same
    exact Prod.ext (context.congruent value.1 same) ((representable 1).congruent value.2 same)

def intervalDrop (context : Presheaf.{v}) : Map (intervalBase context) context :=
  ⟨Prod.fst, fun _ _ => rfl⟩

def intervalTime (context : Presheaf.{v}) : Map (intervalBase context) (representable 1) :=
  ⟨Prod.snd, fun _ _ => rfl⟩

def endPosition {e : Nat} (side : Bool) : (representable 1).At e :=
  Quot.mk _ (fun _ => if side then .top else .bottom)

def intervalEnd (context : Presheaf.{v}) (side : Bool) : Map context (intervalBase context) where
  apply parameter := (parameter, endPosition side)
  natural _ _ := by cases side <;> rfl

variable {source target : Presheaf.{u}} {context : Presheaf.{v}}
variable {overSource : Map source context} {overTarget : Map target context}
variable (hom : RelativeMapHomotopy overSource overTarget)

abbrev intervalHomotopy := hom.alongPosition (intervalDrop context) (intervalTime context)
abbrev intervalData := hom.intervalHomotopy.fibreData true

def endFamilyMap {family : Presheaf.{u}} (over : Map family context) (side : Bool) :
    FamilyMap over (over.pullbackProjection (intervalDrop context)) (intervalEnd context side) where
  value := {
    apply := fun value => ⟨((intervalEnd context side).apply (over.apply value), value), rfl⟩
    natural := fun value sub => Subtype.ext (Prod.ext
      (((intervalEnd context side).natural (over.apply value) sub).trans
        (congrArg (intervalEnd context side).apply (over.natural value sub))) rfl)
  }
  over _ := rfl

def endFamilyLift {family : Presheaf.{u}} (over : Map family context) (side : Bool) :
    (endFamilyMap over side).Lift where
  lift _ value _ := value.val.2
  lift_parameter _ value named := value.property.trans (congrArg Prod.fst named)
  lift_value _ value named := Subtype.ext (Prod.ext
    (((congrArg (intervalEnd context side).apply value.property).trans
      (congrArg (intervalEnd context side).apply (congrArg Prod.fst named))).trans named.symm) rfl)
  ext _ same := congrArg (fun value => value.val.2) same

private theorem end_forward (side : Bool) {e : Nat} (value : source.At e) :
    (endFamilyMap overTarget side).value.apply ((hom.atEnd side).value.apply value) =
    (hom.intervalHomotopy.atEnd true).value.apply ((endFamilyMap overSource side).value.apply value) := by
  let named := (endFamilyMap overSource side).value.apply value
  let moved := (hom.intervalHomotopy.atEnd true).value.apply named
  have values : moved.val.2 = (hom.atEnd side).value.apply value := by
    refine (hom.alongPosition_finish (intervalDrop context) (intervalTime context) named).trans ?_
    cases side <;> rfl
  have parameters := (hom.intervalHomotopy.atEnd true).over named
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg (intervalEnd context side).apply ((hom.atEnd side).over value)).trans parameters.symm
  · exact values.symm

/-- Each closed interval face is the genuine base change of the
    moving forward map to its named endpoint. -/
def intervalComparison (side : Bool) :
    Data.GlueComparison (hom.fibreData side) hom.intervalData (intervalEnd context side) where
  face _ := Iff.rfl
  base := endFamilyMap overTarget side
  part := endFamilyMap overSource side
  forward value := hom.end_forward side value

private def nameTime : Map hom.intervalData.Base (representable 1) :=
  hom.intervalData.baseOver.thenMap (intervalTime context)

private noncomputable def timeFace (side : Bool) :
    CofibrantParameterFace Cofibrations.original hom.intervalData.Base :=
  CofibrantParameterFace.ofExtent (Extent.newest 0 side) (Extent.newest_allowed 0 side) hom.nameTime

private theorem time_face_covered (side : Bool) {e : Nat} (member : hom.intervalData.Base.At e)
    (visible : (hom.timeFace side).Holds member) :
    (intervalEnd context side).apply ((intervalDrop context).apply (hom.intervalData.baseOver.apply member)) =
      hom.intervalData.baseOver.apply member := by
  rcases member with ⟨⟨⟨parameter, time⟩, value⟩, compatible⟩
  induction time using Quot.ind with
  | mk sub =>
    have active := (CofibrantParameterFace.ofExtent_holds_name (Extent.newest 0 side)
      (Extent.newest_allowed 0 side) hom.nameTime ⟨((parameter, Quot.mk _ sub), value), compatible⟩ sub rfl).mp visible
    refine Prod.ext ?_ ?_
    · rfl
    · apply Quot.sound
      intro coordinate valuation
      have only : coordinate = 0 := Fin.cases rfl (fun impossible => Fin.elim0 impossible) coordinate
      subst coordinate
      cases side
      · exact (Extent.newest_evaluates false sub active valuation).symm
      · exact (Extent.newest_evaluates true sub active valuation).symm

private theorem time_face_image (side : Bool) {e : Nat} (member : target.At e) :
    (hom.timeFace side).Holds ((hom.intervalComparison side).base.value.apply member) := by
  let constant : CubeSub 1 e := fun _ => if side then .top else .bottom
  refine (CofibrantParameterFace.ofExtent_holds_name (Extent.newest 0 side)
    (Extent.newest_allowed 0 side) hom.nameTime ((hom.intervalComparison side).base.value.apply member) constant rfl).mpr ?_
  cases side <;> rfl

private theorem time_face_disjoint {e : Nat} (member : hom.intervalData.Base.At e)
    (lower : (hom.timeFace false).Holds member) (upper : (hom.timeFace true).Holds member) : False := by
  rcases member with ⟨⟨⟨parameter, time⟩, value⟩, compatible⟩
  induction time using Quot.ind with
  | mk sub =>
    let member : hom.intervalData.Base.At e := ⟨((parameter, Quot.mk _ sub), value), compatible⟩
    exact Extent.newest_disjoint sub
      ((CofibrantParameterFace.ofExtent_holds_name (Extent.newest 0 false)
        (Extent.newest_allowed 0 false) hom.nameTime member sub rfl).mp lower)
      ((CofibrantParameterFace.ofExtent_holds_name (Extent.newest 0 true)
        (Extent.newest_allowed 0 true) hom.nameTime member sub rfl).mp upper)

private noncomputable def selectEndpoint (side : Bool)
    (selected : Data.FibreExtension (data := hom.fibreData side) (cof := Cofibrations.original)) :
    Data.FibreExtension.FaceSelection (data := hom.intervalData) (hom.timeFace side) :=
  (hom.intervalComparison side).chartSelection (endFamilyLift overTarget side) (endFamilyLift overSource side)
    (intervalDrop context) (hom.timeFace side) (hom.time_face_covered side) selected

variable (initial : Data.FibreExtension (data := hom.fibreData false) (cof := Cofibrations.original))
variable (final : Data.FibreExtension (data := hom.fibreData true) (cof := Cofibrations.original))

private theorem endpointAgree {d : Nat} (base : hom.intervalData.Base.At d) (extent : Extent d)
    (active : (Face.full (intervalBase context)).holds (hom.intervalData.baseOver.apply base))
    (lower : (hom.timeFace false).Holds base) (upper : (hom.timeFace true).Holds base)
    (allowed : Cofibrations.original.allows extent) (boundary : Data.FibreBoundary (data := hom.intervalData) base extent) :
    ((hom.selectEndpoint false initial).select base extent active lower allowed boundary).point =
      ((hom.selectEndpoint true final).select base extent active upper allowed boundary).point :=
  (hom.time_face_disjoint base lower upper).elim

private noncomputable def bothEndpoints :
    Data.FibreExtension.FaceSelection (data := hom.intervalData) ((hom.timeFace false).union (hom.timeFace true)) :=
  (hom.selectEndpoint false initial).union (hom.selectEndpoint true final) (hom.endpointAgree initial final)

/-- A single operation over all generalized interval parameters. Both
    supplied endpoint operations, including their complete path outputs,
    are retained exactly. -/
noncomputable def interpolateExtension (ambient : Kan Cofibrations.original overTarget) :
    Data.FibreExtension (data := hom.intervalData) (cof := Cofibrations.original) :=
  (hom.bothEndpoints initial final).patch
    (hom.extensionAtPosition (intervalDrop context) (intervalTime context) ambient initial)

theorem interpolateExtension_preserves (ambient : Kan Cofibrations.original overTarget) (side : Bool) :
    (hom.intervalComparison side).PreservesFibreExtension
      (Bool.rec initial final side) (hom.interpolateExtension initial final ambient) := by
  intro d base extent active nextActive allowed boundary
  let compare := hom.intervalComparison side
  let selected : Data.FibreExtension (data := hom.fibreData side) (cof := Cofibrations.original) := Bool.rec initial final side
  let moved := compare.mapFibreBoundary boundary
  let visible := hom.time_face_image side base
  let both : ((hom.timeFace false).union (hom.timeFace true)).Holds (compare.base.value.apply base) := by
    cases side
    · exact Or.inl visible
    · exact Or.inr visible
  let unpatched := hom.extensionAtPosition (intervalDrop context) (intervalTime context) ambient initial
  have exactPoint := (hom.bothEndpoints initial final).patch_onFace unpatched nextActive both allowed moved
  have picked : ((hom.bothEndpoints initial final).select (compare.base.value.apply base) extent
      nextActive both allowed moved).point =
    ((hom.selectEndpoint side selected).select (compare.base.value.apply base) extent
      nextActive visible allowed moved).point := by
    cases side
    · exact Data.FibreExtension.FaceSelection.union_onLeft (hom.selectEndpoint false initial)
        (hom.selectEndpoint true final) (hom.endpointAgree initial final) _ _ nextActive visible allowed moved
    · exact Data.FibreExtension.FaceSelection.union_onRight (hom.selectEndpoint false initial)
        (hom.selectEndpoint true final) (hom.endpointAgree initial final) _ _ nextActive visible allowed moved
  exact (compare.chartSelection_preserves (endFamilyLift overTarget side) (endFamilyLift overSource side)
    (intervalDrop context) (hom.timeFace side) (hom.time_face_covered side) (fun _ => rfl)
    visible boundary selected active nextActive allowed).trans
      (congrArg (fun point => (point.piece, point.path)) (exactPoint.trans picked).symm)

end NatCubical.Glue.Sections.RelativeMapHomotopy
