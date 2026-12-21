import CubicalSignatureSimplicialTrivialExtension

namespace NatCubical.Glue.Sections.SignatureSimplicialPathLiftSpan

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Square Lifts)
open SignatureSimplicialDependentSections (pullback left right)
open SignatureSimplicialTrivialExtension (Trivial)
open SignatureSimplicialMappingObject (product productMap sample simplexMap)
open SignatureSimplicialKanFibrationInversion (EndpointBoundary homotopyMap)
open SignatureSimplicialHomotopyCategory.Homotopy (precompose)
open SignatureSimplicialMonoProduct (image imageName imageRead imageName_read)

universe u
noncomputable section

private abbrev simplex := SignatureBisimplicialSkeletalAttachment.representable.{u}

variable {D E B K : Simplicial.{u}} {a b : Simplicial.Map D B}
  (p : Simplicial.Map E B) (motion : Simplicial.Homotopy a b)

/-- A parameter simplex and an exact lift of the entire prescribed path over it. -/
structure LiftedPath (n : Nat) where
  parameter : D.grade n
  line : Simplicial.Map (product (simplex n) (simplex 1)) E
  projects : line.thenMap p = (productMap (sample parameter) (Simplicial.Map.identity _)).thenMap (homotopyMap motion)

private theorem liftedPathExt {n} {first next : LiftedPath p motion n}
    (base : first.parameter = next.parameter) (line : first.line = next.line) : first = next := by
  cases first
  cases next
  cases base
  cases line
  rfl

private def restrictPath {m n : Nat} (a : OrdinalMap m n) (point : LiftedPath p motion n) : LiftedPath p motion m where
  parameter := D.restrict a point.parameter
  line := (productMap (simplexMap a) (Simplicial.Map.identity _)).thenMap point.line
  projects :=
    (congrArg (productMap (simplexMap a) (Simplicial.Map.identity _)).thenMap point.projects).trans
      (Simplicial.Map.ext fun value => congrArg (fun x => motion.value x value.2.down)
        (D.comp value.1.down a point.parameter).symm)

/-- The actual presheaf of whole path lifts, with their exact varying parameter. -/
def paths : Simplicial.{u} where
  grade := LiftedPath p motion
  restrict := restrictPath p motion
  ident point := liftedPathExt p motion (D.ident point.parameter) rfl
  comp a b point := liftedPathExt p motion (D.comp a b point.parameter) rfl

def parameter : Simplicial.Map (paths p motion) D := ⟨LiftedPath.parameter, fun _ _ => rfl⟩

private theorem readLookup (name : Simplicial.Map K (paths p motion)) {d n : Nat} (a : OrdinalMap d n)
    (point : K.grade n) (time : (simplex 1).grade d) :
    (name.apply (K.restrict a point)).line.apply (⟨OrdinalMap.identity d⟩, time) =
      (name.apply point).line.apply (⟨a⟩, time) :=
  congrArg (fun x : LiftedPath p motion d => x.line.apply (⟨OrdinalMap.identity d⟩, time)) (name.natural a point)

/-- Read the whole path in a simplicial family of path lifts. -/
def readLine (name : Simplicial.Map K (paths p motion)) : Simplicial.Map (product K (simplex 1)) E where
  apply {n} point := (name.apply point.1).line.apply (⟨OrdinalMap.identity n⟩, point.2)
  natural a point := (readLookup p motion name a point.1 ⟨a.comp point.2.down⟩).trans
    ((name.apply point.1).line.natural a (⟨OrdinalMap.identity _⟩, point.2))

theorem readLine_projects (name : Simplicial.Map K (paths p motion)) (f : Simplicial.Map K D)
    (over : name.thenMap (parameter p motion) = f) :
    (readLine p motion name).thenMap p = homotopyMap (precompose motion f) := by
  apply Simplicial.Map.ext
  intro n point
  let selected := name.apply point.1
  have coordinate : D.restrict (OrdinalMap.identity n) selected.parameter = f.apply point.1 :=
    (D.ident selected.parameter).trans (congrArg (fun map : Simplicial.Map K D => map.apply point.1) over)
  exact (congrArg (fun map : Simplicial.Map (product (simplex n) (simplex 1)) B =>
    map.apply (⟨OrdinalMap.identity n⟩, point.2)) selected.projects).trans
      (congrArg (fun d => motion.value d point.2.down) coordinate)

/-- Name a whole path map by sampling the original simplices without changing time. -/
def nameLine (f : Simplicial.Map K D) (line : Simplicial.Map (product K (simplex 1)) E)
    (over : line.thenMap p = homotopyMap (precompose motion f)) : Simplicial.Map K (paths p motion) where
  apply point :=
    { parameter := f.apply point
      line := (productMap (sample point) (Simplicial.Map.identity _)).thenMap line
      projects := (congrArg (productMap (sample point) (Simplicial.Map.identity _)).thenMap over).trans
        (Simplicial.Map.ext fun value => congrArg (fun d => motion.value d value.2.down) (f.natural value.1.down point)) }
  natural a point := liftedPathExt p motion (f.natural a point)
    (Simplicial.Map.ext fun value => congrArg (fun x => line.apply (x, value.2)) (K.comp value.1.down a point))

/-- The lower and upper endpoint maps of the prescribed base path. -/
def endpointBase (a b : Simplicial.Map D B) (side : Bool) : Simplicial.Map D B :=
  if side then b else a

private theorem endpoint_read {n : Nat} (side : Bool) (point : D.grade n) :
    motion.value point (constantTime n side) = (endpointBase a b side).apply point := by
  cases side
  · exact motion.zero point
  · exact motion.one point

private def evalSide (side : Bool) : Simplicial.Map (paths p motion) E :=
  ⟨fun point => point.line.apply (⟨OrdinalMap.identity _⟩, ⟨constantTime _ side⟩),
    fun shape point => (readLine p motion (Simplicial.Map.identity _)).natural shape
      (point, ⟨constantTime _ side⟩)⟩

/-- Evaluate the true endpoint, retaining its original base parameter. -/
def endpoint (side : Bool) : Simplicial.Map (paths p motion) (pullback p (endpointBase a b side)) where
  apply point := ⟨((evalSide p motion side).apply point, point.parameter), by
    have reads := readLine_projects p motion (Simplicial.Map.identity _) (parameter p motion) rfl
    exact (congrArg (fun map => map.apply (point, ⟨constantTime _ side⟩)) reads).trans
      (endpoint_read motion side point.parameter)⟩
  natural shape point := Subtype.ext (Prod.ext ((evalSide p motion side).natural shape point) rfl)

/-- Both endpoint evaluations are genuine trivial fibrations over the
    parameters, with arbitrary simplicial base and prescribed path. -/
def endpointTrivial (kan : SignatureSimplicialHorn.Kan p) (side : Bool) : Trivial (endpoint p motion side) :=
  fun {U V} i mono square => by
    let bottom := endpointBase a b side
    let f := square.bottom.thenMap (right p bottom)
    let cap := square.bottom.thenMap (left p bottom)
    have over : square.top.thenMap (parameter p motion) = i.thenMap f :=
      congrArg (fun map => map.thenMap (right p bottom)) square.commutes
    let old := image i
    let readOld := imageRead i mono
    let oldLine := readLine p motion square.top
    let request : EndpointBoundary p old side :=
      { base := homotopyMap (precompose motion f)
        cap := cap
        wall := (productMap readOld (Simplicial.Map.identity _)).thenMap oldLine
        agrees := fun point => by
          have same := congrArg (fun map : Simplicial.Map U (pullback p bottom) =>
            (map.apply (readOld.apply point)).val.1) square.commutes
          exact same.trans (congrArg cap.apply (Classical.choose_spec point.property))
        capProject := fun point => (square.bottom.apply point).property.trans (endpoint_read motion side (f.apply point)).symm
        wallProject := fun point time => by
          have projects := readLine_projects p motion square.top (i.thenMap f) over
          exact (congrArg (fun map : Simplicial.Map (product U (simplex 1)) B =>
            map.apply (readOld.apply point, ⟨time⟩)) projects).trans
              (congrArg (fun z => motion.value (f.apply z) time) (Classical.choose_spec point.property)) }
    let filled := request.lift kan
    let assembled := nameLine p motion f filled.line filled.project
    have topReads : i.thenMap assembled = square.top := by
      apply Simplicial.Map.ext
      intro n point
      apply liftedPathExt p motion ((congrArg (fun map : Simplicial.Map U D => map.apply point) over).symm)
      apply Simplicial.Map.ext
      intro d coordinate
      let original := U.restrict coordinate.1.down point
      let named := (imageName i).apply original
      have namedRead : readOld.apply named = original :=
        congrArg (fun map : Simplicial.Map U U => map.apply original) (imageName_read i mono)
      exact (congrArg (fun x => filled.line.apply (x, coordinate.2)) (i.natural coordinate.1.down point).symm).trans
        ((filled.readsWall named coordinate.2.down).trans
          ((congrArg (fun x => oldLine.apply (x, coordinate.2)) namedRead).trans
            (readLookup p motion square.top coordinate.1.down point coordinate.2)))
    have bottomReads : assembled.thenMap (endpoint p motion side) = square.bottom := by
      apply Simplicial.Map.ext
      intro n point
      apply Subtype.ext
      apply Prod.ext
      · exact (congrArg (fun x => filled.line.apply (x, ⟨constantTime n side⟩)) (V.ident point)).trans
          (filled.readsCap point)
      · rfl
    exact ⟨assembled, topReads, bottomReads⟩

end
end NatCubical.Glue.Sections.SignatureSimplicialPathLiftSpan
