import CubicalSignatureSimplicialPathLiftSpan
import CubicalSignatureSimplicialDiagramPathNames
import CubicalSignatureSimplicialDiagramMapping

namespace NatCubical.Glue.Sections.SignatureSimplicialDiagramVerticalPaths

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open RoofNerves.Nerve (OrdinalMap constantTime)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram tensor transformation_ext)
open SignatureSimplicialMappingObject (product productMap sample)
open SignatureSimplicialPathLiftSpan (LiftedPath)
open SignatureSimplicialTrivialExtension (Trivial)
open SignatureSimplicialFiltrationLifting (Square)
open SignatureSimplicialDependentSections (pullback left)

universe j u
noncomputable section

abbrev interval := SignatureBisimplicialSkeletalAttachment.representable.{u} 1

def stationary (B : Simplicial.{u}) :
    Simplicial.Homotopy (Simplicial.Map.identity B) (Simplicial.Map.identity B) where
  value x _ := x
  zero _ := rfl
  one _ := rfl
  natural _ _ _ := rfl

variable {C : SortCategory.{j,j}} {E D : Diagram.{j,u} C} (p : Transformation E D)

abbrev atObject (i : C.Obj) :=
  SignatureSimplicialPathLiftSpan.paths (p.component i) (stationary (D.obj i))

private theorem lifted_ext {i : C.Obj} {n : Nat} {x y : (atObject p i).grade n}
    (base : x.parameter = y.parameter) (whole : x.line = y.line) : x = y := by
  cases x
  cases y
  cases base
  cases whole
  rfl

/-- The diagram structure maps postcompose the entire retained path
    while changing the base by the original diagram arrow. -/
def onArrow {i k : C.Obj} (f : C.Hom i k) : Simplicial.Map (atObject p i) (atObject p k) where
  apply {n} x :=
    ⟨(D.map f).apply x.parameter, x.line.thenMap (E.map f), by
      apply Simplicial.Map.ext
      intro d probe
      have lineRead : (p.component i).apply (x.line.apply probe) =
          (D.obj i).restrict probe.1.down x.parameter :=
        congrArg (fun m : Simplicial.Map (product (SignatureBisimplicialSkeletalAttachment.representable n) interval)
          (D.obj i) => m.apply probe) x.projects
      exact (congrArg (fun m : Simplicial.Map (E.obj i) (D.obj k) =>
          m.apply (x.line.apply probe)) (p.natural f)).trans
        ((congrArg (D.map f).apply lineRead).trans ((D.map f).natural probe.1.down x.parameter))⟩
  natural a x := lifted_ext p ((D.map f).natural a x.parameter) rfl

/-- Objectwise vertical path lifts form a strict diagram. -/
def diagram : Diagram.{j,u} C where
  obj := atObject p
  map := onArrow p
  map_id i := Simplicial.Map.ext fun x => lifted_ext p
    (congrArg (fun m => m.apply x.parameter) (D.map_id i))
    (Simplicial.Map.ext fun probe => congrArg (fun m => m.apply (x.line.apply probe)) (E.map_id i))
  map_comp f g := Simplicial.Map.ext fun x => lifted_ext p
    (congrArg (fun m => m.apply x.parameter) (D.map_comp f g))
    (Simplicial.Map.ext fun probe => congrArg (fun m => m.apply (x.line.apply probe)) (E.map_comp f g))

def parameter : Transformation (diagram p) D where
  component i := SignatureSimplicialPathLiftSpan.parameter (p.component i) (stationary (D.obj i))
  natural _ := rfl

private abbrev endpoint {i : C.Obj} (side : Bool) :=
  SignatureSimplicialPathLiftSpan.endpoint (p.component i) (stationary (D.obj i)) side

private abbrev endpointBase (i : C.Obj) (side : Bool) :=
  SignatureSimplicialPathLiftSpan.endpointBase
    (Simplicial.Map.identity (D.obj i)) (Simplicial.Map.identity (D.obj i)) side

/-- Read the original lower or upper time value. -/
def atEnd (side : Bool) : Transformation (diagram p) E where
  component i := (endpoint p (i := i) side).thenMap (left (p.component i) (endpointBase i side))
  natural _ := rfl

theorem atEnd_value (side : Bool) {i : C.Obj} {n : Nat} (x : (atObject p i).grade n) :
    ((atEnd p side).component i).apply x = x.line.apply (⟨OrdinalMap.identity n⟩, ⟨constantTime n side⟩) := rfl

theorem atEnd_projects (side : Bool) : compose (atEnd p side) p = parameter p := by
  apply transformation_ext
  intro i
  apply Simplicial.Map.ext
  intro n x
  cases side
  · exact ((endpoint p (i := i) false).apply x).property
  · exact ((endpoint p (i := i) true).apply x).property

private theorem base_identity (i : C.Obj) (side : Bool) :
    endpointBase (D := D) i side = Simplicial.Map.identity (D.obj i) := by
  cases side <;> rfl

private def endGraph (i : C.Obj) (side : Bool) :
    Simplicial.Map (E.obj i) (pullback (p.component i) (endpointBase i side)) where
  apply x := ⟨(x, (p.component i).apply x),
    (congrArg (fun m => m.apply ((p.component i).apply x)) (base_identity (D := D) i side)).symm⟩
  natural shape x := Subtype.ext (Prod.ext rfl ((p.component i).natural shape x))

private theorem endGraph_reads (i : C.Obj) (side : Bool) :
    ((atEnd p side).component i).thenMap (endGraph p i side) = endpoint p (i := i) side := by
  apply Simplicial.Map.ext
  intro n x
  exact Subtype.ext (Prod.ext rfl (congrArg (fun m => m.apply x)
    (congrArg (fun t : Transformation (diagram p) D => t.component i) (atEnd_projects p side))))

/-- The genuine endpoint trivial fibrations on path lifts have
    codomain the original object of E. -/
def atEndTrivial (kan : ∀ i, SignatureSimplicialHorn.Kan (p.component i)) (side : Bool) (i : C.Obj) :
    Trivial ((atEnd p side).component i) :=
  fun test monic sq => by
    let liftedSquare : Square test (endpoint p (i := i) side) :=
      ⟨sq.top, sq.bottom.thenMap (endGraph p i side),
        (congrArg sq.top.thenMap (endGraph_reads p i side)).symm.trans
          (congrArg (fun m => m.thenMap (endGraph p i side)) sq.commutes)⟩
    let filled := SignatureSimplicialPathLiftSpan.endpointTrivial (p.component i) (stationary (D.obj i))
      (kan i) side test monic liftedSquare
    exact ⟨filled.map, filled.readsTop,
      congrArg (fun m => m.thenMap (left (p.component i) (endpointBase i side))) filled.readsBottom⟩

section Names

variable {P Q T : Diagram.{j,u} C}

/-- The actual tensor projection forgets only the clock. -/
def forgetTime (P : Diagram.{j,u} C) : Transformation (tensor P interval) P :=
  ⟨fun _ => ⟨Prod.fst, fun _ _ => rfl⟩, fun _ => rfl⟩

def withTime (f : Transformation P Q) : Transformation (tensor P interval) (tensor Q interval) :=
  ⟨fun i => productMap (f.component i) (Simplicial.Map.identity interval),
    fun a => congrArg (fun m => productMap m (Simplicial.Map.identity interval)) (f.natural a)⟩

private theorem namedOver (base : Transformation P D) (line : Transformation (tensor P interval) E)
    (over : compose line p = compose (forgetTime P) base) (i : C.Obj) :
    (line.component i).thenMap (p.component i) = SignatureSimplicialKanFibrationInversion.homotopyMap
      (SignatureSimplicialHomotopyCategory.Homotopy.precompose (stationary (D.obj i)) (base.component i)) :=
  congrArg (fun t : Transformation (tensor P interval) D => t.component i) over

/-- Sample a given whole stationary-base path along all generalized
    probes. The output varies strictly along the diagram arrows. -/
def name (base : Transformation P D) (line : Transformation (tensor P interval) E)
    (over : compose line p = compose (forgetTime P) base) : Transformation P (diagram p) where
  component i := SignatureSimplicialPathLiftSpan.nameLine (p.component i) (stationary (D.obj i))
    (base.component i) (line.component i) (namedOver p base line over i)
  natural {i k} f := Simplicial.Map.ext fun {_n} x => lifted_ext p
    (congrArg (fun m : Simplicial.Map (P.obj i) (D.obj k) => m.apply x) (base.natural f))
    (Simplicial.Map.ext fun probe =>
      (congrArg (fun z => (line.component k).apply (z, probe.2)) ((P.map f).natural probe.1.down x).symm).trans
        (congrArg (fun m : Simplicial.Map ((tensor P interval).obj i) (E.obj k) =>
          m.apply ((P.obj i).restrict probe.1.down x, probe.2)) (line.natural f)))

theorem name_parameter (base : Transformation P D) (line : Transformation (tensor P interval) E)
    (over : compose line p = compose (forgetTime P) base) :
    compose (name p base line over) (parameter p) = base := transformation_ext fun _ => rfl

/-- Exact endpoint read, with the actual interval endpoint in the
    general universe-polymorphic diagram. -/
theorem name_atEnd (base : Transformation P D) (line : Transformation (tensor P interval) E)
    (over : compose line p = compose (forgetTime P) base) (side : Bool)
    (i : C.Obj) {n : Nat} (x : (P.obj i).grade n) :
    ((compose (name p base line over) (atEnd p side)).component i).apply x =
      (line.component i).apply (x, ⟨constantTime n side⟩) :=
  congrArg (fun z => (line.component i).apply (z, ⟨constantTime n side⟩)) ((P.obj i).ident x)

variable (a : Transformation T P) (b : Transformation T Q)
  (baseA : Transformation P D) (baseB : Transformation Q D)
  (lineA : Transformation (tensor P interval) E) (lineB : Transformation (tensor Q interval) E)
  (overA : compose lineA p = compose (forgetTime P) baseA)
  (overB : compose lineB p = compose (forgetTime Q) baseB)

/-- Two named paths agree after restriction when they have the same
    base and clock evaluations. The proof retains every actual probe. -/
theorem name_agrees
    (baseReads : compose a baseA = compose b baseB)
    (lineReads : ∀ i n (x : (T.obj i).grade n) (clock : OrdinalMap n 1),
      (lineA.component i).apply ((a.component i).apply x, ⟨clock⟩) =
        (lineB.component i).apply ((b.component i).apply x, ⟨clock⟩)) :
    compose a (name p baseA lineA overA) = compose b (name p baseB lineB overB) := by
  apply transformation_ext
  intro i
  apply Simplicial.Map.ext
  intro n x
  apply lifted_ext p
  · exact congrArg (fun m : Transformation T D => (m.component i).apply x) baseReads
  · apply Simplicial.Map.ext
    intro d probe
    exact (congrArg (fun z => (lineA.component i).apply (z, probe.2)) ((a.component i).natural probe.1.down x).symm).trans
      ((lineReads i d ((T.obj i).restrict probe.1.down x) probe.2.down).trans
        (congrArg (fun z => (lineB.component i).apply (z, probe.2)) ((b.component i).natural probe.1.down x)))

private def identity (P : Diagram.{j,u} C) : Transformation P P :=
  ⟨fun i => Simplicial.Map.identity (P.obj i), fun _ => rfl⟩


/-- Restricting the source of a whole clocked map retains the exact
    old projection. -/
theorem over_pre (f : Transformation T P) (base : Transformation P D)
    (line : Transformation (tensor P interval) E) (over : compose line p = compose (forgetTime P) base) :
    compose (compose (withTime f) line) p = compose (forgetTime T) (compose f base) :=
  transformation_ext fun i => congrArg ((withTime f).component i).thenMap
    (congrArg (fun t : Transformation (tensor P interval) D => t.component i) over)

theorem name_pre (f : Transformation T P) (base : Transformation P D) (line : Transformation (tensor P interval) E)
    (over : compose line p = compose (forgetTime P) base) :
    compose f (name p base line over) =
      name p (compose f base) (compose (withTime f) line) (over_pre p f base line over) :=
  name_agrees p f (identity T) base (compose f base) line (compose (withTime f) line) over
    (over_pre p f base line over) rfl (fun _ _ _ _ => rfl)

/-- Read the clock of the retained family of whole vertical paths. -/
def read (named : Transformation P (diagram p)) : Transformation (tensor P interval) E where
  component i := SignatureSimplicialPathLiftSpan.readLine (p.component i) (stationary (D.obj i)) (named.component i)
  natural {i k} f := Simplicial.Map.ext fun {n} x =>
    congrArg (fun map : Simplicial.Map (P.obj i) (atObject p k) =>
      (map.apply x.1).line.apply (⟨OrdinalMap.identity n⟩, x.2)) (named.natural f)

theorem read_projects (named : Transformation P (diagram p)) :
    compose (read p named) p = compose (forgetTime P) (compose named (parameter p)) :=
  transformation_ext fun i => SignatureSimplicialPathLiftSpan.readLine_projects (p.component i)
    (stationary (D.obj i)) (named.component i) ((named.component i).thenMap ((parameter p).component i)) rfl

/-- Sampling followed by readback retains the genuine whole map on
    the original tensor, at every clock. -/
theorem read_name (base : Transformation P D) (line : Transformation (tensor P interval) E)
    (over : compose line p = compose (forgetTime P) base) :
    read p (name p base line over) = line :=
  transformation_ext fun i => Simplicial.Map.ext fun x =>
    congrArg (fun z => (line.component i).apply (z, x.2)) ((P.obj i).ident x.1)

/-- Conversely, the named vertical paths are determined by their
    stationary base and the readback on the entire original tensor. -/
theorem name_read (named : Transformation P (diagram p)) :
    name p (compose named (parameter p)) (read p named) (read_projects p named) = named := by
  apply transformation_ext
  intro i
  apply Simplicial.Map.ext
  intro n x
  refine lifted_ext p (x := ((name p (compose named (parameter p)) (read p named) (read_projects p named)).component i).apply x)
    (y := (named.component i).apply x) rfl ?_
  apply Simplicial.Map.ext
  intro d probe
  exact congrArg (fun z : (atObject p i).grade d =>
    z.line.apply (⟨OrdinalMap.identity d⟩, probe.2)) ((named.component i).natural probe.1.down x)

/-- The actual constant path diagram section fixes both time reads. -/
def constant : Transformation E (diagram p) :=
  name p p (forgetTime E) rfl

theorem constant_parameter : compose (constant p) (parameter p) = p := name_parameter p p (forgetTime E) rfl

theorem constant_endpoint (side : Bool) (i : C.Obj) :
    (compose (constant p) (atEnd p side)).component i = Simplicial.Map.identity (E.obj i) :=
  Simplicial.Map.ext fun x => name_atEnd p p (forgetTime E) rfl side i x

end Names

section EndpointNames

variable {I : SortCategory.{u,u}} {P E' D' : Diagram.{u,u} I} (project : Transformation E' D')

/-- Both vertical path readings agree with the existing written
    diagram endpoint operation on tensor maps. -/
theorem name_end (base : Transformation P D') (line : Transformation (tensor P interval) E')
    (over : compose line project = compose (forgetTime P) base) (side : Bool) :
    compose (name project base line over) (atEnd project side) =
      SignatureSimplicialDiagramPathNames.endpoint line side :=
  transformation_ext fun i => Simplicial.Map.ext fun x => name_atEnd project base line over side i x

end EndpointNames

end
end NatCubical.Glue.Sections.SignatureSimplicialDiagramVerticalPaths
