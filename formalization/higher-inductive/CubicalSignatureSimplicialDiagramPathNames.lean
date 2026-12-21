import CubicalSignatureSimplicialDiagramPathFactor
import CubicalSignatureSimplicialDiagramPoints

namespace NatCubical.Glue.Sections.SignatureSimplicialDiagramPathNames

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open RoofNerves.Nerve (OrdinalMap constantTime)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping
  (Diagram tensor mapping pre namePoint parametrize atPoint_namePoint atHomotopy transformation_ext)
open SignatureSimplicialDiagramPathFactor (factor left right)
open SignatureSimplicialMappingObject (product curry uncurry)
open SignatureSimplicialKanFibrationInversion (homotopyMap)
open SignatureSimplicialHomotopyCategory.Homotopy (postcompose)

universe u
noncomputable section

private abbrev interval := SignatureBisimplicialSkeletalAttachment.representable.{u} 1

variable {C : SortCategory.{u,u}} {P F G : Diagram.{u,u} C}

def endpoint (t : Transformation (tensor P interval) G) (side : Bool) : Transformation P G where
  component Y := ⟨fun {n} x => (t.component Y).apply (x, ⟨constantTime n side⟩),
    fun a x => (t.component Y).natural a (x, ⟨constantTime _ side⟩)⟩
  natural f := Simplicial.Map.ext fun x =>
    congrArg (fun m => m.apply (x, ⟨constantTime _ side⟩)) (t.natural f)

/-- A parameterized diagram map names one genuine homotopy of
    points in the strict mapping object. -/
def pointMotion (t : Transformation (tensor P interval) G) :
    Simplicial.Homotopy (namePoint (endpoint t false)) (namePoint (endpoint t true)) where
  value _ time := (parametrize t).apply ⟨time⟩
  zero _ := transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl
  one _ := transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl
  natural a _ time := (parametrize t).natural a ⟨time⟩

/-- A strict diagram motion induces a simplicial homotopy by
    precomposition, reading the same represented clock at every
    generalized parameter simplex. -/
def preMotion {J : Diagram.{u,u} C} (t : Transformation (tensor P interval) F) :
    Simplicial.Homotopy (pre (G := J) (endpoint t false)) (pre (G := J) (endpoint t true)) where
  value {n} s time :=
    ⟨fun Y => ⟨fun x => (s.component Y).apply ((t.component Y).apply (x.1, ⟨x.2.down.comp time⟩), x.2),
      fun a x =>
        (congrArg (fun z => (s.component Y).apply (z, ⟨a.comp x.2.down⟩))
          ((t.component Y).natural a (x.1, ⟨x.2.down.comp time⟩))).trans
            ((s.component Y).natural a ((t.component Y).apply (x.1, ⟨x.2.down.comp time⟩), x.2))⟩,
      fun {Y Z} f => Simplicial.Map.ext fun {m} x => by
        let point : ((tensor P interval).obj Y).grade m := (x.1, ⟨x.2.down.comp time⟩)
        have first : (t.component Z).apply ((P.map f).apply x.1, ⟨x.2.down.comp time⟩) =
            (F.map f).apply ((t.component Y).apply point) :=
          congrArg (fun map => map.apply point) (t.natural f)
        have second : (s.component Z).apply ((F.map f).apply ((t.component Y).apply point), x.2) =
            (J.map f).apply ((s.component Y).apply ((t.component Y).apply point, x.2)) :=
          congrArg (fun map => map.apply ((t.component Y).apply point, x.2)) (s.natural f)
        exact (congrArg (fun z => (s.component Z).apply (z, x.2)) first).trans second⟩
  zero _ := transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl
  one _ := transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl
  natural _ _ _ := transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl

private def parameterMotion {a b : Transformation P G} (h : Simplicial.Homotopy (namePoint a) (namePoint b)) :
    Transformation (tensor P interval) G where
  component Y := homotopyMap (atHomotopy h Y)
  natural f := Simplicial.Map.ext fun x =>
    congrArg (fun m => m.apply (x.1, ULift.up (OrdinalMap.identity _))) ((h.value PUnit.unit x.2.down).natural f)

private theorem parameter_lower {a b : Transformation P G} (h : Simplicial.Homotopy (namePoint a) (namePoint b)) :
    endpoint (parameterMotion h) false = a :=
  (transformation_ext fun Y => Simplicial.Map.ext fun x => (atHomotopy h Y).zero x).trans
    (atPoint_namePoint a)

private theorem parameter_upper {a b : Transformation P G} (h : Simplicial.Homotopy (namePoint a) (namePoint b)) :
    endpoint (parameterMotion h) true = b :=
  (transformation_ext fun Y => Simplicial.Map.ext fun x => (atHomotopy h Y).one x).trans
    (atPoint_namePoint b)

private def swap (A B : Simplicial.{u}) : Simplicial.Map (product A B) (product B A) :=
  ⟨fun x => (x.2, x.1), fun _ _ => rfl⟩

private def namedPath (t : Transformation (tensor P interval) G) (Y : C.Obj) :
    Simplicial.Map (P.obj Y) (SignatureSimplicialLiteralPaths.paths (G.obj Y)) :=
  curry ((swap interval (P.obj Y)).thenMap (t.component Y))

private theorem namedEnds (t : Transformation (tensor P interval) G) (Y : C.Obj) {n : Nat} (x : (P.obj Y).grade n) :
    (SignatureSimplicialLiteralPaths.endpointPair (G.obj Y)).apply ((namedPath t Y).apply x) =
      (((endpoint t false).component Y).apply x, ((endpoint t true).component Y).apply x) :=
  Prod.ext (congrArg (fun x' => (t.component Y).apply (x', ⟨constantTime n false⟩)) ((P.obj Y).ident x))
    (congrArg (fun x' => (t.component Y).apply (x', ⟨constantTime n true⟩)) ((P.obj Y).ident x))

/-- Interpret a coherent homotopy as a strict map into the actual
    mapping-path diagram, with exact given source and target legs. -/
def nameFactor (move : Transformation F G) {a : Transformation P F} {b : Transformation P G}
    (h : Simplicial.Homotopy (namePoint (compose a move)) (namePoint b)) :
    Transformation P (factor move) := by
  let t := parameterMotion h
  refine ⟨fun Y => ⟨fun x => ⟨((namedPath t Y).apply x, ((a.component Y).apply x, (b.component Y).apply x)), ?_⟩,
    fun shape x => ?_⟩, fun f => ?_⟩
  · exact (namedEnds t Y x).trans (Prod.ext
      (congrArg (fun m => (m.component Y).apply x) (parameter_lower h))
      (congrArg (fun m => (m.component Y).apply x) (parameter_upper h)))
  · exact Subtype.ext (Prod.ext ((namedPath t Y).natural shape x)
      (Prod.ext ((a.component Y).natural shape x) ((b.component Y).natural shape x)))
  · apply Simplicial.Map.ext
    intro n x
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext (congrArg (fun m => m.apply x) (a.natural f))
      (congrArg (fun m => m.apply x) (b.natural f)))
    apply Simplicial.Map.ext
    intro m y
    exact (congrArg (fun z => (t.component _).apply (z, y.1)) ((P.map f).natural y.2.down x).symm).trans
      (congrArg (fun m => m.apply ((P.obj _).restrict y.2.down x, y.1)) (t.natural f))

theorem nameFactor_left (move : Transformation F G) {a : Transformation P F} {b : Transformation P G}
    (h : Simplicial.Homotopy (namePoint (compose a move)) (namePoint b)) :
    compose (nameFactor move h) (left move) = a :=
  transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl

theorem nameFactor_right (move : Transformation F G) {a : Transformation P F} {b : Transformation P G}
    (h : Simplicial.Homotopy (namePoint (compose a move)) (namePoint b)) :
    compose (nameFactor move h) (right move) = b :=
  transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl

/-- Restriction of a named path reads the entire restricted clock in
    the mapping-path factor, including its original two endpoint maps. -/
theorem nameFactor_pre {J : Diagram.{u,u} C} (view : Transformation J P) (move : Transformation F G)
    {a : Transformation P F} {b : Transformation P G}
    {a' : Transformation J F} {b' : Transformation J G}
    (h : Simplicial.Homotopy (namePoint (compose a move)) (namePoint b))
    (restricted : Simplicial.Homotopy (namePoint (compose a' move)) (namePoint b'))
    (lower : compose view a = a') (upper : compose view b = b')
    (reads : ∀ {m} (time : OrdinalMap m 1),
      restricted.value PUnit.unit time = (pre view).apply (h.value PUnit.unit time)) :
    compose view (nameFactor move h) = nameFactor move restricted := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n x
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext (congrArg (fun t => (t.component Y).apply x) lower)
    (congrArg (fun t => (t.component Y).apply x) upper))
  apply Simplicial.Map.ext
  intro m y
  let generic : (SignatureBisimplicialSkeletalAttachment.representable.{u} m).grade m :=
    ⟨OrdinalMap.identity m⟩
  change ((h.value PUnit.unit y.1.down).component Y).apply
      ((P.obj Y).restrict y.2.down ((view.component Y).apply x), generic) =
    ((restricted.value PUnit.unit y.1.down).component Y).apply ((J.obj Y).restrict y.2.down x, generic)
  exact (congrArg (fun p => ((h.value PUnit.unit y.1.down).component Y).apply (p, generic))
    ((view.component Y).natural y.2.down x).symm).trans
      (congrArg (fun t => (t.component Y).apply ((J.obj Y).restrict y.2.down x, generic)) (reads y.1.down)).symm

/-- Precomposition of a named point homotopy reads the same selected
    interval at every degree. -/
def preNameMotion {J : Diagram.{u,u} C} (view : Transformation J P) {a b : Transformation P G}
    (h : Simplicial.Homotopy (namePoint a) (namePoint b)) :
    Simplicial.Homotopy (namePoint (compose view a)) (namePoint (compose view b)) :=
  (SignatureSimplicialDiagramMapping.namePoint_pre view a) ▸
    (SignatureSimplicialDiagramMapping.namePoint_pre view b) ▸ postcompose h (pre view)

theorem preNameMotion_reads {J : Diagram.{u,u} C} (view : Transformation J P) {a b : Transformation P G}
    (h : Simplicial.Homotopy (namePoint a) (namePoint b)) {m : Nat} (time : OrdinalMap m 1) :
    (preNameMotion view h).value PUnit.unit time = (pre view).apply (h.value PUnit.unit time) := by
  unfold preNameMotion
  generalize SignatureSimplicialDiagramMapping.namePoint_pre view a = lower
  generalize SignatureSimplicialDiagramMapping.namePoint_pre view b = upper
  rfl

private def readFactorPath (move : Transformation F G) (lift : Transformation P (factor move)) :
    Transformation (tensor P interval) G where
  component Y := (swap (P.obj Y) interval).thenMap
    (uncurry (⟨fun x => ((lift.component Y).apply x).val.1, fun a x =>
      congrArg (fun y => y.val.1) ((lift.component Y).natural a x)⟩ :
      Simplicial.Map (P.obj Y) (SignatureSimplicialLiteralPaths.paths (G.obj Y))))
  natural f := Simplicial.Map.ext fun {n} x =>
    congrArg (fun y => y.val.1.apply (x.2, ⟨OrdinalMap.identity n⟩))
      (congrArg (fun m => m.apply x.1) (lift.natural f))

private theorem readFactor_lower (move : Transformation F G) (lift : Transformation P (factor move)) :
    endpoint (readFactorPath move lift) false = compose (compose lift (left move)) move :=
  transformation_ext fun _ => Simplicial.Map.ext fun x =>
    congrArg Prod.fst (((lift.component _).apply x).property)

private theorem readFactor_upper (move : Transformation F G) (lift : Transformation P (factor move)) :
    endpoint (readFactorPath move lift) true = compose lift (right move) :=
  transformation_ext fun _ => Simplicial.Map.ext fun x =>
    congrArg Prod.snd (((lift.component _).apply x).property)

/-- Read the stored path of the factor as a single coherent
    homotopy in the original diagram mapping space. -/
def readFactor (move : Transformation F G) (lift : Transformation P (factor move)) :
    Simplicial.Homotopy
      (namePoint (compose (compose lift (left move)) move)) (namePoint (compose lift (right move))) :=
  (readFactor_lower move lift) ▸ (readFactor_upper move lift) ▸ pointMotion (readFactorPath move lift)

private theorem transport_value {a b a' b' : Transformation P G}
    (h : Simplicial.Homotopy (namePoint a) (namePoint b)) (lower : a = a') (upper : b = b')
    {n : Nat} (time : OrdinalMap n 1) :
    ((lower ▸ upper ▸ h) : Simplicial.Homotopy (namePoint a') (namePoint b')).value PUnit.unit time =
      h.value PUnit.unit time := by
  cases lower
  cases upper
  rfl

private theorem readFactor_value (move : Transformation F G) (lift : Transformation P (factor move))
    {n : Nat} (time : OrdinalMap n 1) :
    (readFactor move lift).value PUnit.unit time = (parametrize (readFactorPath move lift)).apply ⟨time⟩ :=
  transport_value (pointMotion (readFactorPath move lift))
    (readFactor_lower move lift) (readFactor_upper move lift) time

private theorem parameter_readFactor (move : Transformation F G) (lift : Transformation P (factor move)) :
    parameterMotion (readFactor move lift) = readFactorPath move lift := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n x
  change (((readFactor move lift).value PUnit.unit x.2.down).component Y).apply
      (x.1, ⟨OrdinalMap.identity n⟩) = _
  rw [readFactor_value]
  exact congrArg (fun time => ((readFactorPath move lift).component Y).apply (x.1, time))
    (interval.ident x.2)

/-- Reading and then naming a map into the factor recovers its two
    original endpoints and its stored path strictly in every degree. -/
theorem nameFactor_readFactor (move : Transformation F G) (lift : Transformation P (factor move)) :
    nameFactor move (readFactor move lift) = lift := by
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n x
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change (namedPath (parameterMotion (readFactor move lift)) Y).apply x = ((lift.component Y).apply x).val.1
  rw [parameter_readFactor]
  apply Simplicial.Map.ext
  intro m probe
  change (((lift.component Y).apply ((P.obj Y).restrict probe.2.down x)).val.1).apply
    (probe.1, ⟨OrdinalMap.identity m⟩) = ((lift.component Y).apply x).val.1.apply probe
  exact congrArg (fun y => y.val.1.apply (probe.1, ⟨OrdinalMap.identity m⟩))
    ((lift.component Y).natural probe.2.down x)

end
end NatCubical.Glue.Sections.SignatureSimplicialDiagramPathNames
