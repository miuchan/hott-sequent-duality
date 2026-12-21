import CubicalSignatureSimplicialWeightLifting
import CubicalSignatureSimplicialDiagramYoneda
import CubicalSignatureSimplicialTrivialInversion

namespace NatCubical.Glue.Sections.SignatureSimplicialWeightVertex

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram mapping pre tensor evaluate parametrize transformation_ext)
open SignatureSimplicialRepresentableBar renaming representable → homDiagram
open SignatureSimplicialRepresentableWeight (Weight diagram space)
open SignatureSimplicialWeightSkeleta (lastSource cellValue)
open SignatureSimplicialWeightLifting
  (Agrees extension extension_top extension_bottom extension_zero zeroSquare zeroSquare_top)
open SignatureSimplicialBoundaryProduct (Subobject box)
open SignatureSimplicialFiltrationLifting (Lifts Filler Square)
open SignatureSimplicialTrivialExtension (Trivial)

universe u
noncomputable section

def zeroOrdinal (n : Nat) : Nerve.OrdinalMap n 0 := ⟨fun _ => 0, fun _ => Nat.le_refl 0⟩

theorem zeroOrdinal_unique {n : Nat} (a : Nerve.OrdinalMap n 0) : a = zeroOrdinal n := by
  cases a with
  | mk data law =>
    have same : data = (zeroOrdinal n).value := funext (fun k => Fin.ext (by
      have bound := (data k).isLt
      change (data k).val = 0
      omega))
    cases same
    rfl

variable {C : SortCategory.{u,u}} (W : Weight C) (q : W.shapes.grade 0)

private abbrev centre := lastSource W q

/-- The representable summand of an actual indexing vertex, including
    every degenerate simplex of that vertex. -/
def summand : Transformation (homDiagram (centre W q)) (diagram W) where
  component Y := ⟨fun {m} f => cellValue W q f (zeroOrdinal m), fun a f =>
    (congrArg (fun b => cellValue W q f b) (zeroOrdinal_unique (a.comp (zeroOrdinal _))).symm).trans
      ((space W Y).comp a (zeroOrdinal _) ⟨q, f⟩).symm⟩
  natural f := Simplicial.Map.ext fun x =>
    ((SignatureSimplicialRepresentableWeight.post W f).natural (zeroOrdinal _) ⟨q, x⟩).symm

/-- Evaluation on the original vertex with an arbitrary parameter. -/
def read (H : Diagram.{u,u} C) : Simplicial.Map (mapping (diagram W) H) (H.obj (centre W q)) :=
  (pre (G := H) (summand W q)).thenMap (SignatureSimplicialDiagramYoneda.read (centre W q) H)

theorem read_parametrize {F : Diagram.{u,u} C} {K : Simplicial.{u}} (t : Transformation (tensor (diagram W) K) F)
    {n : Nat} (x : K.grade n) :
    (read W q F).apply ((parametrize t).apply x) =
      (t.component (centre W q)).apply (cellValue W q (C.id _) (zeroOrdinal n), x) :=
  congrArg (fun k => (t.component (centre W q)).apply (cellValue W q (C.id _) (zeroOrdinal n), k)) (K.ident x)

section Select

variable {F G : Diagram.{u,u} C} (move : Transformation F G)
  {K : Simplicial.{u}} (wall : Subobject K)

private abbrev CellLifts := ∀ {n} (x : W.shapes.grade n),
  Lifts (box n wall).include_ (move.component (lastSource W x))

private def chooseCells (fallback : CellLifts W move wall)
    (squareAtVertex : Square (box 0 wall).include_ (move.component (centre W q))) (chosen : Filler squareAtVertex) :
    CellLifts W move wall := by
  classical
  exact fun {n} x => match n, x with
    | 0, x => fun square =>
      if same : x = q then by
        subst x
        exact if names : square = squareAtVertex then names.symm ▸ chosen else fallback q square
      else fallback x square
    | _+1, x => fallback x

private theorem select_reads (fallback : CellLifts W move wall)
    (squareAtVertex : Square (box 0 wall).include_ (move.component (centre W q))) (chosen : Filler squareAtVertex) :
    chooseCells W q move wall fallback squareAtVertex chosen q squareAtVertex = chosen := by
  classical
  simp [chooseCells]

end Select

section Relative

open SignatureSimplicialDependentSections (pullback left right sections)

variable {F G : Diagram.{u,u} C} (move : Transformation F G)

/-- A target diagram map together with a prescribed value on the
    actual represented summand over the same target value. -/
abbrev RelativeTarget :=
  pullback (read W q G) (move.component (centre W q))

/-- Postcomposition while retaining the whole source value at the
    selected represented summand. -/
def relativeMap : Simplicial.Map (mapping (diagram W) F) (RelativeTarget W q move) where
  apply t := ⟨((SignatureSimplicialDiagramMapping.post move).apply t, (read W q F).apply t), rfl⟩
  natural a t := Subtype.ext (Prod.ext ((SignatureSimplicialDiagramMapping.post move).natural a t)
    ((read W q F).natural a t))

private def relativeLiftFromCells {K : Simplicial.{u}} (A : Subobject K) (ordinary : CellLifts W move A)
    (s : Square A.include_ (relativeMap W q move)) : Filler s := by
  let receiving := s.bottom.thenMap (left (read W q G) (move.component (centre W q)))
  let prescribed := s.bottom.thenMap (right (read W q G) (move.component (centre W q)))
  let top := evaluate s.top
  let bottom := evaluate receiving
  have topInTarget : s.top.thenMap (SignatureSimplicialDiagramMapping.post move) = A.include_.thenMap receiving :=
    congrArg (fun m => m.thenMap (left (read W q G) (move.component (centre W q)))) s.commutes
  have topAtVertex : s.top.thenMap (read W q F) = A.include_.thenMap prescribed :=
    congrArg (fun m => m.thenMap (right (read W q G) (move.component (centre W q)))) s.commutes
  have agrees : Agrees W move A top bottom :=
    (SignatureSimplicialDiagramMapping.evaluate_post move s.top).symm.trans
      ((congrArg evaluate topInTarget).trans (SignatureSimplicialDiagramMapping.evaluate_preparametrize A.include_ receiving))
  let squareAtVertex := zeroSquare W move A top bottom agrees q
  let chosen : Filler squareAtVertex :=
    ⟨⟨fun p => prescribed.apply p.2, fun a p => prescribed.natural a p.2⟩, by
      apply Simplicial.Map.ext
      intro m p
      let k : A.domain.grade m := ⟨p.val.2,
        p.property.resolve_left (fun n => n (SignatureSimplicialWeightLifting.ontoZero p.val.1.down))⟩
      change prescribed.apply k.val = _
      refine (congrArg (fun f => f.apply k) topAtVertex).symm.trans ?_
      rw [zeroSquare_top]
      exact congrArg (fun a => (top.component (centre W q)).apply (cellValue W q (C.id _) a, k))
        (zeroOrdinal_unique p.val.1.down).symm, by
      apply Simplicial.Map.ext
      intro m p
      change (move.component (centre W q)).apply (prescribed.apply p.2) =
        (bottom.component (centre W q)).apply (cellValue W q (C.id _) p.1.down, p.2)
      have named : (move.component (centre W q)).apply (prescribed.apply p.2) =
          (bottom.component (centre W q)).apply (cellValue W q (C.id _) (zeroOrdinal m), p.2) :=
        ((s.bottom.apply p.2).property).symm
      exact named.trans (congrArg (fun a => (bottom.component (centre W q)).apply (cellValue W q (C.id _) a, p.2))
        (zeroOrdinal_unique p.1.down).symm)⟩
  let selected : CellLifts W move A := chooseCells W q move A ordinary squareAtVertex chosen
  have selected_reads : selected q squareAtVertex = chosen :=
    select_reads W q move A ordinary squareAtVertex chosen
  let extend := extension W move A selected top bottom agrees
  let output := parametrize extend
  have fromOutput := SignatureSimplicialDiagramMapping.evaluate_parametrize extend
  refine ⟨output, ?_, ?_⟩
  · have reads : evaluate (A.include_.thenMap output) = top :=
      (SignatureSimplicialDiagramMapping.evaluate_preparametrize A.include_ output).trans
        ((congrArg (compose (SignatureSimplicialDiagramMapping.reparametrize (diagram W) A.include_)) fromOutput).trans
          (extension_top W move A selected top bottom agrees))
    exact (SignatureSimplicialDiagramMapping.parametrize_evaluate _).symm.trans
      ((congrArg parametrize reads).trans (SignatureSimplicialDiagramMapping.parametrize_evaluate _))
  · have readTarget : evaluate (output.thenMap (SignatureSimplicialDiagramMapping.post move)) = bottom :=
      (SignatureSimplicialDiagramMapping.evaluate_post move output).trans
        ((congrArg (fun t => compose t move) fromOutput).trans (extension_bottom W move A selected top bottom agrees))
    have outputTarget : output.thenMap (SignatureSimplicialDiagramMapping.post move) = receiving :=
      (SignatureSimplicialDiagramMapping.parametrize_evaluate _).symm.trans
        ((congrArg parametrize readTarget).trans (SignatureSimplicialDiagramMapping.parametrize_evaluate _))
    apply Simplicial.Map.ext
    intro m k
    refine Subtype.ext (Prod.ext (congrArg (fun f => f.apply k) outputTarget) ?_)
    change (extend.component (centre W q)).apply
      (cellValue W q (C.id _) (zeroOrdinal m), K.restrict (Nerve.OrdinalMap.identity m) k) = _
    rw [Simplicial.ident]
    exact (extension_zero W move A selected top bottom agrees q (zeroOrdinal m) k).trans
      (congrArg (fun r => r.map.apply (ULift.up (zeroOrdinal m), k)) selected_reads)

/-- Relative lifting at a named vertex and over the receiving diagram
    is Kan for every pointwise Kan coefficient map. -/
def relativeKan (fibrant : ∀ Y, SignatureSimplicialHorn.Kan (move.component Y)) :
    SignatureSimplicialHorn.Kan (relativeMap W q move) := fun horn =>
  relativeLiftFromCells W q move (SignatureSimplicialHorn.subobject horn) (fun {n} x =>
    SignatureSimplicialHornGridAttachment.basicProducts n horn (move.component (lastSource W x)) (fibrant _))

/-- A pointwise trivial coefficient map gives arbitrary relative
    extensions retaining the exact value on the selected vertex. -/
def relativeTrivial (trivial : ∀ Y, Trivial (move.component Y)) : Trivial (relativeMap W q move) :=
  fun i monic =>
    let A := SignatureSimplicialMonoProduct.image i
    let into := SignatureSimplicialMonoProduct.imageName i
    let out := SignatureSimplicialMonoProduct.imageRead i monic
    SignatureSimplicialMonoProduct.imageName_original i ▸
      Lifts.compose (Lifts.alongInverse into out (SignatureSimplicialMonoProduct.imageName_read i monic)
        (SignatureSimplicialMonoProduct.imageRead_name i monic))
        (relativeLiftFromCells W q move A (fun {n} x =>
          trivial (lastSource W x) (box n A).include_ (fun _ _ _ h => Subtype.ext h)))

/-- A parameter family of compatible receiving and specified source
    vertex values. -/
def specification {K : Simplicial.{u}} (receiving : Transformation (tensor (diagram W) K) G)
    (named : Simplicial.Map K (F.obj (centre W q)))
    (agrees : (parametrize receiving).thenMap (read W q G) = named.thenMap (move.component (centre W q))) :
    Simplicial.Map K (RelativeTarget W q move) :=
  ⟨fun x => ⟨((parametrize receiving).apply x, named.apply x), congrArg (fun f => f.apply x) agrees⟩,
    fun a x => Subtype.ext (Prod.ext ((parametrize receiving).natural a x) (named.natural a x))⟩

/-- The actual simplicial space of sections over the whole named
    family, retaining both exact coordinates of the specification. -/
abbrev choices {K : Simplicial.{u}} (named : Simplicial.Map K (RelativeTarget W q move)) :=
  sections (Simplicial.point K) (right (relativeMap W q move) named)

/-- The entire space of these extension choices contracts before
    realization, not only on vertices or on connected components. -/
def choicesContraction {K : Simplicial.{u}} (named : Simplicial.Map K (RelativeTarget W q move))
    (trivial : Trivial (relativeMap W q move)) :
    Σ centre : Simplicial.Map Simplicial.Point (choices W q move named),
      Simplicial.Homotopy ((Simplicial.point _).thenMap centre) (Simplicial.Map.identity _) := by
  let toPoint := Simplicial.point K
  let r := right (relativeMap W q move) named
  have projection : Trivial (Simplicial.point (sections toPoint r)) :=
    SignatureSimplicialTrivialExtension.sectionsTrivial toPoint r
      (SignatureSimplicialTrivialExtension.pullbackTrivial _ _ trivial)
  let centre := SignatureSimplicialTrivialInversion.sectionMap _ projection
  exact ⟨centre.val, SignatureSimplicialTrivialInversion.contractionToSection _ projection centre⟩

/-- Choose a lift with an exact given parameter family on the
    represented vertex. This keeps both whole strict input maps. -/
def liftWithValue (trivial : Trivial (relativeMap W q move)) {K : Simplicial.{u}}
    (receiving : Transformation (tensor (diagram W) K) G)
    (named : Simplicial.Map K (F.obj (centre W q)))
    (agrees : (parametrize receiving).thenMap (read W q G) = named.thenMap (move.component (centre W q))) :
    { result : Transformation (tensor (diagram W) K) F //
      compose result move = receiving ∧ (parametrize result).thenMap (read W q F) = named } := by
  let pair := specification W q move receiving named agrees
  let sectionMap := SignatureSimplicialTrivialInversion.sectionMap (relativeMap W q move) trivial
  let source := pair.thenMap sectionMap.val
  have recovers : source.thenMap (relativeMap W q move) = pair :=
    congrArg pair.thenMap sectionMap.property
  have readsTarget : source.thenMap (SignatureSimplicialDiagramMapping.post move) = parametrize receiving :=
    congrArg (fun f => f.thenMap (left (read W q G) (move.component (centre W q)))) recovers
  have readsValue : source.thenMap (read W q F) = named :=
    congrArg (fun f => f.thenMap (right (read W q G) (move.component (centre W q)))) recovers
  exact ⟨evaluate source,
    (SignatureSimplicialDiagramMapping.evaluate_post move source).symm.trans
      ((congrArg evaluate readsTarget).trans (SignatureSimplicialDiagramMapping.evaluate_parametrize receiving)),
    (congrArg (fun f => f.thenMap (read W q F)) (SignatureSimplicialDiagramMapping.parametrize_evaluate source)).trans readsValue⟩

end Relative

private abbrev terminalDiagram := SignatureCocycleNerveInitiality.constant C Simplicial.category Simplicial.Point

private def toTerminal (H : Diagram.{u,u} C) : Transformation H (terminalDiagram (C := C)) :=
  ⟨fun _ => Simplicial.point _, fun _ => rfl⟩

/-- Restriction to any represented vertex is a Kan fibration. -/
def readKan (H : Diagram.{u,u} C)
    (fibrant : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y))) :
    SignatureSimplicialHorn.Kan (read W q H) := fun horn s => by
  let t := toTerminal H
  let named : Simplicial.Map (SignatureSimplicialHorn.simplex horn) (RelativeTarget W q t) :=
    ⟨fun x => ⟨(⟨fun _ => Simplicial.point _, fun _ => rfl⟩, s.bottom.apply x), rfl⟩,
      fun a x => Subtype.ext (Prod.ext (transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl)
        (s.bottom.natural a x))⟩
  let lifted := relativeKan W q t fibrant horn
    ⟨s.top, named, Simplicial.Map.ext fun x => Subtype.ext
      (Prod.ext (transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl)
        (congrArg (fun f => f.apply x) s.commutes))⟩
  exact ⟨lifted.map, lifted.readsTop,
    congrArg (fun t' => t'.thenMap (SignatureSimplicialDependentSections.right (read W q (terminalDiagram (C := C)))
      (t.component (centre W q)))) lifted.readsBottom⟩

/-- Restriction to the represented summand of a vertex itself is Kan,
    before recording its value by strict simplicial Yoneda. -/
def restrictionKan (H : Diagram.{u,u} C)
    (fibrant : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y))) :
    SignatureSimplicialHorn.Kan (pre (G := H) (summand W q)) := fun horn =>
  let yn := SignatureSimplicialDiagramYoneda.read (centre W q) H
  let chart := SignatureSimplicialDiagramYoneda.chart (centre W q) H
  Lifts.acrossIso (readKan W q H fibrant horn) (Simplicial.Map.identity _) (Simplicial.Map.identity _)
    yn chart.inv rfl chart.forward_inv rfl (congrArg (pre (G := H) (summand W q)).thenMap chart.forward_inv).symm

private def pointWall : Subobject (Simplicial.Point : Simplicial.{u}) :=
  ⟨fun _ => False, fun _ _ no => no⟩

private def forgetParam (H : Diagram.{u,u} C) : Transformation (tensor H Simplicial.Point) H :=
  ⟨fun _ => ⟨Prod.fst, fun _ _ => rfl⟩, fun _ => rfl⟩

private def nameParam (H : Diagram.{u,u} C) : Transformation H (tensor H Simplicial.Point) :=
  ⟨fun _ => ⟨fun x => (x, PUnit.unit), fun _ _ => rfl⟩, fun _ => rfl⟩

/-- A pointwise trivial fibration of diagrams lifts any strict natural
    map from the weight while retaining a prescribed map on the whole
    representable summand of a chosen vertex. -/
def liftNatural {F G : Diagram.{u,u} C} (move : Transformation F G)
    (trivial : ∀ Y, Trivial (move.component Y))
    (top : Transformation (homDiagram (centre W q)) F)
    (bottom : Transformation (diagram W) G)
    (agrees : compose top move = compose (summand W q) bottom) :
    { result : Transformation (diagram W) F //
      compose (summand W q) result = top ∧ compose result move = bottom } := by
  let low : Transformation (tensor (diagram W) pointWall.domain) F :=
    ⟨fun _ => ⟨fun x => x.2.property.elim, fun _ x => x.2.property.elim⟩, fun _ =>
      Simplicial.Map.ext fun x => x.2.property.elim⟩
  let high := compose (forgetParam (diagram W)) bottom
  have square : Agrees W move pointWall low high :=
    transformation_ext fun _ => Simplicial.Map.ext fun x => x.2.property.elim
  let squareAtVertex := zeroSquare W move pointWall low high square q
  let prescribed : Filler squareAtVertex :=
    ⟨⟨fun _ => (top.component (centre W q)).apply (C.id _), fun a _ =>
      (top.component (centre W q)).natural a (C.id _)⟩, by
        apply Simplicial.Map.ext
        intro _ x
        exact (x.property.resolve_left (fun no => no (SignatureSimplicialWeightLifting.ontoZero x.val.1.down))).elim, by
      apply Simplicial.Map.ext
      intro n x
      have equality := congrArg (fun m => (m.component (centre W q)).apply (C.id _) (n := n)) agrees
      exact equality.trans (congrArg (fun a => (bottom.component (centre W q)).apply (cellValue W q (C.id _) a))
        (zeroOrdinal_unique x.1.down).symm)⟩
  let fallback : CellLifts W move pointWall := fun {n} x =>
    trivial (lastSource W x) (box n pointWall).include_ (fun _ _ _ h => Subtype.ext h)
  let lifts : CellLifts W move pointWall := chooseCells W q move pointWall fallback squareAtVertex prescribed
  let lifted := extension W move pointWall lifts low high square
  let result := compose (nameParam (diagram W)) lifted
  have atCentre {n : Nat} :
      (result.component (centre W q)).apply (cellValue W q (C.id _) (zeroOrdinal n)) =
        (top.component (centre W q)).apply (C.id _) :=
    (extension_zero W move pointWall lifts low high square q (zeroOrdinal n) PUnit.unit).trans
      (congrArg (fun filled => filled.map.apply (ULift.up (zeroOrdinal n), PUnit.unit))
        (select_reads W q move pointWall fallback squareAtVertex prescribed))
  refine ⟨result, ?_, congrArg (compose (nameParam (diagram W))) (extension_bottom W move pointWall lifts low high square)⟩
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro n f
  have moveCell : ((diagram W).map f).apply (cellValue W q (C.id _) (zeroOrdinal n)) =
      cellValue W q f (zeroOrdinal n) := by
    have step := congrArg (fun m => m.apply (n := n) (C.id (centre W q))) ((summand W q).natural f)
    change cellValue W q (C.thenDo (C.id _) f) (zeroOrdinal n) = _ at step
    exact step.symm.trans (congrArg (fun g => cellValue W q g (zeroOrdinal n)) (C.id_then f))
  exact (congrArg (result.component Y).apply moveCell).symm.trans
    ((congrArg (fun m => m.apply (cellValue W q (C.id _) (zeroOrdinal n))) (result.natural f)).trans
      ((congrArg (F.map f).apply atCentre).trans
        ((congrArg (fun m => m.apply (n := n) (C.id (centre W q))) (top.natural f)).symm.trans
          (congrArg (top.component Y).apply (C.id_then f)))))

end
end NatCubical.Glue.Sections.SignatureSimplicialWeightVertex
