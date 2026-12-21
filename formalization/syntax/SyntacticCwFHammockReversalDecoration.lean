import SyntacticCwFHammockReversalData

namespace SyntacticCwF.Hammock.Reversals.Decoration

open SyntacticCwF.CartesianCommaRealization (Comma CartesianCommaLift)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)

universe u v w

variable {C H : SortCategory.{u,u}} {M : Marking C}
variable (V : ∀ {A B : C.Obj}, C.Hom A B → Prop)
  (good : ∀ {A X Y : C.Obj}, C.Hom A X → C.Hom A Y → Prop)
  (seam : Functor H (WeakArrow.category M))

/-- Keep the entire diagram, adding a reversal only at its selected weak arrow. -/
structure Point where
  diagram : H.Obj
  reversal : Reversal V good (seam.obj diagram)

def Point.object (p : Point V good seam) : Reversals.Object M V good :=
  ⟨seam.obj p.diagram, p.reversal⟩

variable {V good seam}

structure Arrow (first next : Point V good seam) where
  diagram : H.Hom first.diagram next.diagram
  reversal : Reversals.Move first.object next.object
  agrees : reversal.square = seam.map diagram

private theorem Arrow.ext {first next : Point V good seam} {a b : Arrow first next}
    (diagram : a.diagram = b.diagram) (reversal : a.reversal = b.reversal) : a = b := by
  cases a
  cases b
  cases diagram
  cases reversal
  rfl

variable (V good seam)

def category : SortCategory.{u,u} where
  Obj := Point V good seam
  Hom := Arrow
  id a := ⟨H.id a.diagram, (Reversals.category M V good).id a.object, (seam.map_id _).symm⟩
  thenDo f g := ⟨H.thenDo f.diagram g.diagram,
    (Reversals.category M V good).thenDo f.reversal g.reversal, by
      change (WeakArrow.category M).thenDo f.reversal.square g.reversal.square = _
      rw [f.agrees, g.agrees, seam.map_comp]
      rfl⟩
  id_then f := Arrow.ext (H.id_then f.diagram) ((Reversals.category M V good).id_then _)
  then_id f := Arrow.ext (H.then_id f.diagram) ((Reversals.category M V good).then_id _)
  assoc f g h := Arrow.ext (H.assoc f.diagram g.diagram h.diagram) ((Reversals.category M V good).assoc _ _ _)

def project : Functor (category V good seam) H :=
  ⟨Point.diagram, Arrow.diagram, fun _ => rfl, fun _ _ => rfl⟩

def includeFibre (seed : H.Obj) : Functor (fibre V good (seam.obj seed)) (category V good seam) where
  obj d := ⟨seed, d⟩
  map f := ⟨H.id seed, (Reversals.includeFibre (seam.obj seed)).map f, (seam.map_id seed).symm⟩
  map_id _ := rfl
  map_comp a b := Arrow.ext (H.id_then _).symm ((Reversals.includeFibre (seam.obj seed)).map_comp a b)

def includeComma (seed : H.Obj) : Functor (fibre V good (seam.obj seed)) (Comma (project V good seam) seed) where
  obj d := ⟨(includeFibre V good seam seed).obj d, H.id seed⟩
  map f := ⟨(includeFibre V good seam seed).map f, H.id_then _⟩
  map_id _ := Subtype.ext rfl
  map_comp f g := Subtype.ext ((includeFibre V good seam seed).map_comp f g)

variable {V good seam} (sys : ReversalSystem M V good) {seed : H.Obj}

private def selected (target : (Comma (project V good seam) seed).Obj) :=
  sys.cartesian (seam.map target.route) target.model.reversal

private def comparison (target : (Comma (project V good seam) seed).Obj) :
    Arrow ((includeFibre V good seam seed).obj (selected sys target).pull) target.model :=
  let d := selected sys target
  ⟨target.route, ⟨seam.map target.route, d.comparison, d.cover, d.exit, d.unit⟩, rfl⟩

variable {target : (Comma (project V good seam) seed).Obj}
variable {source : (fibre V good (seam.obj seed)).Obj}

private theorem base_reads (move : (Comma (project V good seam) seed).Hom
    ((includeComma V good seam seed).obj source) target) : move.val.diagram = target.route :=
  (H.id_then move.val.diagram).symm.trans move.property

private theorem square_reads (move : (Comma (project V good seam) seed).Hom
    ((includeComma V good seam seed).obj source) target) :
    move.val.reversal.square = seam.map target.route :=
  move.val.agrees.trans (congrArg seam.map (base_reads move))

private def lifted (move : (Comma (project V good seam) seed).Hom
    ((includeComma V good seam seed).obj source) target) : FibreMove source (selected sys target).pull := by
  let d := selected sys target
  let given := move.val.reversal
  let reads := square_reads move
  have targetReads : given.square.target = (seam.map target.route).target :=
    congrArg (fun s : WeakArrow.Square (seam.obj seed) (seam.obj target.model.diagram) => s.target) reads
  have sourceReads : given.square.source = (seam.map target.route).source :=
    congrArg (fun s : WeakArrow.Square (seam.obj seed) (seam.obj target.model.diagram) => s.source) reads
  exact d.lift given.apex
    (given.cover.trans (congrArg (C.thenDo source.cover) targetReads))
    (given.exit.trans (congrArg (C.thenDo source.exit) sourceReads))
    (given.unit.trans (congrArg (fun a => C.thenDo a target.model.reversal.unit) sourceReads))

private def cartesianComma (seed : H.Obj) : CartesianCommaLift (includeComma V good seam seed) where
  object target := (selected sys target).pull
  counit target := ⟨comparison sys target, H.id_then target.route⟩
  lift move := lifted sys move
  lift_factors {source target} move := by
    apply Subtype.ext
    apply Arrow.ext ((H.id_then target.route).trans (base_reads move).symm)
    apply Move.ext
    · exact ((WeakArrow.category M).id_then _).trans (square_reads move).symm
    · exact (selected sys target).lift_factors _ _ _ _
  lift_unique {source target} move other reads := by
    have apex := congrArg (fun f => f.val.reversal.apex) reads
    exact (selected sys target).lift_unique _ _ _ _ other apex

/-- Actual cartesian reversal data make forgetting decorations invertible
    after any realization satisfying the two simplicial comparison laws. -/
def realizedProjection {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) :
    Inverse (eval.functor.map (Simplicial.nerveMap (project V good seam))) :=
  SyntacticCwF.CartesianCommaRealization.realizedInverse (project V good seam) eval
    (fun seed => fibre V good (seam.obj seed)) (includeComma V good seam) (cartesianComma sys)
    (fun seed => sys.contracts (seam.obj seed))

end SyntacticCwF.Hammock.Reversals.Decoration
