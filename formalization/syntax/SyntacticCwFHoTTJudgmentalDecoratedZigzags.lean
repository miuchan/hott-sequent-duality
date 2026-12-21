import SyntacticCwFHoTTJudgmentalReversalRealization

namespace SyntacticCwF.HoTTComprehension.Judgmental.FunctionalReversals.Decoration

open SyntacticCwF.CartesianCommaRealization (Comma CartesianCommaLift)
open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)

private abbrev D := Judgmental.category
variable {H : SortCategory.{0,0}} (seam : Functor H WeakArrow.category)

/-- Attach an actual functional reversal to the selected weak arrow
    of a diagram. The original diagram is retained in the first field. -/
structure Decorated where
  diagram : H.Obj
  reversed : (seam.obj diagram).Reversal

noncomputable def Decorated.object (decorated : Decorated seam) : Object :=
  ⟨seam.obj decorated.diagram, decorated.reversed⟩

structure Move (first next : Decorated seam) where
  diagram : H.Hom first.diagram next.diagram
  reversed : Object.Move (first.object seam) (next.object seam)
  agreed : reversed.square = seam.map diagram

variable {seam} {first next last : Decorated seam}

theorem Move.ext {f g : Move seam first next} (diagram : f.diagram = g.diagram)
    (reversed : f.reversed = g.reversed) : f = g := by
  cases f
  cases g
  cases diagram
  cases reversed
  rfl

noncomputable def identity (x : Decorated seam) : Move seam x x :=
  ⟨H.id x.diagram, Object.identity (x.object seam), (seam.map_id _).symm⟩

noncomputable def thenDo (f : Move seam first next) (g : Move seam next last) :
    Move seam first last :=
  ⟨H.thenDo f.diagram g.diagram, Object.thenDo f.reversed g.reversed,
    (congrArg (WeakArrow.thenDo f.reversed.square) g.agreed).trans
      ((congrArg (fun a => WeakArrow.thenDo a (seam.map g.diagram)) f.agreed).trans
        (seam.map_comp f.diagram g.diagram).symm)⟩

variable (seam)

/-- The categorical pullback of the reversal projection along the
    selected weak arrow of the original diagram. -/
noncomputable def category : SortCategory where
  Obj := Decorated seam
  Hom := Move seam
  id := identity
  thenDo := thenDo
  id_then f := Move.ext (H.id_then f.diagram) (FunctionalReversals.category.id_then f.reversed)
  then_id f := Move.ext (H.then_id f.diagram) (FunctionalReversals.category.then_id f.reversed)
  assoc f g h := Move.ext (H.assoc f.diagram g.diagram h.diagram)
    (FunctionalReversals.category.assoc f.reversed g.reversed h.reversed)

noncomputable def project : Functor (category seam) H where
  obj := Decorated.diagram
  map := Move.diagram
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def includeFibre (point : H.Obj) : Functor (seam.obj point).fibre (category seam) where
  obj fibred := ⟨point, fibred⟩
  map f := ⟨H.id point, (FunctionalReversals.includeFibre (seam.obj point)).map f, (seam.map_id _).symm⟩
  map_id _ := rfl
  map_comp f g := Move.ext (H.id_then _).symm ((FunctionalReversals.includeFibre (seam.obj point)).map_comp f g)

noncomputable def includeComma (point : H.Obj) : Functor (seam.obj point).fibre (Comma (project seam) point) where
  obj fibred := ⟨(includeFibre seam point).obj fibred, H.id point⟩
  map f := ⟨(includeFibre seam point).map f, H.id_then _⟩
  map_id _ := Subtype.ext rfl
  map_comp f g := Subtype.ext ((includeFibre seam point).map_comp f g)

variable {seam} {seed : H.Obj} {target : (Comma (project seam) seed).Obj}

private def routeSquare (target : (Comma (project seam) seed).Obj) :
    WeakArrow.Square (seam.obj seed) ((target.model.object seam).arrow) :=
  seam.map target.route

private noncomputable def chosen (target : (Comma (project seam) seed).Obj) : (seam.obj seed).Reversal :=
  (BaseChange.pull (routeSquare target)).reversed

private noncomputable def comparison (target : (Comma (project seam) seed).Obj) :
    Move seam ((includeFibre seam seed).obj (chosen target)) target.model :=
  ⟨target.route, BaseChange.comparison (routeSquare target), rfl⟩

private theorem diagramAgreement {source : (seam.obj seed).fibre.Obj}
    (move : (Comma (project seam) seed).Hom ((includeComma seam seed).obj source) target) :
    move.val.diagram = target.route :=
  (H.id_then move.val.diagram).symm.trans move.property

private theorem agreedSquare {source : (seam.obj seed).fibre.Obj}
    (move : (Comma (project seam) seed).Hom ((includeComma seam seed).obj source) target) :
    WeakArrow.thenDo (WeakArrow.identity (seam.obj seed)) (routeSquare target) = move.val.reversed.square :=
  (WeakArrow.category.id_then _).trans ((congrArg seam.map (diagramAgreement move)).symm.trans move.val.agreed.symm)

private noncomputable def lifted {source : (seam.obj seed).fibre.Obj}
    (move : (Comma (project seam) seed).Hom ((includeComma seam seed).obj source) target) :
    (seam.obj seed).fibre.Hom source (chosen target) :=
  vertical (BaseChange.lift (routeSquare target) move.val.reversed (WeakArrow.identity _) (agreedSquare move)) rfl

/-- Chosen Cartesian lifts in the diagram category use the same
    original universal reversal lifts, with no extra choice in the
    underlying diagram. -/
noncomputable def cartesianComma (seed : H.Obj) : CartesianCommaLift (includeComma seam seed) where
  object target := chosen target
  counit target := ⟨comparison target, H.id_then target.route⟩
  lift move := lifted move
  lift_factors {source target} move := by
    apply Subtype.ext
    have strip : (includeFibre seam seed).map (lifted move) =
      ⟨H.id seed, BaseChange.lift (routeSquare target) move.val.reversed
          (WeakArrow.identity _) (agreedSquare move), (seam.map_id seed).symm⟩ := by
      apply Move.ext rfl
      exact vertical_reads _ rfl
    apply Move.ext
    · exact (H.id_then target.route).trans (diagramAgreement move).symm
    · exact (congrArg (fun item : Move seam _ _ => Object.thenDo item.reversed (comparison target).reversed) strip).trans
        (BaseChange.lift_factors (routeSquare target) move.val.reversed (WeakArrow.identity _) (agreedSquare move))
  lift_unique {source target} move other factors := by
    have original := congrArg (fun step => step.val.reversed) factors
    have unique := BaseChange.lift_unique (routeSquare target) move.val.reversed (WeakArrow.identity _)
      (agreedSquare move) ((FunctionalReversals.includeFibre (seam.obj seed)).map other) rfl original
    apply Subtype.ext
    exact Cocycle.Refinement.ext (D := D) (fun {_ _} f => Weak f) (congrArg (fun step => step.middle) unique)

universe v w

/-- Forgetting the chosen functional reversal of a selected weak arrow
    is inverted by realization. This applies to both of Low's decorated
    diagram projections. -/
noncomputable def realizedProjection (seam : Functor H WeakArrow.category) {T : SortCategory.{v,w}}
    (eval : Realization.{0,v,w} T) : Inverse (eval.functor.map (Simplicial.nerveMap (project seam))) :=
  SyntacticCwF.CartesianCommaRealization.realizedInverse (project seam) eval
    (fun seed => (seam.obj seed).fibre) (includeComma seam) (fun seed => cartesianComma (seam := seam) seed)
    (fun seed => (seam.obj seed).fibreContraction)

end SyntacticCwF.HoTTComprehension.Judgmental.FunctionalReversals.Decoration
