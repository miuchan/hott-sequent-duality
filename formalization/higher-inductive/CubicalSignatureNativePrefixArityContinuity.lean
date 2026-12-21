import CubicalPrincipalMatchingSupport
import CubicalSignatureNativePrefixExactExpressions

namespace NatCubical.Glue.Sections.SignatureNativePrefixArityContinuity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism indices totals external)
open SignatureNativePrefixArityLimits (pathShape product pullback)
open SignatureNativePrefixRuleCompilation (guardShape)
open SignatureNativePrefixExactExpressions (Generated)
open PrincipalMatching (SortCategory DirectedStages Diagram DiagramChain)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u x y z v

noncomputable section

/-- The model maps of a directed diagram and a specified target. The
    model category need not itself have a chosen filtered colimit. -/
structure StageCocone (stages : DirectedStages.{z}) (C : SortCategory.{x,y}) where
  model : stages.Stage → C.Obj
  tip : C.Obj
  advance : ∀ {a b}, stages.reaches a b → C.Hom (model a) (model b)
  leg : ∀ a, C.Hom (model a) tip
  identity : ∀ a, advance (stages.refl a) = C.id (model a)
  comp : ∀ {a b c} (first : stages.reaches a b) (next : stages.reaches b c),
    C.thenDo (advance first) (advance next) = advance (stages.trans first next)
  commute : ∀ {a b} (step : stages.reaches a b), C.thenDo (advance step) (leg b) = leg a

private def singleton : SortCategory.{0,0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  thenDo _ _ := ()
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := rfl

private def carrierDiagram (A : Presheaf.{v}) : Diagram.{0,0,v} singleton where
  carrier _ := A
  arrow _ := Map.identityMap A
  identity _ := rfl
  compose _ _ _ := rfl

variable {B : Context.{u}} {C : SortCategory.{x,y}} {D : DirectedStages.{z}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  (stage : StageCocone D C)

namespace StageCocone

variable (A : Shape P)

abbrev move {a b : D.Stage} (step : D.reaches a b) := A.change (stage.advance step)
abbrev read (a : D.Stage) := A.change (stage.leg a)

theorem read_move {a b : D.Stage} (step : D.reaches a b) {d : Nat} (point : (A.space (stage.model a)).At d) :
    (stage.read A b).apply ((stage.move A step).apply point) = (stage.read A a).apply point :=
  congrArg (fun map => map.apply point)
    ((A.change_comp (stage.advance step) (stage.leg b)).symm.trans
      (congrArg (fun f => A.change f) (stage.commute step)))

theorem move_comp {a b c : D.Stage} (first : D.reaches a b) (next : D.reaches b c)
    {d : Nat} (point : (A.space (stage.model a)).At d) :
    (stage.move A next).apply ((stage.move A first).apply point) =
      (stage.move A (D.trans first next)).apply point :=
  congrArg (fun map => map.apply point)
    ((A.change_comp (stage.advance first) (stage.advance next)).symm.trans
      (congrArg (fun f => A.change f) (stage.comp first next)))

/-- Pointwise restriction of an actual evaluated shape along the model chain. -/
def diagram : DiagramChain.{0,0,u+1,z} D singleton where
  stage a := carrierDiagram (A.space (stage.model a))
  advance step := ⟨fun _ => stage.move A step, fun _ _ => rfl⟩
  identity {a _ _} point := congrArg (fun map => map.apply point)
    ((congrArg (fun f => A.change f) (stage.identity a)).trans (A.change_id (stage.model a)))
  compose first next value := stage.move_comp A first next value

def diagramCocone : (stage.diagram A).Cocone (carrierDiagram (A.space stage.tip)) where
  maps a := ⟨fun _ => stage.read A a, fun _ _ => rfl⟩
  compatible step value := stage.read_move A step value

abbrev comparison := (stage.diagramCocone A).factor.component ()

end StageCocone

/-- Exact support for both cubes and their equalities at the proposed
    stage limit, imposed only on the actual evaluated shape. -/
structure Continuous (A : Shape P) : Prop where
  represented : ∀ {d : Nat} (point : (A.space stage.tip).At d),
    ∃ a, ∃ original : (A.space (stage.model a)).At d, (stage.read A a).apply original = point
  equalized : ∀ {a b : D.Stage} {d : Nat}
    (first : (A.space (stage.model a)).At d) (next : (A.space (stage.model b)).At d),
    (stage.read A a).apply first = (stage.read A b).apply next →
      ∃ common, ∃ before : D.reaches a common, ∃ after : D.reaches b common,
        (stage.move A before).apply first = (stage.move A after).apply next

namespace Continuous

variable {stage} {A : Shape P} (continuity : Continuous stage A)

include continuity in
private theorem injective {d : Nat} {first next : ((stage.diagram A).colimitCarrier ()).At d}
    (same : (stage.comparison A).apply first = (stage.comparison A).apply next) : first = next := by
  obtain ⟨a, left, rfl⟩ := (stage.diagram A).represented first
  obtain ⟨b, right, rfl⟩ := (stage.diagram A).represented next
  exact ((stage.diagram A).include_equal_iff left right).mpr (continuity.equalized left right same)

private def choose {d : Nat} (point : (A.space stage.tip).At d) : ((stage.diagram A).colimitCarrier ()).At d :=
  let a := Classical.choose (continuity.represented point)
  let original := Classical.choose (Classical.choose_spec (continuity.represented point))
  (((stage.diagram A).inclusion a).component ()).apply original

private theorem choose_reads {d : Nat} (point : (A.space stage.tip).At d) :
    (stage.comparison A).apply (choose continuity point) = point :=
  Classical.choose_spec (Classical.choose_spec (continuity.represented point))

/-- The comparison is an actual cubical isomorphism out of the existing
    eventual-equality quotient, with the canonical forward map. -/
def iso : Iso ((stage.diagram A).colimitCarrier ()) (A.space stage.tip) where
  forward := stage.comparison A
  backward := {
    apply := choose continuity
    natural point sub := by
      apply injective continuity
      exact ((stage.comparison A).natural (choose continuity point) sub).symm.trans
        ((congrArg (fun original => (A.space stage.tip).restrict original sub) (choose_reads continuity point)).trans
          (choose_reads continuity ((A.space stage.tip).restrict point sub)).symm)}
  backward_forward point := injective continuity (choose_reads continuity ((stage.comparison A).apply point))
  forward_backward := choose_reads continuity

theorem iso_reads_stage {a : D.Stage} {d : Nat} (point : (A.space (stage.model a)).At d) :
    continuity.iso.forward.apply (((stage.diagram A).inclusion a).component () |>.apply point) =
      (stage.read A a).apply point :=
  rfl

end Continuous

section Closure

variable {stage}

theorem continuous_fixed (K : Context.{u}) : Continuous stage (external P K) where
  represented point := ⟨D.start, point, rfl⟩
  equalized {a b _} first next same := by
    obtain ⟨later, left, right⟩ := D.upper a b
    exact ⟨later, left, right, same⟩

theorem continuous_path {A : Shape P} (body : Continuous stage A) : Continuous stage (pathShape A) where
  represented point := body.represented point
  equalized first next same := body.equalized first next same

section Families

variable {J : Type v} (part : J → Shape P) (degree : J → Nat)
  (bounded : D.HasCommonBound J) (entries : ∀ j, Continuous stage (part j))

include bounded entries in
/-- All of the written coordinates, even in different cube degrees,
    can be represented simultaneously at an actual common stage. -/
theorem common_representatives (values : ∀ j, ((part j).space stage.tip).At (degree j)) :
    ∃ common, ∃ source : ∀ j, ((part j).space (stage.model common)).At (degree j),
      ∀ j, (stage.read (part j) common).apply (source j) = values j := by
  let a := fun j => Classical.choose ((entries j).represented (values j))
  let original := fun j => Classical.choose (Classical.choose_spec ((entries j).represented (values j)))
  have exact : ∀ j, (stage.read (part j) (a j)).apply (original j) = values j :=
    fun j => Classical.choose_spec (Classical.choose_spec ((entries j).represented (values j)))
  obtain ⟨common, above⟩ := bounded a
  exact ⟨common, fun j => (stage.move (part j) (above j)).apply (original j),
    fun j => (stage.read_move (part j) (above j) (original j)).trans (exact j)⟩

include bounded entries in
/-- All of the coordinate equalities hold at one later actual stage,
    including for the empty family and noninjective transitions. -/
theorem common_equalizer {a b : D.Stage}
    (first : ∀ j, ((part j).space (stage.model a)).At (degree j))
    (next : ∀ j, ((part j).space (stage.model b)).At (degree j))
    (same : ∀ j, (stage.read (part j) a).apply (first j) = (stage.read (part j) b).apply (next j)) :
    ∃ common, ∃ before : D.reaches a common, ∃ after : D.reaches b common,
      ∀ j, (stage.move (part j) before).apply (first j) = (stage.move (part j) after).apply (next j) := by
  let known := fun j => (entries j).equalized (first j) (next j) (same j)
  let witnesses := fun j => Classical.choose (known j)
  obtain ⟨limit, above⟩ := bounded witnesses
  obtain ⟨both, before, after⟩ := D.upper a b
  obtain ⟨common, covers, coversBoth⟩ := D.upper limit both
  refine ⟨common, D.trans before coversBoth, D.trans after coversBoth, ?_⟩
  intro j
  obtain ⟨left, right, pairEqual⟩ := Classical.choose_spec (known j)
  let step := D.trans (above j) covers
  exact (stage.move_comp (part j) left step (first j)).symm.trans
    ((congrArg ((stage.move (part j) step).apply) pairEqual).trans (stage.move_comp (part j) right step (next j)))

end Families

theorem continuous_product {J : Type u} (part : J → Shape P) (bounded : D.HasCommonBound J)
    (entries : ∀ j, Continuous stage (part j)) : Continuous stage (product part) where
  represented {d} value := by
    obtain ⟨common, original, read⟩ := common_representatives part (fun _ => d) bounded entries value
    exact ⟨common, original, funext read⟩
  equalized {a b d} first next same := by
    obtain ⟨common, before, after, equal⟩ := common_equalizer part (fun _ => d) bounded entries first next
      (fun j => congrFun same j)
    exact ⟨common, before, after, funext equal⟩

/-- Finite product positions only need a checked enumeration of their
    actual index type. -/
theorem finiteBound {J : Type v} {n : Nat} (enumerate : Fin n → J)
    (covers : ∀ j, ∃ slot, enumerate slot = j) : D.HasCommonBound J := by
  intro witnesses
  obtain ⟨common, bound⟩ := D.finite_bound n (fun slot => witnesses (enumerate slot))
  refine ⟨common, fun j => ?_⟩
  obtain ⟨slot, rfl⟩ := covers j
  exact bound slot

section Compatibility

variable {L R A : Shape P} (left : Morphism L A) (right : Morphism R A)
  (first : Continuous stage L) (second : Continuous stage R) (common : Continuous stage A)

include first second common in
theorem continuous_pullback : Continuous stage (pullback left right) where
  represented {d} point := by
    obtain ⟨a, originalL, readsL⟩ := first.represented point.val.1
    obtain ⟨b, originalR, readsR⟩ := second.represented point.val.2
    obtain ⟨base, before, after⟩ := D.upper a b
    let l := (stage.move L before).apply originalL
    let r := (stage.move R after).apply originalR
    have leftRead : (stage.read L base).apply l = point.val.1 := (stage.read_move L before originalL).trans readsL
    have rightRead : (stage.read R base).apply r = point.val.2 := (stage.read_move R after originalR).trans readsR
    have atTip :
        (stage.read A base).apply ((right.map (stage.model base)).apply r) =
          (stage.read A base).apply ((left.map (stage.model base)).apply l) :=
      (congrArg (fun map => map.apply r) (right.natural (stage.leg base))).trans
        ((congrArg (right.map stage.tip).apply rightRead).trans
          (point.property.trans
            (((congrArg (fun map => map.apply l) (left.natural (stage.leg base))).trans
              (congrArg (left.map stage.tip).apply leftRead)).symm)))
    obtain ⟨later, pushR, pushL, equality⟩ := common.equalized
      ((right.map (stage.model base)).apply r) ((left.map (stage.model base)).apply l) atTip
    have tied :
        (right.map (stage.model later)).apply ((stage.move R pushR).apply r) =
           (left.map (stage.model later)).apply ((stage.move L pushL).apply l) :=
      (congrArg (fun map => map.apply r) (right.natural (stage.advance pushR))).symm.trans
        (equality.trans (congrArg (fun map => map.apply l) (left.natural (stage.advance pushL))))
    refine ⟨later, ⟨((stage.move L pushL).apply l, (stage.move R pushR).apply r), tied⟩, ?_⟩
    exact Subtype.ext (Prod.ext ((stage.read_move L pushL l).trans leftRead) ((stage.read_move R pushR r).trans rightRead))
  equalized {a b d} one two same := by
    obtain ⟨firstStage, firstA, firstB, firstEq⟩ := first.equalized one.val.1 two.val.1
      (congrArg (fun val => val.val.1) same)
    obtain ⟨nextStage, nextA, nextB, nextEq⟩ := second.equalized one.val.2 two.val.2
      (congrArg (fun val => val.val.2) same)
    obtain ⟨stageAt, fromFirst, fromNext⟩ := D.upper firstStage nextStage
    have leftSame : (stage.move L (D.trans firstA fromFirst)).apply one.val.1 =
        (stage.move L (D.trans firstB fromFirst)).apply two.val.1 :=
      (stage.move_comp L firstA fromFirst one.val.1).symm.trans
        ((congrArg (stage.move L fromFirst).apply firstEq).trans (stage.move_comp L firstB fromFirst two.val.1))
    have rightSame : (stage.move R (D.trans nextA fromNext)).apply one.val.2 =
        (stage.move R (D.trans nextB fromNext)).apply two.val.2 :=
      (stage.move_comp R nextA fromNext one.val.2).symm.trans
        ((congrArg (stage.move R fromNext).apply nextEq).trans (stage.move_comp R nextB fromNext two.val.2))
    exact ⟨stageAt, D.trans firstA fromFirst, D.trans firstB fromFirst, Subtype.ext (Prod.ext leftSame rightSame)⟩

end Compatibility

section Guards

variable {A : Shape P} {K : Context.{u}} (parameter : Morphism A (external P K))
  (face : CofibrantParameterFace Cofibrations.original K) (body : Continuous stage A)

include body in
theorem continuous_guard : Continuous stage (guardShape A parameter face) where
  represented point := by
    obtain ⟨a, original, reads⟩ := body.represented point.val
    have profile : (parameter.map (stage.model a)).apply original = (parameter.map stage.tip).apply point.val :=
      (congrArg (fun map => map.apply original) (parameter.natural (stage.leg a))).trans
        (congrArg (parameter.map stage.tip).apply reads)
    exact ⟨a, ⟨original, (congrArg (fun point => face.Holds point) profile).mpr point.property⟩, Subtype.ext reads⟩
  equalized first next same := by
    obtain ⟨later, before, after, equal⟩ := body.equalized first.val next.val (congrArg Subtype.val same)
    exact ⟨later, before, after, Subtype.ext equal⟩

end Guards
end Closure
section Syntax

variable (stages : DirectedStages.{z})

/-- Actual arity derivations whose product positions have common stage
    bounds. External dependent tables require separate support. -/
def Bounded : {A : Shape P} → Generated P A → Prop
  | _, .index | _, .total | _, .fixed _ => True
  | _, .paths body => Bounded body
  | _, .products (J := J) _ operands => stages.HasCommonBound J ∧ ∀ j, Bounded (operands j)
  | _, .compatible _ _ first next common => Bounded first ∧ Bounded next ∧ Bounded common
  | _, .table _ _ _ => False
  | _, .guard _ _ body => Bounded body

variable {stage} {A : Shape P} (tree : Generated P A)

/-- Interpret the bounded syntax over the actual model cocone. All
    strict compatibility equations are retained at one common stage. -/
theorem generated_continuity (baseIndex : Continuous stage (indices P))
    (baseTotal : Continuous stage (totals P)) (bound : Bounded D tree) :
    Continuous stage A := by
  induction tree with
  | index => exact baseIndex
  | total => exact baseTotal
  | fixed K => exact continuous_fixed K
  | paths body ih => exact continuous_path (ih bound)
  | products part entries ih => exact continuous_product part bound.1 (fun j => ih j (bound.2 j))
  | compatible left right _ _ _ ihL ihR ihA =>
    exact continuous_pullback left right (ihL bound.1) (ihR bound.2.1) (ihA bound.2.2)
  | table _ _ _ _ => exact False.elim bound
  | guard parameter face _ ih => exact continuous_guard parameter face (ih bound)

variable {S E I : Shape P}

open SignatureNativeArityRelativeIdentities (RequestPart)
open SignatureNativePrefixIdentityInputs (identityArity requestShapes prescribed observed)

private def requestPositions : Fin 3 → RequestPart.{u} :=
  Fin.cases (.endpoint false) (Fin.cases (.endpoint true) (fun _ => .index))

private theorem requestPositions_complete (point : RequestPart.{u}) : ∃ slot, requestPositions slot = point := by
  cases point with
  | endpoint side =>
    cases side
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  | index => exact ⟨2, rfl⟩

/-- The real member-identity arity uses the same three finite positions
    at each actual generalized probe: two ends and the full base line. -/
theorem relative_continuity (over : Morphism E I) (index : Morphism S I) (ends : Bool → Morphism S E)
    (sites : Continuous stage S) (values : Continuous stage E) (base : Continuous stage I) :
    Continuous stage (identityArity over index ends) :=
  continuous_pullback (prescribed index ends) (observed over) sites (continuous_path values)
    (continuous_product (requestShapes E I) (finiteBound requestPositions requestPositions_complete) fun
      | .endpoint _ => values
      | .index => continuous_path base)

end Syntax
end
end NatCubical.Glue.Sections.SignatureNativePrefixArityContinuity
