import CubicalSignatureNativeGuardedRankedRules

namespace NatCubical.Glue.Sections.SignatureNativeGuardedRankedStationaryCompletion

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow GuardedRoof diagram pullbackValue_left pullbackValue_right markedPreserved)
open SignatureNativeGuardedChoiceNerve (Object Refinement category forget nerve restrict name)
open SignatureNativeGuardedChoiceProjection (choices stationaryFunctor compareStationary total ordinal lifted rankedProjection projection)
open SignatureNativeGuardedRankedRules (arity ruleAt constant constantArrow realize interpret pathValue_constant)
open SignatureAlgebraMapCubes (forget time)
open SignatureRankedRoofDiagram (DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source target : Model rule) (base : old.Supported D)
  (support : EndpointSupport old entry) (names : Naming entry motion)

private abbrev strictComplete (rank : Nat) := SignatureNativeGuardedStrictStationaryCompletion.complete
  (constant rule rank source) (constant rule rank target) base support names

private abbrev strictUnit (rank : Nat) := SignatureNativeGuardedStrictStationaryCompletion.unit
  (constant rule rank source) (constant rule rank target) base support names

/-- Stationary completion acts on the whole exterior field by taking
    the actual marked pullback of the clocked arity rule. -/
def complete (rank : Nat) : Functor (category source target rank) (category source target rank) :=
  (realize source target).comp ((strictComplete source target base support names rank).comp (interpret source target))

theorem complete_over (rank : Nat) : (complete source target base support names rank).comp (forget rank) =
    (forget rank).comp (stationaryFunctor source target) :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

/-- The literal earlier stationary graph refines each whole cube into
    the completion of that same cube. -/
def unit (rank : Nat) : Transformation (Nerve.identity (category source target rank))
    (complete source target base support names rank) where
  component point := ⟨(compareStationary source target).component point.1,
    ((strictUnit source target base support names rank).component ((realize source target).obj point)).value.preserves⟩
  natural step := Refinement.ext (congrArg Cocycle.Refinement.value
    ((compareStationary source target).natural step.old))

variable {source target} {rank : Nat} (point : Object source target rank)

private abbrev oldPath := old.paths (old.models.id target.old)
private abbrev covered := old.leftMarked (old.models.id target.old)
private abbrev pull := (old.markedPullback point.1.right (oldPath (target := target)).left (covered (target := target))).val.cone
private abbrev field := ((complete source target base support names rank).obj point).2.val.2
private abbrev pathField := (diagram names (Arrow.id target)).apex.value

private theorem field_left : (field base support names point).thenMap (entry.change (pull point).left).value =
    ((arity rule.input rank).change (pull point).left).thenMap point.2.val.2 := by
  let realized := (realize source target).obj point
  let path := diagram names (Arrow.id (constant rule rank target))
  exact pullbackValue_left realized.right path.left (pull point) (markedPreserved base support point.1.right
    (oldPath (target := target)).left (covered (target := target)))

private theorem field_right : (field base support names point).thenMap (entry.change (pull point).right).value =
    ((forget (rule.input.space (pull point).apex) rank).thenMap (rule.input.change (pull point).right)).thenMap (pathField names) := by
  let realized := (realize source target).obj point
  let path := diagram names (Arrow.id (constant rule rank target))
  have reads := pullbackValue_right realized.right path.left (pull point) (markedPreserved base support point.1.right
    (oldPath (target := target)).left (covered (target := target)))
  have clocked := pathValue_constant rule rank (Arrow.id target) names
  exact reads.trans (congrArg ((arity rule.input rank).change (pull point).right).thenMap clocked)

variable {degree : Nat} (sub : CubeSub rank degree)

private theorem restrict_object :
    (restrict sub).obj ((complete source target base support names rank).obj point) =
      (complete source target base support names degree).obj ((restrict sub).obj point) := by
  have sameEarlier : ((restrict sub).obj ((complete source target base support names rank).obj point)).1 =
      ((complete source target base support names degree).obj ((restrict sub).obj point)).1 := rfl
  apply Sigma.ext sameEarlier
  apply heq_of_eq
  apply Subtype.ext
  apply Prod.ext (Subsingleton.elim (α := PUnit.{u+2}) _ _)
  let chart := EndpointSupport.marked old support point.1.right (oldPath (target := target)).left (covered (target := target))
  apply chart.hom_ext
  · exact (congrArg (time (rule.input.space (pull point).apex) sub).thenMap (field_left base support names point)).trans
      (field_left base support names ((restrict sub).obj point)).symm
  · exact (congrArg (time (rule.input.space (pull point).apex) sub).thenMap (field_right base support names point)).trans
      (field_right base support names ((restrict sub).obj point)).symm

theorem restrict_complete : (complete source target base support names rank).comp (restrict sub) =
    (restrict sub).comp (complete source target base support names degree) :=
  Functor.ext_pointwise (fun object => restrict_object base support names object sub)
    (fun {first next} _ => Refinement.heq_of_old (restrict_object base support names first sub)
      (restrict_object base support names next sub) HEq.rfl)

/-- The whole completed roof, including the original earlier
    refinement, is strictly compatible with exterior substitution. -/
def stationaryDiagram : DiagramMap (choices source target) (choices source target) where
  atRank := complete source target base support names
  natural := restrict_complete base support names

theorem unit_restrict : HEq ((restrict sub).map ((unit source target base support names rank).component point))
    ((unit source target base support names degree).component ((restrict sub).obj point)) :=
  Refinement.heq_of_old rfl (restrict_object base support names point sub) HEq.rfl

section Synchronized

variable (source target)

private abbrev Completed := total (stationaryFunctor source target)

/-- Completing the original whole fields gives an actual lift into the
    synchronized stationary projection in every pair of degrees. -/
def lift (length : Nat) : Map (nerve source target length) (Completed source target length) where
  apply {rank} simplex := ⟨Nerve.map (forget rank) simplex,
    ⟨Nerve.map (complete source target base support names rank) simplex,
      congrArg (fun map => Nerve.map map simplex) (complete_over source target base support names rank)⟩⟩
  natural simplex sub := by
    have sameBase : (Nerve.map (forget _) simplex) =
        Nerve.map (forget _) ((nerve source target length).restrict simplex sub) := rfl
    apply Sigma.ext sameBase
    apply heq_of_eq
    apply Subtype.ext
    exact congrArg (fun functor => Nerve.map functor simplex) (restrict_complete base support names sub)

theorem lift_ordinal {m n : Nat} (shape : Nerve.OrdinalMap n m) :
    (lift source target base support names m).thenMap (ordinal (stationaryFunctor source target) shape) =
      (SignatureRankedRoofDiagram.CubicalDiagram.ordinal (choices source target) shape).thenMap
        (lift source target base support names n) := rfl

theorem lift_reads (length : Nat) : (lift source target base support names length).thenMap
    (lifted (stationaryFunctor source target) length) =
      (stationaryDiagram (source := source) (target := target) base support names).nerveMap length := rfl

/-- On the earlier nerve the chosen lift reads the original simplex,
    before applying stationary completion to any of its roof objects. -/
theorem lift_projects (length : Nat) : (lift source target base support names length).thenMap
    (projection (stationaryFunctor source target) length) = rankedProjection length := rfl

/-- In each exterior degree the lift/read composite is homotopic to the
    original nerve by the actual strict graph. The transformation itself
    commutes with exterior substitutions by `unit_restrict`. -/
def comparison (rank : Nat) : Nerve.SimplicialHomotopy (Nerve.identity (category source target rank))
    (complete source target base support names rank) := Nerve.transformationHomotopy (unit source target base support names rank)

private theorem fin2Cases {motive : Fin 2 → Prop}
    (atZero : motive 0) (atOne : motive 1) : ∀ i, motive i :=
  Fin.cases atZero (Fin.cases atOne (fun i => i.elim0))

private def step : (Nerve.ordinal 1).Hom 0 1 := ⟨by decide⟩

private theorem time_cases (probe : Nerve.OrdinalMap 1 1) :
    probe = Nerve.constantTime 1 false ∨ probe = Nerve.constantTime 1 true ∨ probe = Nerve.OrdinalMap.identity 1 := by
  have ext (other : Nerve.OrdinalMap 1 1) (same : ∀ i, probe.value i = other.value i) : probe = other := by
    cases probe
    cases other
    cases funext same
    rfl
  refine fin2Cases (motive := fun first => probe.value 0 = first → _) ?_ ?_ (probe.value 0) rfl
  · intro first
    refine fin2Cases (motive := fun upper => probe.value 1 = upper → _) ?_ ?_ (probe.value 1) rfl
    · intro last
      exact .inl (ext _ (fin2Cases first last))
    · intro last
      exact .inr (.inr (ext _ (fin2Cases first last)))
  · intro first
    have upper : probe.value 1 = 1 := by
      apply Fin.ext
      have order := probe.mono (a := 0) (b := 1) step.down
      rw [first] at order
      change 1 ≤ (probe.value 1).val at order
      change (probe.value 1).val = 1
      have bound : (probe.value 1).val < 2 := (probe.value 1).isLt
      omega
    exact .inr (.inl (ext _ (fin2Cases first upper)))

private theorem comparison_one {rank degree : Nat} (sub : CubeSub rank degree)
    (simplex : Nerve.Simplex (category source target rank) 1) (time : Nerve.OrdinalMap 1 1) :
    Nerve.map (restrict sub) ((comparison source target base support names rank).value simplex time) =
      (comparison source target base support names degree).value (Nerve.map (restrict sub) simplex) time := by
  rcases time_cases time with zero | one | identity
  · rw [zero, (comparison source target base support names rank).atZero,
      (comparison source target base support names degree).atZero]
    rfl
  · rw [one, (comparison source target base support names rank).atOne,
      (comparison source target base support names degree).atOne]
    exact congrArg (fun functor => Nerve.map functor simplex) (restrict_complete base support names sub)
  · subst time
    let before := (comparison source target base support names rank).value simplex (Nerve.OrdinalMap.identity 1)
    let after := (comparison source target base support names degree).value (Nerve.map (restrict sub) simplex) (Nerve.OrdinalMap.identity 1)
    have objects : ∀ i : Fin 2, (restrict sub).obj (before.obj i) = after.obj i :=
      fin2Cases rfl (congrArg (fun functor => functor.obj (simplex.obj 1)) (restrict_complete base support names sub))
    apply Functor.ext_pointwise objects
    intro a b edge
    refine fin2Cases (motive := fun a => ∀ (b : Fin 2) (edge : (Nerve.ordinal 1).Hom a b),
      HEq ((Nerve.map (restrict sub) before).map edge) (after.map edge)) ?_ ?_ a b edge
    · refine fin2Cases (motive := fun b => ∀ edge : (Nerve.ordinal 1).Hom 0 b, HEq ((Nerve.map (restrict sub) before).map edge) (after.map edge)) ?_ ?_
      · intro e
        exact Refinement.heq_of_old (objects 0) (objects 0) HEq.rfl
      · intro e
        exact Refinement.heq_of_old (objects 0) (objects 1) HEq.rfl
    · refine fin2Cases (motive := fun b => ∀ edge : (Nerve.ordinal 1).Hom 1 b, HEq ((Nerve.map (restrict sub) before).map edge) (after.map edge)) ?_ ?_
      · intro e
        exact (show ¬ (1 : Fin 2) ≤ 0 by decide) e.down |>.elim
      · intro e
        exact Refinement.heq_of_old (objects 1) (objects 1) HEq.rfl

private def edgeShape {n : Nat} {a b : (Nerve.ordinal n).Obj} (edge : (Nerve.ordinal n).Hom a b) :
    Nerve.OrdinalMap 1 n where
  value i := if i.val = 0 then a else b
  mono {i j} before := by
    refine fin2Cases (motive := fun i => ∀ j : Fin 2, i ≤ j →
      (if i.val = 0 then a else b) ≤ (if j.val = 0 then a else b)) ?_ ?_ i j before
    · refine fin2Cases (motive := fun j => (0 : Fin 2) ≤ j → a ≤ (if j.val = 0 then a else b)) ?_ ?_
      · exact fun _ => Nat.le_refl _
      · exact fun _ => edge.down
    · refine fin2Cases (motive := fun j => (1 : Fin 2) ≤ j → b ≤ (if j.val = 0 then a else b)) ?_ ?_
      · exact fun impossible => ((show ¬ (1 : Fin 2) ≤ 0 by decide) impossible).elim
      · exact fun _ => Nat.le_refl _

private theorem arrow_read {C : PrincipalMatching.SortCategory} {first next : Nerve.Simplex C 1} (same : first = next) :
    HEq (first.map step) (next.map step) := same ▸ HEq.rfl

/-- The actual simplicial homotopy of the stationary comparison commutes
    with every exterior substitution, in every ordinal degree. -/
theorem comparison_restrict {length rank degree : Nat} (sub : CubeSub rank degree)
    (simplex : Nerve.Simplex (category source target rank) length) (time : Nerve.OrdinalMap length 1) :
    Nerve.map (restrict sub) ((comparison source target base support names rank).value simplex time) =
      (comparison source target base support names degree).value (Nerve.map (restrict sub) simplex) time := by
  let before := comparison source target base support names rank
  let after := comparison source target base support names degree
  have objects (i : Fin (length + 1)) : (restrict sub).obj ((before.value simplex time).obj i) =
      (after.value (Nerve.map (restrict sub) simplex) time).obj i := by
    change (restrict sub).obj (if (if (time.value i).val = 0 then false else true) then
      (complete source target base support names rank).obj (simplex.obj i) else simplex.obj i) =
      if (if (time.value i).val = 0 then false else true) then
        (complete source target base support names degree).obj ((restrict sub).obj (simplex.obj i)) else (restrict sub).obj (simplex.obj i)
    split
    · rfl
    · exact congrArg (fun f => f.obj (simplex.obj i)) (restrict_complete base support names sub)
  apply Functor.ext_pointwise objects
  intro a b edge
  let shape := edgeShape edge
  have oldFace := before.natural simplex time shape
  have newFace := after.natural (Nerve.map (restrict sub) simplex) time shape
  have agrees := (congrArg (Nerve.map (restrict sub)) oldFace).symm.trans
    ((comparison_one source target base support names sub (Nerve.restrict simplex shape) (shape.comp time)).trans newFace)
  exact arrow_read agrees

end Synchronized

section Zero

variable (source target)

private abbrev strictOriginal := SignatureNativeGuardedStrictStationaryCompletion.complete source target base support names

private theorem complete_zero_object (roof : GuardedRoof source target) :
    (complete source target base support names 0).obj (name.obj roof) =
      name.obj ((strictOriginal source target base support names).obj roof) := by
  let point := (name (source := source) (target := target)).obj roof
  let cone := pull point
  let older := oldPath (target := target)
  let selected := markedPreserved base support roof.right.old older.left (covered (target := target))
  let chart := EndpointSupport.marked old support roof.right.old older.left (covered (target := target))
  let drop := forget (rule.input.space cone.apex) 0
  let guarded := diagram names (Arrow.id target)
  have sameEarlier : ((complete source target base support names 0).obj point).1 =
      (name.obj ((strictOriginal source target base support names).obj roof)).1 := rfl
  apply Sigma.ext sameEarlier
  apply heq_of_eq
  apply Subtype.ext
  apply Prod.ext (Subsingleton.elim (α := PUnit.{u+2}) _ _)
  apply chart.hom_ext
  · exact (field_left base support names point).trans
      (congrArg drop.thenMap (pullbackValue_left roof.right guarded.left cone selected)).symm
  · exact (field_right base support names point).trans
      (congrArg drop.thenMap (pullbackValue_right roof.right guarded.left cone selected)).symm

/-- The arbitrary-rank construction is exactly the previously defined
    strict stationary completion at rank zero, even on nonthin fields. -/
theorem complete_zero : (name (source := source) (target := target)).comp (complete source target base support names 0) =
    (strictOriginal source target base support names).comp name :=
  Functor.ext_pointwise (complete_zero_object source target base support names)
    (fun {first next} _ => Refinement.heq_of_old (complete_zero_object source target base support names first)
      (complete_zero_object source target base support names next) HEq.rfl)

end Zero

end
end NatCubical.Glue.Sections.SignatureNativeGuardedRankedStationaryCompletion
