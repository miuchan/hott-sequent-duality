import CubicalHomotopyFibre

namespace NatCubical.Glue.Sections.RelativeMapHomotopy

open BoundSides (CubeSub Dimension)
open CCHMGeometry (Formula)

private def sweep {d : Nat} (time : Dimension d) : CubeSub (d+1) (d+1) :=
  Fin.cases (.meet (.literal 0 true) (time.subst CubeSub.weaken)) CubeSub.weaken

private theorem sweep_weaken {d : Nat} (time : Dimension d) :
    CubeSub.weaken.thenDo (sweep time) = CubeSub.weaken := rfl

private theorem sweep_natural {d e : Nat} (time : Dimension d) (sub : CubeSub d e) :
    (sweep time).thenDo sub.lift = sub.lift.thenDo (sweep (time.subst sub)) := by
  funext name
  refine Fin.cases ?_ (fun old => ?_) name
  · change Dimension.meet (.literal 0 true) ((time.subst CubeSub.weaken).subst sub.lift) =
      Dimension.meet (.literal 0 true) ((time.subst sub).subst CubeSub.weaken)
    rw [Dimension.subst_compose, weaken_lift, Dimension.subst_compose]
  · change (sub old).subst CubeSub.weaken =
      ((sub old).subst CubeSub.weaken).subst (sweep (time.subst sub))
    rw [Dimension.subst_compose, sweep_weaken]

private theorem sweep_equiv {d : Nat} {first next : CubeSub 1 d} (same : CubeEquivalent first next) :
    CubeEquivalent (sweep (first 0)) (sweep (next 0)) := by
  intro name
  refine Fin.cases ?_ (fun _ _ => rfl) name
  intro valuation
  change ((Formula.atom (0, true)).eval valuation && ((first 0).subst CubeSub.weaken).erase.eval valuation) =
    ((Formula.atom (0, true)).eval valuation && ((next 0).subst CubeSub.weaken).erase.eval valuation)
  exact congrArg (fun value => (Formula.atom (0, true)).eval valuation && value)
    (same.after (CubeSub.weaken : CubeSub d (d+1)) 0 valuation)

private theorem sweep_end {d : Nat} (time : Dimension d) (side : Bool) :
    CubeEquivalent ((sweep time).thenDo (CubeSub.close side))
      (substituteNewest (if side then time else .bottom)) := by
  intro name
  refine Fin.cases ?_ (fun _ _ => rfl) name
  intro valuation
  change (Dimension.meet (if side then .top else .bottom)
    ((time.subst CubeSub.weaken).subst (CubeSub.close side))).erase.eval valuation =
      (if side then time else Dimension.bottom).erase.eval valuation
  rw [Dimension.subst_compose, weaken_close, Dimension.subst_identity]
  cases side <;> simp [Dimension.erase, Formula.eval]

variable {source target : Presheaf.{u}} {context : Presheaf.{v}} {new : Presheaf.{w}}
variable {overSource : Map source context} {overTarget : Map target context}
variable (hom : RelativeMapHomotopy overSource overTarget)
variable (change : Map new context) (position : Map new (representable 1))

private def sweptValue {d : Nat} (value : source.At d) (time : (representable 1).At d) : target.At (d+1) :=
  Quot.lift (fun name => target.restrict (hom.line value) (sweep (name 0)))
    (fun _ _ same => target.congruent _ (sweep_equiv same)) time

private theorem sweptValue_at {d : Nat} (value : source.At d) (time : (representable 1).At d) :
    overTarget.apply (hom.sweptValue value time) = context.restrict (overSource.apply value) CubeSub.weaken := by
  induction time using Quot.ind with
  | mk name =>
    change overTarget.apply (target.restrict (hom.line value) (sweep (name 0))) = _
    rw [← overTarget.natural, hom.lineAt, context.compose, sweep_weaken]

private theorem sweptValue_natural {d e : Nat} (value : source.At d)
    (time : (representable 1).At d) (sub : CubeSub d e) :
    target.restrict (hom.sweptValue value time) sub.lift =
      hom.sweptValue (source.restrict value sub) ((representable 1).restrict time sub) := by
  induction time using Quot.ind with
  | mk name =>
    change target.restrict (target.restrict (hom.line value) (sweep (name 0))) sub.lift =
      target.restrict (hom.line (source.restrict value sub)) (sweep ((name 0).subst sub))
    rw [target.compose, sweep_natural, ← target.compose, hom.natural]

/-- After arbitrary base change, run a homotopy from zero to a natural
    generalized interval position chosen by the new parameter. -/
def alongPosition : RelativeMapHomotopy (overSource.pullbackProjection change)
    (overTarget.pullbackProjection change) where
  line value := ⟨(new.restrict value.val.1 CubeSub.weaken, hom.sweptValue value.val.2 (position.apply value.val.1)), by
    exact (hom.sweptValue_at _ _).trans
      ((congrArg (fun parameter => context.restrict parameter CubeSub.weaken) value.property).trans
        (change.natural value.val.1 CubeSub.weaken))⟩
  lineAt _ := rfl
  natural value sub := Subtype.ext (Prod.ext (restrict_weaken_lift new value.val.1 sub)
    ((hom.sweptValue_natural value.val.2 (position.apply value.val.1) sub).trans
      (congrArg (hom.sweptValue (source.restrict value.val.2 sub)) (position.natural value.val.1 sub))))

private def pulledStart : FamilyMap (overSource.pullbackProjection change)
    (overTarget.pullbackProjection change) (Map.identityMap new) where
  value := ((hom.fibreData false).pull change).forward
  over _ := rfl

private theorem alongPosition_start {d : Nat} (value : (overSource.pullback change).At d) :
    ((hom.alongPosition change position).atEnd false).value.apply value = (hom.pulledStart change).value.apply value := by
  apply Subtype.ext
  apply Prod.ext
  · exact restrict_weaken_close new value.val.1 false
  · change target.restrict (hom.sweptValue value.val.2 (position.apply value.val.1)) (CubeSub.close false) =
      target.restrict (hom.line value.val.2) (CubeSub.close false)
    generalize position.apply value.val.1 = time
    induction time using Quot.ind with
    | mk name =>
      change target.restrict (target.restrict (hom.line value.val.2) (sweep (name 0))) (CubeSub.close false) = _
      rw [target.compose]
      exact target.congruent _ (sweep_end (name 0) false)

theorem alongPosition_finish {d : Nat} (value : (overSource.pullback change).At d) :
    (((hom.alongPosition change position).atEnd true).value.apply value).val.2 = Quot.lift
      (fun name => target.restrict (hom.line value.val.2) (substituteNewest (name 0)))
      (fun _ _ same => target.congruent _ (substituteNewest_equiv (same 0))) (position.apply value.val.1) := by
  change target.restrict (hom.sweptValue value.val.2 (position.apply value.val.1)) (CubeSub.close true) = _
  generalize position.apply value.val.1 = time
  induction time using Quot.ind with
  | mk name =>
    change target.restrict (target.restrict (hom.line value.val.2) (sweep (name 0))) (CubeSub.close true) = _
    rw [target.compose]
    exact target.congruent _ (sweep_end (name 0) true)

/-- Uniform strong fibre extension for the homotopy map at a variable time,
    over any base carrying that time. -/
def extensionAtPosition (ambient : Kan Cofibrations.original overTarget)
    (initial : Data.FibreExtension (data := hom.fibreData false) (cof := Cofibrations.original)) :
    Data.FibreExtension (data := (hom.alongPosition change position).fibreData true)
      (cof := Cofibrations.original) := by
  have start : (hom.alongPosition change position).atEnd false = hom.pulledStart change :=
    FamilyMap.equal_of_value_eq (hom.alongPosition_start change position)
  apply (hom.alongPosition change position).transportedExtension (ambient.baseChange change)
  change Data.FibreExtension (data := Data.fullFibreData ((hom.alongPosition change position).atEnd false))
    (cof := Cofibrations.original)
  rw [start]
  exact initial.pullChange change

end NatCubical.Glue.Sections.RelativeMapHomotopy
