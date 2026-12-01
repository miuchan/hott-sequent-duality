import CubicalScheduledCircleSystems
import CubicalRecursiveCircleTypedCongruence

namespace NatCubical.Glue.Sections.FreeCircleInterpretation

open BoundSides (CubeSub Dimension Profile Covers profileDimension signed liftProfile pullCube)
open NatCubical.DependentVectors (CircleAtom CircleAtomEq ForcesCircleEndpoint)
open NatCubical.DependentVectors.RecursiveCircle
  (Expr Rows SystemTyped SystemEq SystemEquation systemTyped_hcomp_iff systemTyped_reindex line_lt_box endpoint_lt_box)
open ScheduledCircleMotive (Methods Outcome)
open ScheduledCircleSystems (WholeRow TableNode WholeOverlap systemExtent systemExtent_iff gluedWall gluedWall_onRow)
open CCHMGeometry (Consistent)
open SimpleFunctions (ChartImage)

universe u

/-- Forcing a literal profile in the generalized cube is equivalent
to its signed substitution being visible on the empty chart. -/
theorem force_iff (profile : Profile d) (sub : CubeSub d e) :
    (Extent.formula (profileDimension profile)).holds sub ↔ ChartImage sub profile [] := by
  rw [Extent.formula_holds, Dimension.erase_subst, BoundSides.profileDimension_erase]
  exact BoundSides.pullCube_coverage sub profile []

private theorem empty_clause {profile : Profile d} (cover : Covers [] profile) : profile = [] := by
  cases profile with
  | nil => rfl
  | cons first rest => exact False.elim (by have h := cover first List.mem_cons_self; cases h)

theorem forces_append {left right : Profile d} {sub : CubeSub d e}
    (a : ChartImage sub left []) (b : ChartImage sub right []) : ChartImage sub (left ++ right) [] := by
  obtain ⟨p, inside, cover⟩ := b
  have empty := empty_clause cover
  subst p
  exact BoundSides.pullCube_append_coverage sub a inside

theorem forcing_image_lift {chart : Profile d} {sub : CubeSub d e}
    (forced : ChartImage sub chart []) : ChartImage sub.lift (liftProfile chart) [] :=
  BoundSides.pullCube_lift_coverage sub forced

theorem forcing_compose {chart : Profile d} {sub : CubeSub d e} (forced : ChartImage sub chart [])
    (probe : CubeSub e f) : ChartImage (sub.thenDo probe) chart [] :=
  (force_iff chart (sub.thenDo probe)).mp
    ((Extent.formula (profileDimension chart)).stable ((force_iff chart sub).mpr forced) probe)

private theorem endpoint_map {argument : Dimension d} {side : Bool}
    (proof : ForcesCircleEndpoint [] argument side) :
    CubeEquivalent (fun _ : Fin 1 => argument)
      ((CubeSub.close side : CubeSub 1 0).thenDo (Fin.elim0 : CubeSub 0 d)) := by
  obtain ⟨clause, listed, cover⟩ := proof
  have empty := empty_clause cover
  subst clause
  have occurs : [] ∈ (argument.signed side).erase.clauses := by
    rw [Dimension.erase_clauses]
    exact List.mem_map.mpr ⟨[], listed, rfl⟩
  have on (v : CCHMGeometry.Literal → Bool) : (argument.signed side).erase.eval v = true :=
    (CCHMGeometry.eval_iff_clause v _).mpr ⟨[], occurs, fun _ impossible => nomatch impossible⟩
  intro i valuation
  have unique : i = 0 := Fin.ext (by have bound := i.isLt; omega)
  subst i
  cases side with
  | false =>
    change argument.erase.eval valuation = false
    have other := on (fun l => !valuation (CCHMGeometry.opposite l))
    change argument.neg.erase.eval (fun l => !valuation (CCHMGeometry.opposite l)) = true at other
    rw [Dimension.erase_neg, CCHMGeometry.eval_neg] at other
    have vals : (fun l => !(!(valuation (CCHMGeometry.opposite (CCHMGeometry.opposite l))))) = valuation := by
      funext l
      rcases l with ⟨name, sign⟩
      cases sign <;> simp [CCHMGeometry.opposite]
    change (!(argument.erase.eval (fun l => !(!(valuation (CCHMGeometry.opposite (CCHMGeometry.opposite l))))))) = true at other
    rw [vals] at other
    cases value : argument.erase.eval valuation <;> simp_all
  | true =>
    change argument.erase.eval valuation = true
    exact on valuation

theorem atom_points_sound {circle motive : Presheaf.{u}} {over : Map motive circle}
    (methods : Methods over) {left right : CircleAtom d} (same : CircleAtomEq [] left right) :
    methods.atomValue left = methods.atomValue right := by
  have general {chart : Profile d} {left right : CircleAtom d} (same : CircleAtomEq chart left right)
      (empty : chart = []) : methods.atomValue left = methods.atomValue right := by
    induction same with
    | refl _ => rfl
    | @endpoint dimension side full =>
      rw [empty] at full
      change motive.restrict methods.loopMethod (fun _ => dimension) =
        motive.restrict methods.baseMethod Fin.elim0
      exact (motive.congruent _ (endpoint_map full)).trans
        ((motive.compose methods.loopMethod (CubeSub.close side) Fin.elim0).symm.trans
          (congrArg (fun value => motive.restrict value Fin.elim0) (methods.endpoints side)))
    | empty contradiction _ _ =>
      rw [empty] at contradiction
      exact False.elim (contradiction (by intro _ invalid; cases invalid))
    | symm _ ih => exact ih.symm
    | trans _ _ ihBoth ihNext => exact ihBoth.trans ihNext
  exact general same rfl

theorem atom_probe_sound {circle motive : Presheaf.{u}} {over : Map motive circle} (methods : Methods over)
    {chart : Profile d} {left right : CircleAtom d} (same : CircleAtomEq chart left right)
    (sub : CubeSub d e) (active : ChartImage sub chart []) :
    motive.restrict (methods.atomValue left) sub = motive.restrict (methods.atomValue right) sub :=
  (methods.atomNatural left sub).trans
    ((atom_points_sound methods (same.reindex sub active)).trans (methods.atomNatural right sub).symm)

abbrev terminal : Presheaf.{u} where
  At _ := PUnit
  restrict _ _ := PUnit.unit
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

abbrev forget (circle : Presheaf.{u}) : Map circle terminal := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

variable {circle motive : Presheaf.{u}} {over : Map motive circle}

/-- Either model may have arbitrary chosen CCHM composition. The
dependent model need not be a reified finite code language. -/
structure Model (over : Map motive circle) where
  circleKan : Kan Cofibrations.original (forget circle)
  motiveKan : Kan Cofibrations.original over
  methods : Methods over

variable (model : Model over)

structure Compatible (cap : Outcome over d) (rows : List (WholeRow motive d)) : Prop where
  overlap : WholeOverlap rows
  lower : ∀ row ∈ rows, ∀ {e} (sub : CubeSub d e), row.face.holds sub →
    motive.restrict (motive.restrict row.line sub.lift) (CubeSub.close false) = motive.restrict cap.value sub

def node {cap : Outcome over d} {rows : List (WholeRow motive d)} (valid : Compatible cap rows) :
    TableNode over (forget circle) cap rows :=
  ⟨PUnit.unit, rfl, valid.overlap, fun _ _ _ _ _ => rfl, valid.lower⟩

namespace Model

/-- Finite recursive interpretation with a total failure branch for
unchecked syntax. An accepted typed tree never takes that branch. -/
noncomputable def evaluate : Nat → {d : Nat} → Expr d → Outcome over d
  | 0, _, _ => model.methods.atomOutcome .base
  | _+1, _, .atom atom => model.methods.atomOutcome atom
  | fuel+1, _, .hcomp cap rows =>
    let base := evaluate fuel cap
    let written := rows.entries.map (fun row => (⟨profileDimension row.1, (evaluate fuel row.2).value⟩ : WholeRow motive _))
    letI := Classical.propDecidable (Compatible base written)
    if proof : Compatible base written then (node proof).outcome model.circleKan model.motiveKan else base

noncomputable def fields (fuel : Nat) (rows : Rows d) : List (WholeRow motive d) :=
  rows.entries.map (fun row => ⟨profileDimension row.1, (model.evaluate fuel row.2).value⟩)

theorem evaluate_hcomp (fuel : Nat) (cap : Expr d) (rows : Rows d)
    (valid : Compatible (model.evaluate fuel cap) (model.fields fuel rows)) :
    model.evaluate (fuel+1) (.hcomp cap rows) = (node valid).outcome model.circleKan model.motiveKan := by
  simp only [evaluate, fields] at *
  erw [dite_eq_left valid]

/-- The finite side checker suffices once the lower-height readings
have their substitution and cover equations. There are no per-box
semantic boundary hypotheses in this construction. -/
theorem buildCompatible (fuel : Nat) (cap : Expr d) (rows : Rows d)
    (typed : SystemTyped (.hcomp cap rows))
    (naturality : ∀ {f g} (term : Expr f), SystemTyped term → term.height < (Expr.hcomp cap rows).height →
      ∀ (sub : CubeSub f g), motive.restrict (model.evaluate fuel term).value sub =
        (model.evaluate fuel (term.reindex sub)).value)
    (extensionality : ∀ {f g} {left right : Expr f}, SystemTyped left → SystemTyped right →
      left.height < (Expr.hcomp cap rows).height → right.height < (Expr.hcomp cap rows).height →
      ∀ {chart : Profile f}, SystemEq chart left right → (sub : CubeSub f g) → ChartImage sub chart [] →
        motive.restrict (model.evaluate fuel left).value sub = motive.restrict (model.evaluate fuel right).value sub) :
    Compatible (model.evaluate fuel cap) (model.fields fuel rows) := by
  obtain ⟨⟨typedCap, sides⟩, overlap⟩ := (systemTyped_hcomp_iff _ _).mp typed
  constructor
  · intro first inFirst next inNext e sub leftActive rightActive
    obtain ⟨l, listedL, rfl⟩ := List.mem_map.mp inFirst
    obtain ⟨r, listedR, rfl⟩ := List.mem_map.mp inNext
    have a := (force_iff l.1 sub).mp leftActive
    have b := (force_iff r.1 sub).mp rightActive
    exact extensionality (sides l listedL).1.1 (sides r listedR).1.1 (line_lt_box listedL) (line_lt_box listedR)
      (overlap l listedL r listedR) sub.lift (forcing_image_lift (forces_append a b))
  · intro row listed e sub active
    obtain ⟨written, member, rfl⟩ := List.mem_map.mp listed
    have side := sides written member
    have equation := extensionality typedCap side.1.2.1
      (Nat.lt_succ_of_le (Nat.le_max_left _ _)) (endpoint_lt_box member false) side.2 sub
      ((force_iff written.1 sub).mp active)
    exact (Box.end_restrict (model.evaluate fuel written.2).value sub false).symm.trans
      ((congrArg (fun value => motive.restrict value sub)
        (naturality written.2 side.1.1 (line_lt_box member) (CubeSub.close false))).trans equation.symm)

/-- Pointwise agreement of two checked tables, allowing distinct
guard presentations of the same semantic box. -/
theorem nodes_eq {left next : Outcome over d} {a b : List (WholeRow motive d)}
    (first : TableNode over (forget circle) left a) (second : TableNode over (forget circle) next b)
    (cap : left.value = next.value) (extent : systemExtent a = systemExtent b)
    (rows : ∀ {e} (sub : CubeSub d e) (x : WholeRow motive d) (_ : x ∈ a)
      (y : WholeRow motive d) (_ : y ∈ b), x.face.holds sub → y.face.holds sub →
      motive.restrict x.line sub.lift = motive.restrict y.line sub.lift) :
    (first.outcome model.circleKan model.motiveKan).value =
      (second.outcome model.circleKan model.motiveKan).value := by
  have wall {e} (sub : CubeSub d e) (p : (systemExtent a).holds sub) (q : (systemExtent b).holds sub) :
      (gluedWall a first.overlap).value sub p = (gluedWall b second.overlap).value sub q := by
    obtain ⟨x, listed, visible⟩ := (systemExtent_iff a sub).mp p
    obtain ⟨y, kept, enabled⟩ := (systemExtent_iff b sub).mp q
    exact (gluedWall_onRow first.overlap listed sub visible p).trans
      ((rows sub x listed y kept visible enabled).trans (gluedWall_onRow second.overlap kept sub enabled q).symm)
  have boxes : first.baseBox = second.baseBox := by
    apply Box.ext_components
    · rfl
    · exact extent
    · exact left.atBase.symm.trans ((congrArg over.apply cap).trans next.atBase)
    · intro e sub p q
      exact congrArg over.apply (wall sub p q)
  have filler :
      model.circleKan.cchmFilling.fill first.baseBox (ScheduledCircleSystems.systemExtent_allowed a) =
        model.circleKan.cchmFilling.fill second.baseBox (ScheduledCircleSystems.systemExtent_allowed b) := by
    have chooseEqual {old new : Box (forget circle) d} (eq : old = new)
        (left : Cofibrations.original.allows old.extent) (right : Cofibrations.original.allows new.extent) :
        model.circleKan.cchmFilling.fill old left = model.circleKan.cchmFilling.fill new right := by
      subst new
      rfl
    exact chooseEqual boxes _ _
  apply model.motiveKan.compose_equal
  apply Box.ext_components filler extent cap
  exact fun sub p q => wall sub p q

private noncomputable def entry (fuel : Nat) (row : Profile d × Expr (d+1)) : WholeRow motive d :=
  ⟨profileDimension row.1, (model.evaluate fuel row.2).value⟩

private theorem fieldExtent (fuel : Nat) (rows : Rows d) (sub : CubeSub d e) :
    (systemExtent (model.fields fuel rows)).holds sub ↔
      NatCubical.DependentVectors.RecursiveCircle.hasGuard (rows.reindex sub) [] := by
  rw [systemExtent_iff, NatCubical.DependentVectors.RecursiveCircle.hasGuard]
  constructor
  · rintro ⟨row, listed, active⟩
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp listed
    obtain ⟨guard, fromGuard, full⟩ := (force_iff old.1 sub).mp active
    refine ⟨(guard, old.2.reindex sub.lift), ?_, full⟩
    rw [Rows.reindexed_entries]
    exact List.mem_flatMap.mpr ⟨old, mem, List.mem_map.mpr ⟨guard, fromGuard, rfl⟩⟩
  · rintro ⟨row, listed, active⟩
    rw [Rows.reindexed_entries] at listed
    obtain ⟨old, mem, origin⟩ := List.mem_flatMap.mp listed
    obtain ⟨guard, fromGuard, rfl⟩ := List.mem_map.mp origin
    exact ⟨entry model fuel old, List.mem_map.mpr ⟨old, mem, rfl⟩,
      (force_iff old.1 sub).mpr ⟨guard, fromGuard, active⟩⟩

private theorem tableExtent (fuel : Nat) (rows : Rows d) (sub : CubeSub d e) :
    systemExtent ((model.fields fuel rows).map (WholeRow.pull · sub)) =
      systemExtent (model.fields fuel (rows.reindex sub)) := by
  rw [← ScheduledCircleSystems.systemExtent_pull]
  apply Extent.ext_holds
  intro f probe
  change (systemExtent (model.fields fuel rows)).holds (sub.thenDo probe) ↔ _
  rw [model.fieldExtent, model.fieldExtent]
  constructor
  · rintro ⟨row, listed, active⟩
    rw [Rows.reindexed_entries] at listed
    obtain ⟨prior, mem, near⟩ := List.mem_flatMap.mp listed
    obtain ⟨found, seen, rfl⟩ := List.mem_map.mp near
    obtain ⟨mid, hit, last, hLast, force⟩ :=
      (BoundSides.pullCube_compose_coverage sub probe prior.1 []).mp ⟨found, seen, active⟩
    exact ⟨(last, (prior.2.reindex sub.lift).reindex probe.lift), by
      rw [Rows.reindexed_entries]
      refine List.mem_flatMap.mpr ⟨(mid, prior.2.reindex sub.lift), ?_,
        List.mem_map.mpr ⟨last, hLast, rfl⟩⟩
      rw [Rows.reindexed_entries]
      exact List.mem_flatMap.mpr ⟨prior, mem, List.mem_map.mpr ⟨mid, hit, rfl⟩⟩, force⟩
  · rintro ⟨row, listed, active⟩
    rw [Rows.reindexed_entries] at listed
    obtain ⟨mid, mem, near⟩ := List.mem_flatMap.mp listed
    obtain ⟨found, seen, rfl⟩ := List.mem_map.mp near
    rw [Rows.reindexed_entries] at mem
    obtain ⟨prior, old, origin⟩ := List.mem_flatMap.mp mem
    obtain ⟨guard, hit, rfl⟩ := List.mem_map.mp origin
    obtain ⟨last, hLast, force⟩ := (BoundSides.pullCube_compose_coverage sub probe prior.1 []).mpr
      ⟨guard, hit, found, seen, active⟩
    exact ⟨(last, prior.2.reindex (sub.thenDo probe).lift), by
      rw [Rows.reindexed_entries]
      exact List.mem_flatMap.mpr ⟨prior, old, List.mem_map.mpr ⟨last, hLast, rfl⟩⟩, force⟩

private theorem field_reindex_sound (fuel : Nat) (rows : Rows d) (sub : CubeSub d e)
    (compat : Compatible cap (model.fields fuel rows))
    (child : ∀ row ∈ rows.entries, motive.restrict (model.evaluate fuel row.2).value sub.lift =
      (model.evaluate fuel (row.2.reindex sub.lift)).value)
    (probe : CubeSub e f) (left : WholeRow motive e) (written : left ∈ (model.fields fuel rows).map (WholeRow.pull · sub))
    (next : WholeRow motive e) (fresh : next ∈ model.fields fuel (rows.reindex sub))
    (onLeft : left.face.holds probe) (onNext : next.face.holds probe) :
    motive.restrict left.line probe.lift = motive.restrict next.line probe.lift := by
  obtain ⟨first, member, rfl⟩ := List.mem_map.mp written
  obtain ⟨a, memA, rfl⟩ := List.mem_map.mp member
  obtain ⟨next, found, rfl⟩ := List.mem_map.mp fresh
  rw [Rows.reindexed_entries] at found
  obtain ⟨b, memB, origin⟩ := List.mem_flatMap.mp found
  obtain ⟨chart, hit, rfl⟩ := List.mem_map.mp origin
  have activeA : (Extent.formula (profileDimension a.1)).holds (sub.thenDo probe) := by
    change (Extent.formula ((profileDimension a.1).subst sub)).holds probe at onLeft
    rw [← Extent.formula_pull] at onLeft
    exact onLeft
  have activeB : (Extent.formula (profileDimension b.1)).holds (sub.thenDo probe) :=
    (force_iff _ _).mpr ((BoundSides.pullCube_compose_coverage sub probe b.1 []).mpr
      (by obtain ⟨last, listed, force⟩ := (force_iff chart probe).mp onNext
          exact ⟨chart, hit, last, listed, force⟩))
  have same := compat.overlap (entry model fuel a) (List.mem_map.mpr ⟨a, memA, rfl⟩)
    (entry model fuel b) (List.mem_map.mpr ⟨b, memB, rfl⟩) (sub.thenDo probe) activeA activeB
  change motive.restrict (motive.restrict (model.evaluate fuel a.2).value sub.lift) probe.lift =
    motive.restrict (model.evaluate fuel (b.2.reindex sub.lift)).value probe.lift
  rw [← child b memB, motive.compose, motive.compose, CubeSub.lift_compose]
  exact same

structure FuelLaws (fuel : Nat) : Prop where
  natural : ∀ {d e} (term : Expr d), SystemTyped term → term.height ≤ fuel →
    ∀ sub : CubeSub d e, motive.restrict (model.evaluate fuel term).value sub =
      (model.evaluate fuel (term.reindex sub)).value
  respects : ∀ {d e} {left right : Expr d}, SystemTyped left → SystemTyped right →
    left.height ≤ fuel → right.height ≤ fuel → ∀ {chart : Profile d}, SystemEq chart left right →
    ∀ sub : CubeSub d e, ChartImage sub chart [] →
      motive.restrict (model.evaluate fuel left).value sub = motive.restrict (model.evaluate fuel right).value sub

private theorem cap_lt (cap : Expr d) (rows : Rows d) : cap.height < (Expr.hcomp cap rows).height :=
  Nat.lt_succ_of_le (Nat.le_max_left _ _)

private theorem FuelLaws.compatible {fuel} (laws : model.FuelLaws fuel) (cap : Expr d) (rows : Rows d)
    (typed : SystemTyped (.hcomp cap rows)) (budget : (Expr.hcomp cap rows).height ≤ fuel+1) :
    Compatible (model.evaluate fuel cap) (model.fields fuel rows) :=
  model.buildCompatible fuel cap rows typed
    (fun t checked smaller sub => laws.natural t checked (by omega) sub)
    (by
      intro f g left right a b ha hb chart side sub active
      exact laws.respects a b (by omega) (by omega) side sub active)

private theorem successor_natural {fuel} (laws : model.FuelLaws fuel) (term : Expr d)
    (typed : SystemTyped term) (budget : term.height ≤ fuel+1) (sub : CubeSub d e) :
    motive.restrict (model.evaluate (fuel+1) term).value sub =
      (model.evaluate (fuel+1) (term.reindex sub)).value := by
  cases term with
  | atom constructor => exact model.methods.atomNatural constructor sub
  | hcomp cap rows =>
    let old := FuelLaws.compatible model laws cap rows typed budget
    have freshBudget : (Expr.hcomp (cap.reindex sub) (rows.reindex sub)).height ≤ fuel+1 :=
      Nat.le_trans (Expr.reindex_height (.hcomp cap rows) sub) budget
    let fresh := FuelLaws.compatible model laws (cap.reindex sub) (rows.reindex sub)
      (systemTyped_reindex (.hcomp cap rows) typed sub) freshBudget
    change motive.restrict (model.evaluate (fuel+1) (.hcomp cap rows)).value sub =
      (model.evaluate (fuel+1) (.hcomp (cap.reindex sub) (rows.reindex sub))).value
    have typedFields := (systemTyped_hcomp_iff cap rows).mp typed
    have caps := laws.natural cap typedFields.1.1 (by have := cap_lt cap rows; omega) sub
    rw [model.evaluate_hcomp fuel cap rows old,
      model.evaluate_hcomp fuel (cap.reindex sub) (rows.reindex sub) fresh]
    exact ((node old).outcome_natural model.circleKan model.motiveKan sub).trans
      (model.nodes_eq ((node old).pull sub) (node fresh) caps (model.tableExtent fuel rows sub)
        (model.field_reindex_sound fuel rows sub old (fun row listed =>
          laws.natural row.2 (typedFields.1.2 row listed).1.1
            (by have := line_lt_box (cap := cap) listed; omega) sub.lift)))

private theorem noneForces (sub : CubeSub d e) : ChartImage sub ([] : Profile d) [] :=
  (force_iff [] sub).mp (by rfl)

private theorem consistentEmpty : Consistent (signed ([] : Profile d)) := by
  intro _ impossible
  cases impossible

private theorem root_hcomp {fuel} (laws : model.FuelLaws fuel)
    {leftCap rightCap : Expr d} {leftRows rightRows : Rows d}
    (leftTyped : SystemTyped (.hcomp leftCap leftRows)) (rightTyped : SystemTyped (.hcomp rightCap rightRows))
    (a : (Expr.hcomp leftCap leftRows).height ≤ fuel+1) (b : (Expr.hcomp rightCap rightRows).height ≤ fuel+1)
    (caps : SystemEq [] leftCap rightCap)
    (cover : NatCubical.DependentVectors.RecursiveCircle.SameExtent [] leftRows rightRows)
    (cross : ∀ l ∈ leftRows.entries, ∀ r ∈ rightRows.entries,
      SystemEq (liftProfile (([] ++ l.1) ++ r.1)) l.2 r.2) :
    (model.evaluate (fuel+1) (.hcomp leftCap leftRows)).value =
      (model.evaluate (fuel+1) (.hcomp rightCap rightRows)).value := by
  let first := FuelLaws.compatible model laws leftCap leftRows leftTyped a
  let last := FuelLaws.compatible model laws rightCap rightRows rightTyped b
  rw [model.evaluate_hcomp fuel leftCap leftRows first, model.evaluate_hcomp fuel rightCap rightRows last]
  apply model.nodes_eq (node first) (node last)
  · have same := laws.respects
      ((systemTyped_hcomp_iff _ _).mp leftTyped).1.1 ((systemTyped_hcomp_iff _ _).mp rightTyped).1.1
      (by have := cap_lt leftCap leftRows; omega) (by have := cap_lt rightCap rightRows; omega)
      caps CubeSub.identity (noneForces CubeSub.identity)
    rw [motive.identity, motive.identity] at same
    exact same
  · apply Extent.ext_holds
    intro e sub
    rw [model.fieldExtent, model.fieldExtent]
    exact (NatCubical.DependentVectors.RecursiveCircle.sameExtent_iff_profiles _ _ _).mp
      (cover.reindex sub (noneForces sub)) [] consistentEmpty (fun _ impossible => impossible)
  · intro e sub l inL r inR active visible
    obtain ⟨l, listedL, rfl⟩ := List.mem_map.mp inL
    obtain ⟨r, listedR, rfl⟩ := List.mem_map.mp inR
    have typedL := ((systemTyped_hcomp_iff _ _).mp leftTyped).1.2 l listedL
    have typedR := ((systemTyped_hcomp_iff _ _).mp rightTyped).1.2 r listedR
    exact laws.respects typedL.1.1 typedR.1.1
      (by have := line_lt_box (cap := leftCap) listedL; omega)
      (by have := line_lt_box (cap := rightCap) listedR; omega)
      (cross l listedL r listedR) sub.lift
      (forcing_image_lift (forces_append ((force_iff l.1 sub).mp active) ((force_iff r.1 sub).mp visible)))

private theorem root_sound {fuel} (laws : model.FuelLaws fuel) {left right : Expr d}
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right)
    (a : left.height ≤ fuel+1) (b : right.height ≤ fuel+1) (same : SystemEq [] left right) :
    (model.evaluate (fuel+1) left).value = (model.evaluate (fuel+1) right).value := by
  cases same with
  | empty impossible => exact False.elim (impossible consistentEmpty)
  | atom same => exact atom_points_sound model.methods same
  | hcomp caps extent lines => exact model.root_hcomp laws leftTyped rightTyped a b caps extent lines

private theorem height_positive (term : Expr d) : 0 < term.height := by cases term <;> simp [Expr.height]

/-- Simultaneous bounded induction on the free syntax. Composition
validity, signed naturality and equality on guards follow together. -/
theorem fuelLaws (fuel : Nat) : model.FuelLaws fuel := by
  induction fuel with
  | zero =>
    constructor
    · intro _ _ term _ impossible
      exact False.elim ((Nat.not_le_of_lt (height_positive term)) impossible)
    · intro _ _ left _ _ _ impossible
      exact False.elim ((Nat.not_le_of_lt (height_positive left)) impossible)
  | succ fuel ih =>
    refine ⟨fun term checked budget sub => model.successor_natural ih term checked budget sub, ?_⟩
    intro d e left right leftTyped rightTyped a b chart same sub active
    exact (model.successor_natural ih left leftTyped a sub).trans
      ((model.root_sound ih (systemTyped_reindex _ leftTyped sub) (systemTyped_reindex _ rightTyped sub)
        (Nat.le_trans (Expr.reindex_height _ sub) a) (Nat.le_trans (Expr.reindex_height _ sub) b)
        (same.reindex sub active)).trans (model.successor_natural ih right rightTyped b sub).symm)

private theorem equalOutcome {left next : Outcome over d} (value : left.value = next.value) : left = next := by
  have base := left.atBase.symm.trans ((congrArg over.apply value).trans next.atBase)
  cases left
  cases next
  cases value
  cases base
  rfl

private theorem nodeData_eq {a b : Outcome over d} {left right : List (WholeRow motive d)}
    (cap : a = b) (rows : left = right) (first : Compatible a left) (next : Compatible b right) :
    (node first).outcome model.circleKan model.motiveKan =
      (node next).outcome model.circleKan model.motiveKan := by
  subst b
  subst right
  rfl

theorem budget_step (fuel : Nat) (term : Expr d) (typed : SystemTyped term) (enough : term.height ≤ fuel) :
    model.evaluate fuel term = model.evaluate (fuel+1) term := by
  induction fuel generalizing d with
  | zero => exact False.elim (Nat.not_le_of_lt (height_positive term) enough)
  | succ fuel ih =>
    cases term with
    | atom ctor => rfl
    | hcomp cap rows =>
      let previous := FuelLaws.compatible model (model.fuelLaws fuel) cap rows typed enough
      let fresh := FuelLaws.compatible model (model.fuelLaws (fuel+1)) cap rows typed (Nat.le_succ_of_le enough)
      have subform := (systemTyped_hcomp_iff _ _).mp typed
      have caps := ih cap subform.1.1 (by have := cap_lt cap rows; omega)
      have boundary : model.fields fuel rows = model.fields (fuel+1) rows := by
        apply List.map_congr_left
        intro row listed
        exact congrArg (fun result : Outcome over _ => (⟨profileDimension row.1, result.value⟩ : WholeRow motive _))
          (ih row.2 (subform.1.2 row listed).1.1 (by have := line_lt_box (cap := cap) listed; omega))
      rw [model.evaluate_hcomp fuel cap rows previous, model.evaluate_hcomp (fuel+1) cap rows fresh]
      exact model.nodeData_eq caps boundary previous fresh

private theorem budget_increase {first next : Nat} (grows : first ≤ next) (term : Expr d)
    (typed : SystemTyped term) (enough : term.height ≤ first) :
    model.evaluate first term = model.evaluate next term := by
  induction grows with
  | refl => rfl
  | @step earlier prior ih => exact ih.trans (model.budget_step earlier term typed (Nat.le_trans enough prior))

theorem budget_independent (term : Expr d) (typed : SystemTyped term) {first next : Nat}
    (hFirst : term.height ≤ first) (hNext : term.height ≤ next) :
    model.evaluate first term = model.evaluate next term :=
  (model.budget_increase (Nat.le_max_left first next) term typed hFirst).trans
    (model.budget_increase (Nat.le_max_right first next) term typed hNext).symm

/-- The structural height provides a canonical budget for every
checked recursive Circle term. -/
noncomputable def eliminate (term : Expr d) : Outcome over d := model.evaluate term.height term

theorem eliminate_natural (term : Expr d) (typed : SystemTyped term) (sub : CubeSub d e) :
    motive.restrict (model.eliminate term).value sub = (model.eliminate (term.reindex sub)).value :=
  ((model.fuelLaws term.height).natural term typed (Nat.le_refl _) sub).trans
    (congrArg Outcome.value (model.budget_independent (term.reindex sub)
      (systemTyped_reindex term typed sub) (term.reindex_height sub) (Nat.le_refl _)))

theorem eliminate_atom (atom : CircleAtom d) :
    model.eliminate (.atom atom) = model.methods.atomOutcome atom := rfl

/-- The compatible boundary is built from the checked term and the
recursive readings at a common budget. The budget theorem identifies
those readings with each child's own elimination. -/
theorem hcompCompatibility {cap : Expr d} {rows : Rows d} (typed : SystemTyped (.hcomp cap rows)) :
    Compatible (model.evaluate (max cap.height rows.height) cap)
      (model.fields (max cap.height rows.height) rows) :=
  FuelLaws.compatible model (model.fuelLaws _) cap rows typed (Nat.le_refl _)

theorem eliminate_hcomp {cap : Expr d} {rows : Rows d} (typed : SystemTyped (.hcomp cap rows)) :
    model.eliminate (.hcomp cap rows) =
      (node (model.hcompCompatibility typed)).outcome model.circleKan model.motiveKan :=
  model.evaluate_hcomp _ cap rows (model.hcompCompatibility typed)

theorem eliminate_on_row {cap : Expr d} {rows : Rows d} (typed : SystemTyped (.hcomp cap rows))
    (row : Profile d × Expr (d+1)) (listed : row ∈ rows.entries)
    (sub : CubeSub d e) (active : (Extent.formula (profileDimension row.1)).holds sub) :
    motive.restrict (model.eliminate (.hcomp cap rows)).value sub =
      motive.restrict (model.eliminate (row.2.endpoint true)).value sub := by
  let fuel := max cap.height rows.height
  let valid := model.hcompCompatibility typed
  let item := entry model fuel row
  have present : item ∈ model.fields fuel rows := List.mem_map.mpr ⟨row, listed, rfl⟩
  have lineBound : row.2.height ≤ fuel := Nat.le_of_lt_succ (line_lt_box (cap := cap) listed)
  have checked := ((systemTyped_hcomp_iff _ _).mp typed).1.2 row listed
  rw [model.eliminate_hcomp typed]
  exact ((node valid).outcome_onRow model.circleKan model.motiveKan present sub active).trans
    ((Box.end_restrict (model.evaluate fuel row.2).value sub true).symm.trans
      (congrArg (fun value => motive.restrict value sub)
        (((model.fuelLaws fuel).natural row.2 checked.1.1 lineBound (CubeSub.close true)).trans
          (congrArg Outcome.value (model.budget_independent (row.2.endpoint true) checked.1.2.2
            (Nat.le_trans (row.2.reindex_height _) lineBound) (Nat.le_refl _))))))

theorem eliminate_respects {left right : Expr d} (a : SystemTyped left) (b : SystemTyped right)
    {chart : Profile d} (same : SystemEq chart left right) (sub : CubeSub d e)
    (active : ChartImage sub chart []) :
    motive.restrict (model.eliminate left).value sub = motive.restrict (model.eliminate right).value sub := by
  let fuel := max left.height right.height
  have hL : left.height ≤ fuel := Nat.le_max_left _ _
  have hR : right.height ≤ fuel := Nat.le_max_right _ _
  have first := congrArg (fun x : Outcome over d => motive.restrict x.value sub)
    (model.budget_independent left a (Nat.le_refl _) hL)
  have next := congrArg (fun x : Outcome over d => motive.restrict x.value sub)
    (model.budget_independent right b (Nat.le_refl _) hR)
  exact first.trans (((model.fuelLaws fuel).respects a b hL hR same sub active).trans next.symm)

theorem systemEquation_sound {chart : Profile d} {left right : Expr d}
    (equation : SystemEquation chart left right) (sub : CubeSub d e) (active : ChartImage sub chart []) :
    motive.restrict (model.eliminate left).value sub = motive.restrict (model.eliminate right).value sub := by
  induction equation with
  | extensional a b same => exact model.eliminate_respects a b same sub active
  | full typed listed visible =>
    obtain ⟨guard, pulled, forced⟩ := BoundSides.pullCube_restrict sub visible active
    exact model.eliminate_on_row typed _ listed sub ((force_iff _ _).mpr ⟨guard, pulled, forced⟩)
  | symm _ ih => exact ih.symm
  | trans _ _ first next => exact first.trans next

def interpretedRows (read : ∀ {d}, Expr d → Outcome over d) (rows : Rows d) :
    List (WholeRow motive d) :=
  rows.entries.map (fun row => ⟨profileDimension row.1, (read row.2).value⟩)

/-- A competing interpretation into this chosen model must use the
actual point, loop, and filler-based dependent hcomp. -/
structure Recursor where
  read : ∀ {d}, Expr d → Outcome over d
  atom : ∀ {d} (value : CircleAtom d), read (.atom value) = model.methods.atomOutcome value
  hcomp : ∀ {d} (cap : Expr d) (rows : Rows d), SystemTyped (.hcomp cap rows) →
    ∃ fit : Compatible (read cap) (interpretedRows (@read) rows),
      read (.hcomp cap rows) = (node fit).outcome model.circleKan model.motiveKan

/-- The canonical map satisfies the native computation rules with each
child interpreted using its own height. -/
noncomputable def recursor : model.Recursor where
  read := model.eliminate
  atom := model.eliminate_atom
  hcomp cap rows checked := by
    let fuel := max cap.height rows.height
    let fit := model.hcompCompatibility checked
    have typed := (systemTyped_hcomp_iff _ _).mp checked
    have caps : model.evaluate fuel cap = model.eliminate cap :=
      model.budget_independent cap typed.1.1 (Nat.le_max_left _ _) (Nat.le_refl _)
    have table : model.fields fuel rows = interpretedRows (model.eliminate) rows := by
      apply List.map_congr_left
      intro row listed
      exact congrArg (fun result : Outcome over _ => (⟨profileDimension row.1, result.value⟩ : WholeRow motive _))
        (model.budget_independent row.2 (typed.1.2 row listed).1.1
          (Nat.le_of_lt_succ (line_lt_box (cap := cap) listed)) (Nat.le_refl _))
    let canonical : Compatible (model.eliminate cap) (interpretedRows (model.eliminate) rows) :=
      caps ▸ table ▸ fit
    exact ⟨canonical, (model.eliminate_hcomp checked).trans (model.nodeData_eq caps table fit canonical)⟩

/-- Freeness on the checked term fragment. Every interpretation
satisfying the three actual constructor equations has the same read. -/
theorem recursor_unique (other : model.Recursor) (term : Expr d) (typed : SystemTyped term) :
    other.read term = model.eliminate term :=
  match term with
  | .atom atom => (other.atom atom).trans (model.eliminate_atom atom).symm
  | .hcomp cap rows => by
    obtain ⟨before, first⟩ := other.hcomp cap rows typed
    obtain ⟨after, next⟩ := model.recursor.hcomp cap rows typed
    have fields := (systemTyped_hcomp_iff _ _).mp typed
    have capEq := recursor_unique other cap fields.1.1
    have sides : interpretedRows (@other.read) rows = interpretedRows (model.eliminate) rows := by
      apply List.map_congr_left
      intro row listed
      exact congrArg (fun result : Outcome over _ => (⟨profileDimension row.1, result.value⟩ : WholeRow motive _))
        (recursor_unique other row.2 (fields.1.2 row listed).1.1)
    exact first.trans ((model.nodeData_eq capEq sides before after).trans next.symm)
termination_by term.height
decreasing_by
  · exact cap_lt cap rows
  · exact line_lt_box listed

/-- The principal Circle value depends only on the chosen Circle
operations and the base point and loop, independently of the motive. -/
theorem base_independent_at {otherMotive : Presheaf.{u}} {otherOver : Map otherMotive circle}
    (other : Model otherOver) (kan : model.circleKan = other.circleKan)
    (point : model.methods.point = other.methods.point) (loop : model.methods.loop = other.methods.loop)
    (fuel : Nat) (term : Expr d) (typed : SystemTyped term) (enough : term.height ≤ fuel) :
    (model.evaluate fuel term).base = (other.evaluate fuel term).base := by
  induction fuel generalizing d with
  | zero => exact False.elim (Nat.not_le_of_lt (height_positive term) enough)
  | succ fuel ih =>
    cases term with
    | atom atom =>
      cases atom with
      | base => exact congrArg (fun x => circle.restrict x Fin.elim0) point
      | loop dimension => exact congrArg (fun x => circle.restrict x (fun _ => dimension)) loop
    | hcomp cap rows =>
      let fit := FuelLaws.compatible model (model.fuelLaws fuel) cap rows typed enough
      let next := FuelLaws.compatible other (other.fuelLaws fuel) cap rows typed enough
      let a := node fit
      let b := node next
      have typedFields := (systemTyped_hcomp_iff cap rows).mp typed
      have boxes : a.baseBox = b.baseBox := by
        apply Box.ext_components
        · rfl
        · apply Extent.ext_holds
          intro e sub
          exact (model.fieldExtent fuel rows sub).trans (other.fieldExtent fuel rows sub).symm
        · exact ih cap typedFields.1.1 (by have := cap_lt cap rows; omega)
        · intro e sub before after
          obtain ⟨item, listed, active⟩ := (systemExtent_iff _ sub).mp before
          obtain ⟨row, written, rfl⟩ := List.mem_map.mp listed
          let sameRow := entry other fuel row
          have seen : sameRow ∈ other.fields fuel rows := List.mem_map.mpr ⟨row, written, rfl⟩
          have value := ih row.2 (typedFields.1.2 row written).1.1
            (by have := line_lt_box (cap := cap) written; omega)
          have cross := ((model.evaluate fuel row.2).atBase.trans value).trans
            (other.evaluate fuel row.2).atBase.symm
          change over.apply ((gluedWall _ fit.overlap).value sub before) =
            otherOver.apply ((gluedWall _ next.overlap).value sub after)
          rw [gluedWall_onRow fit.overlap listed sub active before, gluedWall_onRow next.overlap seen sub active after,
            ← over.natural, ← otherOver.natural]
          exact congrArg (fun line => circle.restrict line sub.lift) cross
      rw [model.evaluate_hcomp fuel cap rows fit, other.evaluate_hcomp fuel cap rows next]
      change model.circleKan.compose a.baseBox _ = other.circleKan.compose b.baseBox _
      rw [kan]
      exact other.circleKan.compose_equal boxes _ _

theorem base_independent {otherMotive : Presheaf.{u}} {otherOver : Map otherMotive circle}
    (other : Model otherOver) (kan : model.circleKan = other.circleKan)
    (point : model.methods.point = other.methods.point) (loop : model.methods.loop = other.methods.loop)
    (term : Expr d) (typed : SystemTyped term) :
    (model.eliminate term).base = (other.eliminate term).base :=
  model.base_independent_at other kan point loop term.height term typed (Nat.le_refl _)

end Model

end NatCubical.Glue.Sections.FreeCircleInterpretation
