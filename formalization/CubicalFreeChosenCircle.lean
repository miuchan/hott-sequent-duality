import CubicalFreeCircleInterpretation
import CubicalCanonicalFaceFactorization
import CubicalPresheafSigmaKan

namespace NatCubical.Glue.Sections.FreeChosenCircle

open BoundSides (CubeSub Dimension Profile profileDimension)
open GeneratedGuard (clampClause)
open NatCubical.DependentVectors (CircleAtom)
open NatCubical.DependentVectors.RecursiveCircle (Expr SystemTyped SystemEquation systemTyped_hcomp_iff)
open FreeCircleInterpretation (Compatible node terminal forget)
open ScheduledCircleMotive (Outcome)
open ScheduledCircleSystems (WholeRow systemExtent systemExtent_iff gluedWall gluedWall_onRow systemExtent_allowed)

/-- A model of the two Circle generators with actual chosen
homogeneous CCHM composition. -/
structure Algebra where
  space : Presheaf.{0}
  kan : Kan Cofibrations.original (forget.{0,0} space)
  point : space.At 0
  loop : space.At 1
  endpoints : ∀ side, space.restrict loop (CubeSub.close side) = point

private def identityKan (space : Presheaf.{0}) : Kan Cofibrations.original (Map.identityMap space) where
  compose box _ := box.upper
  atUpper _ _ := rfl
  natural box _ sub := Box.end_restrict box.parameter sub true
  full box _ active := by
    have onLine := box.sideAt CubeSub.identity active
    change box.side.value CubeSub.identity active = space.restrict box.parameter CubeSub.identity.lift at onLine
    rw [cube_lift_identity, space.identity] at onLine
    exact congrArg (fun line => space.restrict line (CubeSub.close true)) onLine.symm

def Algebra.interpreter (alg : Algebra) : FreeCircleInterpretation.Model (Map.identityMap alg.space) where
  circleKan := alg.kan
  motiveKan := identityKan alg.space
  methods := ⟨alg.point, alg.loop, alg.point, alg.loop, rfl, rfl, alg.endpoints⟩

private def outcome (space : Presheaf.{0}) (value : space.At d) : Outcome (Map.identityMap space) d :=
  ⟨value, value, rfl⟩

mutual

/-- The checked source fragment embeds as seeds. New formal boxes
may use equalities of the semantic quotient for their boundaries. -/
inductive Syntax : Nat → Type
  | seed (term : Expr d) (checked : SystemTyped term) : Syntax d
  | pull (sub : CubeSub d e) (body : Syntax d) : Syntax e
  | hcomp (cap : Syntax d) (rows : Rows d) : Syntax d

inductive Rows : Nat → Type
  | nil : Rows d
  | cons (guard : Profile d) (line : Syntax (d+1)) (tail : Rows d) : Rows d

end

mutual

noncomputable def Syntax.read (alg : Algebra) : {d : Nat} → Syntax d → alg.space.At d
  | _, .seed term _ => (alg.interpreter.eliminate term).value
  | _, .pull sub body => alg.space.restrict (body.read alg) sub
  | _, .hcomp cap rows =>
    let lower := cap.read alg
    let sides := rows.read alg
    letI := Classical.propDecidable (Compatible (outcome alg.space lower) sides)
    if allowed : Compatible (outcome alg.space lower) sides then
      alg.kan.compose (node allowed).baseBox (systemExtent_allowed sides)
    else lower
termination_by structural _ term => term

noncomputable def Rows.read (alg : Algebra) : {d : Nat} → Rows d → List (WholeRow alg.space d)
  | _, .nil => []
  | _, .cons guard line tail => ⟨profileDimension guard, line.read alg⟩ :: tail.read alg
termination_by structural _ rows => rows

end

theorem Syntax.hcomp_read (alg : Algebra) (cap : Syntax d) (rows : Rows d)
    (valid : Compatible (outcome alg.space (cap.read alg)) (rows.read alg)) :
    (Syntax.hcomp cap rows).read alg = alg.kan.compose (node valid).baseBox (systemExtent_allowed _) := by
  unfold Syntax.read
  rw [dite_eq_left valid]

mutual

inductive Valid : {d : Nat} → Syntax d → Prop
  | seed (term : Expr d) (checked : SystemTyped term) : Valid (.seed term checked)
  | pull (sub : CubeSub d e) {term : Syntax d} : Valid term → Valid (.pull sub term)
  | hcomp {cap : Syntax d} {rows : Rows d} : Valid cap → ValidRows rows →
    (∀ alg : Algebra, Compatible (outcome alg.space (cap.read alg)) (rows.read alg)) → Valid (.hcomp cap rows)

inductive ValidRows : {d : Nat} → Rows d → Prop
  | nil : ValidRows (.nil : Rows d)
  | cons {guard : Profile d} {line : Syntax (d+1)} {tail : Rows d} :
    Valid line → ValidRows tail → ValidRows (.cons guard line tail)

end

abbrev Checked (d : Nat) := {term : Syntax d // Valid term}

def checkedSetoid (d : Nat) : Setoid (Checked d) where
  r left next := ∀ alg : Algebra, left.val.read alg = next.val.read alg
  iseqv := ⟨fun _ _ => rfl, fun eq alg => (eq alg).symm, fun a b alg => (a alg).trans (b alg)⟩

abbrev Cube (d : Nat) := Quotient (checkedSetoid d)

noncomputable def observe (alg : Algebra) (cube : Cube d) : alg.space.At d :=
  Quotient.lift (fun term : Checked d => term.val.read alg)
    (fun a b same => (show ∀ m : Algebra, a.val.read m = b.val.read m from same) alg) cube

theorem ext {left next : Cube d} (same : ∀ alg, observe alg left = observe alg next) : left = next := by
  revert same
  exact Quotient.inductionOn₂ left next (fun _ _ eq => Quotient.sound eq)

def substitute (cube : Cube d) (sub : CubeSub d e) : Cube e :=
  Quotient.lift (fun term : Checked d => Quotient.mk _ ⟨.pull sub term.val, .pull sub term.property⟩)
    (fun a b same => Quotient.sound (show ∀ _model : Algebra, _ from fun alg =>
      congrArg (fun value => alg.space.restrict value sub)
        ((show ∀ m : Algebra, a.val.read m = b.val.read m from same) alg))) cube

theorem observe_substitute (alg : Algebra) (cube : Cube d) (sub : CubeSub d e) :
    observe alg (substitute cube sub) = alg.space.restrict (observe alg cube) sub :=
  Quotient.inductionOn cube (fun _ => rfl)

def space : Presheaf.{0} where
  At := Cube
  restrict := substitute
  identity value := by
    apply ext
    intro alg
    rw [observe_substitute, alg.space.identity]
  compose value first next := by
    apply ext
    intro alg
    rw [observe_substitute, observe_substitute, observe_substitute, alg.space.compose]
  congruent := by
    intro _ _ value _ _ same
    apply ext
    intro alg
    rw [observe_substitute, observe_substitute]
    exact alg.space.congruent _ same

noncomputable def interpretation (alg : Algebra) : Map space alg.space :=
  ⟨observe alg, fun cube sub => (observe_substitute alg cube sub).symm⟩

def embed (term : Expr d) (checked : SystemTyped term) : Cube d :=
  Quotient.mk _ ⟨.seed term checked, .seed term checked⟩

theorem embed_substitute (term : Expr d) (typed : SystemTyped term) (sub : CubeSub d e) :
    substitute (embed term typed) sub =
      embed (term.reindex sub) (NatCubical.DependentVectors.RecursiveCircle.systemTyped_reindex term typed sub) :=
  ext fun alg => alg.interpreter.eliminate_natural term typed sub

theorem embed_equation {first next : Expr d} {chart : Profile d}
    (a : SystemTyped first) (b : SystemTyped next) (same : SystemEquation chart first next)
    (sub : CubeSub d e) (active : (Extent.formula (profileDimension chart)).holds sub) :
    substitute (embed first a) sub = substitute (embed next b) sub :=
  ext fun alg => alg.interpreter.systemEquation_sound same sub ((FreeCircleInterpretation.force_iff _ _).mp active)

private def pointTerm : Expr 0 := .atom .base
private def loopTerm : Expr 1 := .atom (.loop (.literal 0 true))

def point : Cube 0 := embed pointTerm (NatCubical.DependentVectors.RecursiveCircle.systemTyped_atom _)

def loop : Cube 1 := embed loopTerm (NatCubical.DependentVectors.RecursiveCircle.systemTyped_atom _)

theorem observe_point (alg : Algebra) : observe alg point = alg.point := by
  change alg.space.restrict alg.point (Fin.elim0 : CubeSub 0 0) = _
  have same : (Fin.elim0 : CubeSub 0 0) = CubeSub.identity := funext fun i => i.elim0
  rw [same, alg.space.identity]

theorem observe_loop (alg : Algebra) : observe alg loop = alg.loop := by
  change alg.space.restrict alg.loop ((fun _ => .literal 0 true) : CubeSub 1 1) = _
  have same : ((fun _ => .literal 0 true) : CubeSub 1 1) = CubeSub.identity := by
    funext i
    have unique : i = 0 := Fin.ext (by have bound := i.isLt; omega)
    rw [unique]
    rfl
  rw [same, alg.space.identity]

theorem loop_endpoints (side : Bool) : space.restrict loop (CubeSub.close side) = point := by
  apply ext
  intro alg
  change observe alg (substitute loop (CubeSub.close side)) = observe alg point
  rw [observe_substitute, observe_loop, observe_point, alg.endpoints]

private noncomputable def representative (value : Cube d) : Checked d :=
  Classical.choose (Quotient.exists_rep value)

private theorem representative_exact (value : Cube d) :
    (Quotient.mk (checkedSetoid d) (representative value) : Cube d) = value :=
  Classical.choose_spec (Quotient.exists_rep value)

private theorem representative_read (alg : Algebra) (value : Cube d) :
    (representative value).val.read alg = observe alg value :=
  congrArg (observe alg) (representative_exact value)

private def writtenRows (entries : List (Profile d × Checked (d+1))) : Rows d :=
  match entries with
  | [] => .nil
  | row :: rest => .cons row.1 row.2.val (writtenRows rest)

private theorem writtenRows_checked (entries : List (Profile d × Checked (d+1))) :
    ValidRows (writtenRows entries) := by
  induction entries with
  | nil => exact .nil
  | cons row rest ih => exact .cons row.2.property ih

private noncomputable def writtenField (alg : Algebra) (entry : Profile d × Checked (d+1)) :
    WholeRow alg.space d :=
  ⟨profileDimension entry.1, entry.2.val.read alg⟩

private theorem writtenRows_read (alg : Algebra) (entries : List (Profile d × Checked (d+1))) :
    (writtenRows entries).read alg = entries.map (writtenField alg) := by
  induction entries with
  | nil => rfl
  | cons _ _ ih => simp only [writtenRows, Rows.read, writtenField, List.map_cons, ih]

private abbrev FreeBox (d : Nat) := Box (forget.{0,0} space) d

theorem activeOfChart (box : FreeBox d) {guard : Dimension d} (named : Extent.formula guard = box.extent)
    {chart : Profile d} (listed : chart ∈ FaceCharts.canonical guard) :
    box.extent.holds (clampClause chart) :=
  named ▸ FaceCharts.canonical_active listed

private noncomputable def chartEntry (box : FreeBox d) {guard : Dimension d}
    (named : Extent.formula guard = box.extent) (chart : {p // p ∈ FaceCharts.canonical guard}) :
    Profile d × Checked (d+1) :=
  (chart.val, representative (box.side.value (clampClause chart.val) (activeOfChart box named chart.property)))

private noncomputable def chartEntries (box : FreeBox d) {guard : Dimension d}
    (named : Extent.formula guard = box.extent) : List (Profile d × Checked (d+1)) :=
  (FaceCharts.canonical guard).attach.map (chartEntry box named)

private noncomputable def chartRows (box : FreeBox d) {guard : Dimension d}
    (named : Extent.formula guard = box.extent) : Rows d :=
  writtenRows (chartEntries box named)

private theorem chartRows_extent (alg : Algebra) (box : FreeBox d) {guard : Dimension d}
    (named : Extent.formula guard = box.extent) (sub : CubeSub d e) :
    (systemExtent ((chartRows box named).read alg)).holds sub ↔ box.extent.holds sub := by
  rw [systemExtent_iff, chartRows, writtenRows_read, chartEntries, ← named, FaceCharts.covers_iff]
  constructor
  · rintro ⟨row, member, active⟩
    obtain ⟨entry, entered, rfl⟩ := List.mem_map.mp member
    obtain ⟨chart, _, rfl⟩ := List.mem_map.mp entered
    exact ⟨chart.val, chart.property, active⟩
  · rintro ⟨chart, listed, active⟩
    let indexed : {p // p ∈ FaceCharts.canonical guard} := ⟨chart, listed⟩
    exact ⟨writtenField alg (chartEntry box named indexed),
      List.mem_map.mpr ⟨chartEntry box named indexed, List.mem_map.mpr
        ⟨indexed, List.mem_attach _ _, rfl⟩, rfl⟩, active⟩

private theorem chartRows_value (alg : Algebra) (box : FreeBox d) {guard : Dimension d}
    (named : Extent.formula guard = box.extent) (row : WholeRow alg.space d)
    (listed : row ∈ (chartRows box named).read alg) (sub : CubeSub d e)
    (active : row.face.holds sub) (present : box.extent.holds sub) :
    alg.space.restrict row.line sub.lift = observe alg (box.side.value sub present) := by
  rw [chartRows, writtenRows_read, chartEntries] at listed
  obtain ⟨entry, inList, rfl⟩ := List.mem_map.mp listed
  obtain ⟨chart, _, rfl⟩ := List.mem_map.mp inList
  let clamp := clampClause chart.val
  let onClamp := activeOfChart box named chart.property
  let after := box.extent.stable onClamp sub
  have factors : CubeEquivalent (clamp.thenDo sub) sub := FaceCharts.chart_absorbs active
  change alg.space.restrict ((representative (box.side.value clamp onClamp)).val.read alg) sub.lift = _
  erw [representative_read, ← observe_substitute]
  have fresh := box.side.natural clamp sub onClamp after
  exact congrArg (observe alg) (fresh.trans (box.side.congruent factors after present))

private theorem chartRows_compatible (alg : Algebra) (box : FreeBox d) {guard : Dimension d}
    (named : Extent.formula guard = box.extent) :
    Compatible (outcome alg.space ((representative box.cap).val.read alg)) ((chartRows box named).read alg) := by
  constructor
  · intro first inFirst next inNext e sub old new
    let holds := (chartRows_extent alg box named sub).mp ((systemExtent_iff _ sub).mpr ⟨first, inFirst, old⟩)
    exact (chartRows_value alg box named first inFirst sub old holds).trans
      (chartRows_value alg box named next inNext sub new holds).symm
  · intro row listed e sub active
    let holds := (chartRows_extent alg box named sub).mp ((systemExtent_iff _ sub).mpr ⟨row, listed, active⟩)
    change alg.space.restrict (alg.space.restrict row.line sub.lift) (CubeSub.close false) =
      alg.space.restrict ((representative box.cap).val.read alg) sub
    erw [chartRows_value alg box named row listed sub active holds, representative_read, ← observe_substitute, ← observe_substitute]
    exact congrArg (observe alg) (box.lower sub holds)

noncomputable def imageBox (alg : Algebra) (box : FreeBox d) : Box (forget.{0,0} alg.space) d :=
  box.map (interpretation alg) (fun _ => rfl)

private theorem chartRows_box (alg : Algebra) (box : FreeBox d) {guard : Dimension d}
    (named : Extent.formula guard = box.extent) :
    (node (chartRows_compatible alg box named)).baseBox = imageBox alg box := by
  apply Box.ext_components
  · exact Subsingleton.elim _ _
  · exact Extent.ext_holds (chartRows_extent alg box named)
  · exact representative_read alg box.cap
  · intro e sub old new
    obtain ⟨row, listed, active⟩ := (systemExtent_iff _ sub).mp old
    exact (gluedWall_onRow (chartRows_compatible alg box named).overlap listed sub active old).trans
      (chartRows_value alg box named row listed sub active new)

/-- Introduce a box with its cap and chart representatives. The
diagram of allowed faces may be arbitrary and is presented only once. -/
noncomputable def compose (box : FreeBox d) (allowed : Cofibrations.original.allows box.extent) : Cube d :=
  let guard := Classical.choose allowed
  let named : Extent.formula guard = box.extent := Classical.choose_spec allowed
  let cap := representative box.cap
  Quotient.mk _ ⟨.hcomp cap.val (chartRows box named),
    .hcomp cap.property (writtenRows_checked _) (fun alg => chartRows_compatible alg box named)⟩

/-- Every test interpretation observes precisely its actual chosen
Kan operation on the image box, including all original side values. -/
theorem observe_compose (alg : Algebra) (box : FreeBox d) (allowed : Cofibrations.original.allows box.extent) :
    observe alg (compose box allowed) = alg.kan.compose (imageBox alg box) allowed := by
  let guard := Classical.choose allowed
  let named : Extent.formula guard = box.extent := Classical.choose_spec allowed
  let fit := chartRows_compatible alg box named
  exact (Syntax.hcomp_read alg _ _ fit).trans (alg.kan.compose_equal (chartRows_box alg box named) _ _)

theorem imageBox_pull (alg : Algebra) (box : FreeBox d) (sub : CubeSub d e) :
    (imageBox alg box).pull sub = imageBox alg (box.pull sub) :=
  Box.map_pull box (interpretation alg) (fun _ => rfl) sub

/-- Chosen homogeneous composition for every originally allowed
CCHM wall on the quotient, including the full-face law. -/
noncomputable def kan : Kan Cofibrations.original (forget.{0,0} space) where
  compose := compose
  atUpper _ _ := Subsingleton.elim _ _
  natural box allowed sub := by
    apply ext
    intro alg
    change observe alg (substitute (compose box allowed) sub) =
      observe alg (compose (box.pull sub) (Cofibrations.original.pull allowed sub))
    erw [observe_substitute, observe_compose, observe_compose]
    exact (alg.kan.natural (imageBox alg box) allowed sub).trans
      (alg.kan.compose_equal (imageBox_pull alg box sub) _ _)
  full box allowed whole := by
    apply ext
    intro alg
    change observe alg (compose box allowed) = observe alg ((box.side.endpoint true).value CubeSub.identity whole)
    rw [observe_compose]
    exact (alg.kan.full (imageBox alg box) allowed whole).trans
      (observe_substitute alg _ _).symm

noncomputable def algebra : Algebra :=
  ⟨space, kan, point, loop, loop_endpoints⟩

def quote {term : Syntax d} (typed : Valid term) : Cube d := Quotient.mk _ ⟨term, typed⟩

private theorem ValidRows.head {chart : Profile d} {line : Syntax (d+1)} {tail : Rows d}
    (typed : ValidRows (.cons chart line tail)) : Valid line := by cases typed; assumption

private theorem ValidRows.tail {chart : Profile d} {line : Syntax (d+1)} {rest : Rows d}
    (typed : ValidRows (.cons chart line rest)) : ValidRows rest := by cases typed; assumption

def quotientRows : (rows : Rows d) → ValidRows rows → List (WholeRow space d)
  | .nil, _ => []
  | .cons guard _ rest, typed =>
    ⟨profileDimension guard, quote typed.head⟩ :: quotientRows rest typed.tail

def mapRow {old next : Presheaf.{0}} (map : Map old next) (row : WholeRow old d) : WholeRow next d :=
  ⟨row.guard, map.apply row.line⟩

private theorem mapped_extent {old next : Presheaf.{0}} (map : Map old next) (rows : List (WholeRow old d)) :
    systemExtent (rows.map (mapRow map)) = systemExtent rows := by
  induction rows with
  | nil => rfl
  | cons root rest ih =>
    exact congrArg ((Extent.formula root.guard).union ·) ih

theorem observeRows (alg : Algebra) : (rows : Rows d) → (typed : ValidRows rows) →
    (quotientRows rows typed).map (mapRow (interpretation alg)) = rows.read alg
  | .nil, _ => rfl
  | .cons _ _ tail, typed => by
    change _ :: (quotientRows tail typed.tail).map (mapRow (interpretation alg)) = _ :: tail.read alg
    exact congrArg (_ :: ·) (observeRows alg tail typed.tail)
termination_by structural rows _ => rows

theorem quotientRows_compatible {cap : Syntax d} {rows : Rows d} (lower : Valid cap) (sides : ValidRows rows)
    (valid : ∀ alg, Compatible (outcome alg.space (cap.read alg)) (rows.read alg)) :
    Compatible (outcome space (quote lower)) (quotientRows rows sides) := by
  constructor
  · intro first listed next further e sub active afterwards
    apply ext
    intro alg
    have p : mapRow (interpretation alg) first ∈ rows.read alg := by
      rw [← observeRows alg rows sides]
      exact List.mem_map_of_mem listed
    have q : mapRow (interpretation alg) next ∈ rows.read alg := by
      rw [← observeRows alg rows sides]
      exact List.mem_map_of_mem further
    erw [observe_substitute, observe_substitute]
    exact (valid alg).overlap _ p _ q sub active afterwards
  · intro row listed e sub active
    apply ext
    intro alg
    have p : mapRow (interpretation alg) row ∈ rows.read alg := by
      rw [← observeRows alg rows sides]
      exact List.mem_map_of_mem listed
    change observe alg (substitute (substitute row.line sub.lift) (CubeSub.close false)) =
      observe alg (substitute (quote lower) sub)
    erw [observe_substitute, observe_substitute, observe_substitute]
    exact (valid alg).lower _ p sub active

private theorem represent_imageBox (alg : Algebra) {cap : Syntax d} {rows : Rows d}
    (lower : Valid cap) (sides : ValidRows rows)
    (valid : ∀ alg, Compatible (outcome alg.space (cap.read alg)) (rows.read alg)) :
    imageBox alg (node (quotientRows_compatible lower sides valid)).baseBox = (node (valid alg)).baseBox := by
  let before := node (quotientRows_compatible lower sides valid)
  let next := node (valid alg)
  apply Box.ext_components
  · rfl
  · change systemExtent (quotientRows rows sides) = systemExtent (rows.read alg)
    rw [← observeRows alg rows sides, mapped_extent]
  · rfl
  · intro e sub old new
    obtain ⟨row, listed, active⟩ := (systemExtent_iff _ sub).mp old
    have inNext : mapRow (interpretation alg) row ∈ rows.read alg := by
      rw [← observeRows alg rows sides]
      exact List.mem_map_of_mem listed
    change observe alg ((gluedWall _ before.overlap).value sub old) =
      (gluedWall _ next.overlap).value sub new
    erw [gluedWall_onRow before.overlap listed sub active old, observe_substitute,
      gluedWall_onRow next.overlap inNext sub active new]
    rfl

/-- A semantically checked written box is the abstract chosen
operation on its assembled quotient wall. -/
theorem written_hcomp {cap : Syntax d} {rows : Rows d} (lower : Valid cap) (sides : ValidRows rows)
    (valid : ∀ alg, Compatible (outcome alg.space (cap.read alg)) (rows.read alg)) :
    quote (.hcomp lower sides valid) =
      compose (node (quotientRows_compatible lower sides valid)).baseBox
        (systemExtent_allowed (quotientRows rows sides)) := by
  apply ext
  intro alg
  erw [observe_compose]
  exact (Syntax.hcomp_read alg cap rows (valid alg)).trans
    (alg.kan.compose_equal (represent_imageBox alg lower sides valid).symm _ _)

private abbrev OldRows := NatCubical.DependentVectors.RecursiveCircle.Rows

private abbrev TypedEntries (rows : OldRows d) := ∀ row ∈ rows.entries, SystemTyped row.2

private theorem TypedEntries.first {chart : Profile d} {line : Expr (d+1)} {rest : OldRows d}
    (typed : TypedEntries (.cons chart line rest)) : SystemTyped line :=
  typed (chart, line) List.mem_cons_self

private theorem TypedEntries.rest {chart : Profile d} {line : Expr (d+1)} {rest : OldRows d}
    (typed : TypedEntries (.cons chart line rest)) : TypedEntries rest :=
  fun row listed => typed row (List.mem_cons_of_mem _ listed)

def seedRows : (rows : OldRows d) → TypedEntries rows → Rows d
  | .empty, _ => .nil
  | .cons chart line rest, typed => .cons chart (.seed line typed.first) (seedRows rest typed.rest)
termination_by structural rows _ => rows

theorem seedRows_valid : (rows : OldRows d) → (typed : TypedEntries rows) → ValidRows (seedRows rows typed)
  | .empty, _ => .nil
  | .cons _chart line rest, typed => .cons (.seed line typed.first) (seedRows_valid rest typed.rest)
termination_by structural rows _ => rows

private theorem seedRows_read (alg : Algebra) : (rows : OldRows d) → (typed : TypedEntries rows) →
    (seedRows rows typed).read alg =
      rows.entries.map (fun row => ⟨profileDimension row.1, (alg.interpreter.eliminate row.2).value⟩)
  | .empty, _ => rfl
  | .cons _ _ rest, typed => by
    simp only [seedRows, Rows.read, Syntax.read, NatCubical.DependentVectors.RecursiveCircle.Rows.entries,
      List.map_cons, seedRows_read alg rest typed.rest]
termination_by structural rows _ => rows

theorem seedRows_typed {cap : Expr d} {rows : OldRows d} (typed : SystemTyped (.hcomp cap rows)) :
    TypedEntries rows :=
  fun row listed => ((systemTyped_hcomp_iff cap rows).mp typed).1.2 row listed |>.1.1

theorem seedCap_typed {cap : Expr d} {rows : OldRows d} (typed : SystemTyped (.hcomp cap rows)) :
    SystemTyped cap :=
  ((systemTyped_hcomp_iff cap rows).mp typed).1.1

private theorem rootData (alg : Algebra) (value : Outcome (Map.identityMap alg.space) d) :
    value = outcome alg.space value.value := by
  obtain ⟨base, result, fit⟩ := value
  have same : result = base := fit
  subst base
  rfl

/-- A checked original hcomp and the new semantically checked hcomp
are equal in the quotient. -/
theorem embed_hcomp {cap : Expr d} {rows : OldRows d} (typed : SystemTyped (.hcomp cap rows)) :
    ∃ fit : ∀ alg : Algebra, Compatible (outcome alg.space ((Syntax.seed cap (seedCap_typed typed)).read alg))
      ((seedRows rows (seedRows_typed typed)).read alg),
      embed (.hcomp cap rows) typed =
        quote (.hcomp (.seed cap (seedCap_typed typed)) (seedRows_valid rows (seedRows_typed typed)) fit) := by
  have prepare (alg : Algebra) :
      ∃ valid : Compatible (outcome alg.space ((Syntax.seed cap (seedCap_typed typed)).read alg))
        ((seedRows rows (seedRows_typed typed)).read alg),
      (alg.interpreter.eliminate (.hcomp cap rows)).value =
        alg.kan.compose (node valid).baseBox (systemExtent_allowed _) := by
    obtain ⟨old, read⟩ := alg.interpreter.recursor.hcomp cap rows typed
    have oldExact := rootData alg (alg.interpreter.eliminate cap)
    have sides := seedRows_read alg rows (seedRows_typed typed)
    -- The old recursor's table and the new quoted entries carry the
    -- very same whole semantic sides.
    change Compatible (alg.interpreter.eliminate cap)
      (rows.entries.map fun row => ⟨profileDimension row.1, (alg.interpreter.eliminate row.2).value⟩) at old
    let transport (a : Outcome (Map.identityMap alg.space) d) (entries : List (WholeRow alg.space d))
        (fit : Compatible a entries) := alg.kan.compose (node fit).baseBox (systemExtent_allowed entries)
    have value : (alg.interpreter.eliminate (.hcomp cap rows)).value = transport _ _ old := by
      exact (congrArg Outcome.value read).trans ((node old).outcome alg.kan (identityKan alg.space)).atBase
    have transport_eq {a b : Outcome (Map.identityMap alg.space) d} {x y : List (WholeRow alg.space d)}
        (caps : a = b) (entries : x = y) (first : Compatible a x) (next : Compatible b y) :
        transport a x first = transport b y next := by cases caps; cases entries; rfl
    let ready := oldExact ▸ sides.symm ▸ old
    exact ⟨ready, value.trans (transport_eq oldExact sides.symm old ready)⟩
  classical
  let fit := fun alg => Classical.choose (prepare alg)
  refine ⟨fit, ext (fun alg => ?_)⟩
  exact (Classical.choose_spec (prepare alg)).trans (Syntax.hcomp_read alg _ _ (fit alg)).symm

def mappedBox {source target : Presheaf.{0}} (map : Map source target)
    (box : Box (forget.{0,0} source) d) : Box (forget.{0,0} target) d :=
  box.map map (fun _ => rfl)

/-- Morphisms preserve chosen composition, point, and loop strictly. -/
structure Hom (source target : Algebra) where
  value : Map source.space target.space
  atPoint : value.apply source.point = target.point
  atLoop : value.apply source.loop = target.loop
  chosen : ∀ {d} (box : Box (forget.{0,0} source.space) d)
    (allowed : Cofibrations.original.allows box.extent),
    value.apply (source.kan.compose box allowed) = target.kan.compose (mappedBox value box) allowed

noncomputable def universal (target : Algebra) : Hom algebra target :=
  ⟨interpretation target, observe_point target, observe_loop target, observe_compose target⟩

theorem map_compatible {source target : Presheaf.{0}} (map : Map source target)
    {cap : source.At d} {rows : List (WholeRow source d)}
    (fit : Compatible (outcome source cap) rows) :
    Compatible (outcome target (map.apply cap)) (rows.map (mapRow map)) := by
  constructor
  · intro old first next second e sub oldActive nextActive
    obtain ⟨left, inLeft, rfl⟩ := List.mem_map.mp first
    obtain ⟨right, inRight, rfl⟩ := List.mem_map.mp second
    change target.restrict (map.apply left.line) sub.lift =
      target.restrict (map.apply right.line) sub.lift
    rw [map.natural, map.natural]
    exact congrArg map.apply (fit.overlap left inLeft right inRight sub oldActive nextActive)
  · intro row listed e sub active
    obtain ⟨old, member, rfl⟩ := List.mem_map.mp listed
    change target.restrict (target.restrict (map.apply old.line) sub.lift) (CubeSub.close false) =
      target.restrict (map.apply cap) sub
    rw [map.natural, map.natural, map.natural]
    exact congrArg map.apply (fit.lower old member sub active)

private theorem map_node {source target : Presheaf.{0}} (map : Map source target)
    {cap : source.At d} {rows : List (WholeRow source d)}
    (fit : Compatible (outcome source cap) rows)
    (after : Compatible (outcome target (map.apply cap)) (rows.map (mapRow map))) :
    mappedBox map (node fit).baseBox = (node after).baseBox := by
  apply Box.ext_components
  · rfl
  · exact (mapped_extent map rows).symm
  · rfl
  · intro e sub old fresh
    obtain ⟨row, listed, active⟩ := (systemExtent_iff _ sub).mp old
    have there : mapRow map row ∈ rows.map (mapRow map) := List.mem_map_of_mem listed
    change map.apply ((gluedWall rows fit.overlap).value sub old) =
      (gluedWall (rows.map (mapRow map)) after.overlap).value sub fresh
    rw [gluedWall_onRow fit.overlap listed sub active old, gluedWall_onRow after.overlap there sub active fresh]
    exact (map.natural row.line sub.lift).symm

private theorem Hom.chosen_written {target : Algebra} (hom : Hom algebra target) {cap : Syntax d} {rows : Rows d}
    (lower : Valid cap) (sides : ValidRows rows)
    (valid : ∀ alg, Compatible (outcome alg.space (cap.read alg)) (rows.read alg)) :
    ∃ fit : Compatible (outcome target.space (hom.value.apply (quote lower)))
      ((quotientRows rows sides).map (mapRow hom.value)),
      hom.value.apply (quote (.hcomp lower sides valid)) =
        target.kan.compose (node fit).baseBox (systemExtent_allowed _) := by
  let original := quotientRows_compatible lower sides valid
  let transformed := map_compatible hom.value original
  refine ⟨transformed, ?_⟩
  rw [written_hcomp lower sides valid]
  exact (hom.chosen (node original).baseBox _).trans
    (target.kan.compose_equal (map_node hom.value original transformed) _ _)

private theorem atom_from_generator (target : Algebra) (hom : Hom algebra target) (atom : CircleAtom d) :
    hom.value.apply (embed (.atom atom) (NatCubical.DependentVectors.RecursiveCircle.systemTyped_atom atom)) =
      (target.interpreter.eliminate (.atom atom)).value := by
  cases atom with
  | base =>
    let map : CubeSub 0 d := Fin.elim0
    have pulled := (embed_substitute pointTerm (NatCubical.DependentVectors.RecursiveCircle.systemTyped_atom _) map).symm
    have atGenerator : hom.value.apply (substitute point map) =
        target.space.restrict target.point map := (hom.value.natural point map).symm.trans
        (congrArg (fun value => target.space.restrict value map) hom.atPoint)
    exact (congrArg hom.value.apply pulled).trans atGenerator
  | loop coord =>
    let map : CubeSub 1 d := fun _ => coord
    have pulled := (embed_substitute loopTerm (NatCubical.DependentVectors.RecursiveCircle.systemTyped_atom _) map).symm
    have atGenerator : hom.value.apply (substitute loop map) =
        target.space.restrict target.loop map := (hom.value.natural loop map).symm.trans
        (congrArg (fun value => target.space.restrict value map) hom.atLoop)
    exact (congrArg hom.value.apply pulled).trans atGenerator

private noncomputable def candidateRead {target : Algebra} (hom : Hom algebra target) (term : Expr d) :
    Outcome (Map.identityMap target.space) d := by
  classical
  exact if valid : SystemTyped term then outcome target.space (hom.value.apply (embed term valid))
    else outcome target.space (target.space.restrict target.point (Fin.elim0 : CubeSub 0 d))

private theorem candidateRead_exact {target : Algebra} (hom : Hom algebra target) (term : Expr d)
    (valid : SystemTyped term) :
    candidateRead hom term = outcome target.space (hom.value.apply (embed term valid)) := by
  unfold candidateRead
  rw [dite_eq_left valid]

private theorem seedRows_mapped {target : Algebra} (hom : Hom algebra target) :
    (rows : OldRows d) → (typed : TypedEntries rows) →
    (quotientRows (seedRows rows typed) (seedRows_valid rows typed)).map (mapRow hom.value) =
      rows.entries.map (fun row => ⟨profileDimension row.1, (candidateRead hom row.2).value⟩)
  | .empty, _ => rfl
  | .cons guard line rest, typed => by
    change ⟨profileDimension guard, hom.value.apply (embed line typed.first)⟩ ::
      (quotientRows (seedRows rest typed.rest) (seedRows_valid rest typed.rest)).map (mapRow hom.value) =
        ⟨profileDimension guard, (candidateRead hom line).value⟩ ::
          rest.entries.map (fun row => ⟨profileDimension row.1, (candidateRead hom row.2).value⟩)
    rw [candidateRead_exact _ _ typed.first, seedRows_mapped hom rest typed.rest]
    rfl
termination_by structural rows _ => rows

private noncomputable def candidate_recursor {target : Algebra} (hom : Hom algebra target) :
    target.interpreter.Recursor := {
    read := fun {_} term => candidateRead hom term
    atom := by
      intro d atom
      rw [candidateRead_exact _ _ (NatCubical.DependentVectors.RecursiveCircle.systemTyped_atom atom)]
      exact (congrArg (outcome target.space) (atom_from_generator target hom atom)).trans
        (rootData target (target.interpreter.eliminate (.atom atom))).symm
    hcomp := by
      intro d cap rows typed
      obtain ⟨ready, eq⟩ := embed_hcomp typed
      obtain ⟨fit, eval⟩ := hom.chosen_written (.seed cap (seedCap_typed typed))
        (seedRows_valid rows (seedRows_typed typed)) ready
      have capEq := (candidateRead_exact hom cap (seedCap_typed typed)).symm
      have sideEq := seedRows_mapped hom rows (seedRows_typed typed)
      let fresh := capEq ▸ sideEq ▸ fit
      refine ⟨fresh, ?_⟩
      rw [candidateRead_exact hom _ typed, eq, eval]
      have resultEq {a b : Outcome (Map.identityMap target.space) d} {x y : List (WholeRow target.space d)}
          (changeCap : a = b) (changeRows : x = y) (previous : Compatible a x) (next : Compatible b y) :
          (node previous).outcome target.kan (identityKan target.space) =
            (node next).outcome target.kan (identityKan target.space) := by cases changeCap; cases changeRows; rfl
      let old := (node fit).outcome target.kan (identityKan target.space)
      have observed : old.value = target.kan.compose (node fit).baseBox _ := old.atBase
      exact (congrArg (outcome target.space) observed.symm).trans
        ((rootData target old).symm.trans (resultEq capEq sideEq fit fresh)) }

private theorem seeds_unique {target : Algebra} (hom : Hom algebra target) (term : Expr d)
    (checked : SystemTyped term) : hom.value.apply (embed term checked) = (target.interpreter.eliminate term).value := by
  have agreement := congrArg Outcome.value (target.interpreter.recursor_unique (candidate_recursor hom) term checked)
  change (candidateRead hom term).value = (target.interpreter.eliminate term).value at agreement
  rw [candidateRead_exact hom term checked] at agreement
  exact agreement

mutual

private theorem syntax_unique {target : Algebra} (hom : Hom algebra target) :
    ∀ {d} {term : Syntax d} (typed : Valid term), hom.value.apply (quote typed) = term.read target
  | _, _, .seed term checked => seeds_unique hom term checked
  | _, _, @Valid.pull _ _ sub body child => by
    change hom.value.apply (substitute (quote child) sub) = target.space.restrict (body.read target) sub
    exact (hom.value.natural (quote child) sub).symm.trans
      (congrArg (fun value => target.space.restrict value sub) (syntax_unique hom child))
  | d, _, @Valid.hcomp _ cap rows lower sides valid => by
    obtain ⟨fit, read⟩ := hom.chosen_written lower sides valid
    have capEq := congrArg (outcome target.space) (syntax_unique hom lower)
    have fields := rows_unique hom sides
    have compEq {a b : Outcome (Map.identityMap target.space) d} {x y : List (WholeRow target.space d)}
        (changeCap : a = b) (changeRows : x = y) (previous : Compatible a x) (next : Compatible b y) :
        target.kan.compose (node previous).baseBox (systemExtent_allowed x) =
          target.kan.compose (node next).baseBox (systemExtent_allowed y) := by
      cases changeCap
      cases changeRows
      rfl
    exact read.trans ((compEq capEq fields fit (valid target)).trans
      (Syntax.hcomp_read target _ _ (valid target)).symm)
termination_by structural _ _ typed => typed

private theorem rows_unique {target : Algebra} (hom : Hom algebra target) :
    ∀ {d} {rows : Rows d} (typed : ValidRows rows),
      (quotientRows rows typed).map (mapRow hom.value) = rows.read target
  | _, _, .nil => rfl
  | _, _, @ValidRows.cons _ guard line tail checked rest => by
    change (⟨profileDimension guard, hom.value.apply (quote checked)⟩ : WholeRow target.space _) ::
      (quotientRows tail rest).map (mapRow hom.value) =
      ⟨profileDimension guard, line.read target⟩ :: tail.read target
    rw [syntax_unique hom checked, rows_unique hom rest]
termination_by structural _ _ typed => typed

end

theorem universal_unique (target : Algebra) (hom : Hom algebra target) : hom = universal target := by
  have same : hom.value = (universal target).value :=
    Map.equal_of_apply_eq (fun cube => Quotient.inductionOn cube (fun x => syntax_unique hom x.property))
  cases hom with
  | mk map atPoint atLoop chosen =>
    change map = interpretation target at same
    subst map
    rfl

/-- Initiality among small presheaves with chosen original Kan
composition and the specified point and loop. -/
theorem initial (target : Algebra) : Nonempty (Hom algebra target) ∧ Subsingleton (Hom algebra target) :=
  ⟨⟨universal target⟩, ⟨fun first next => (universal_unique target first).trans
    (universal_unique target next).symm⟩⟩

theorem mappedBox_then {a b c : Presheaf.{0}} (first : Map a b) (next : Map b c)
    (box : Box (forget.{0,0} a) d) :
    mappedBox next (mappedBox first box) = mappedBox (first.thenMap next) box := by
  apply Box.ext_components
  · rfl
  · rfl
  · rfl
  · intros
    rfl

def Hom.id (source : Algebra) : Hom source source where
  value := Map.identityMap source.space
  atPoint := rfl
  atLoop := rfl
  chosen box allowed := by
    apply source.kan.compose_equal
    apply Box.ext_components
    · rfl
    · rfl
    · rfl
    · intros
      rfl

def Hom.thenHom {source middle target : Algebra} (first : Hom source middle) (next : Hom middle target) :
    Hom source target where
  value := first.value.thenMap next.value
  atPoint := (congrArg next.value.apply first.atPoint).trans next.atPoint
  atLoop := (congrArg next.value.apply first.atLoop).trans next.atLoop
  chosen box allowed := (congrArg next.value.apply (first.chosen box allowed)).trans
    ((next.chosen (mappedBox first.value box) allowed).trans
      (target.kan.compose_equal (mappedBox_then first.value next.value box) _ _))

/-- Point and loop methods in a genuine dependent display over the
constructed Circle, with their actual projection and endpoint laws. -/
structure Methods {motive : Presheaf.{0}} (over : Map motive space) where
  base : motive.At 0
  loop : motive.At 1
  base_at : over.apply base = point
  loop_at : over.apply loop = FreeChosenCircle.loop
  endpoints : ∀ side, motive.restrict loop (CubeSub.close side) = base

variable {motive : Presheaf.{0}} {over : Map motive space}

noncomputable def totalAlgebra (methods : Methods over) (chosen : Kan Cofibrations.original over) : Algebra :=
  ⟨motive, DependentSum.composedKan kan chosen, methods.base, methods.loop, methods.endpoints⟩

private noncomputable def projectionHom (methods : Methods over) (chosen : Kan Cofibrations.original over) :
    Hom (totalAlgebra methods chosen) algebra where
  value := over
  atPoint := methods.base_at
  atLoop := methods.loop_at
  chosen box allowed := by
    have projected := DependentSum.projectsFirst_preserves kan chosen box allowed
    exact projected

/-- Initiality constructs the actual section, via chosen composition
on the dependent total presheaf. -/
noncomputable def eliminate (methods : Methods over) (chosen : Kan Cofibrations.original over) :
    Map space motive :=
  (universal (totalAlgebra methods chosen)).value

theorem eliminate_section (methods : Methods over) (chosen : Kan Cofibrations.original over) :
    (eliminate methods chosen).thenMap over = Map.identityMap space := by
  let first := universal (totalAlgebra methods chosen)
  let next := projectionHom methods chosen
  exact congrArg Hom.value ((universal_unique algebra (first.thenHom next)).trans
    (universal_unique algebra (Hom.id algebra)).symm)

theorem eliminate_at (methods : Methods over) (chosen : Kan Cofibrations.original over) (member : Cube d) :
    over.apply ((eliminate methods chosen).apply member) = member :=
  congrArg (fun map : Map space space => map.apply member) (eliminate_section methods chosen)

theorem eliminate_point (methods : Methods over) (chosen : Kan Cofibrations.original over) :
    (eliminate methods chosen).apply point = methods.base :=
  (universal (totalAlgebra methods chosen)).atPoint

theorem eliminate_loop (methods : Methods over) (chosen : Kan Cofibrations.original over) :
    (eliminate methods chosen).apply loop = methods.loop :=
  (universal (totalAlgebra methods chosen)).atLoop

/-- The dependent composition rule uses the actual chosen principal
Circle filler, not merely its upper endpoint. -/
theorem eliminate_hcomp (methods : Methods over) (chosen : Kan Cofibrations.original over)
    (box : FreeBox d) (allowed : Cofibrations.original.allows box.extent) :
    (eliminate methods chosen).apply (kan.compose box allowed) =
      chosen.compose (DependentSum.secondBox kan (mappedBox (eliminate methods chosen) box) allowed) allowed :=
  (universal (totalAlgebra methods chosen)).chosen box allowed

theorem eliminate_firstBox (methods : Methods over) (chosen : Kan Cofibrations.original over)
    (box : FreeBox d) :
    DependentSum.firstBox (first := forget.{0,0} space) (second := over)
      (mappedBox (eliminate methods chosen) box) = box := by
  apply Box.ext_components
  · exact Subsingleton.elim _ _
  · rfl
  · exact eliminate_at methods chosen box.cap
  · intro e sub old next
    exact eliminate_at methods chosen (box.side.value sub next)

theorem eliminate_hcomp_line (methods : Methods over) (chosen : Kan Cofibrations.original over)
    (box : FreeBox d) (allowed : Cofibrations.original.allows box.extent) :
    (DependentSum.secondBox (second := over) kan (mappedBox (eliminate methods chosen) box) allowed).parameter =
      kan.cchmFilling.fill box allowed :=
  kan.cchmFilling.fill_equal (eliminate_firstBox methods chosen box) allowed allowed

theorem eliminate_unique (methods : Methods over) (chosen : Kan Cofibrations.original over)
    (map : Map space motive)
    (atPoint : map.apply point = methods.base) (atLoop : map.apply loop = methods.loop)
    (hcomp : ∀ {d} (box : FreeBox d) (allowed : Cofibrations.original.allows box.extent),
      map.apply (kan.compose box allowed) =
        chosen.compose (DependentSum.secondBox kan (mappedBox map box) allowed) allowed) :
    map = eliminate methods chosen :=
  congrArg Hom.value (universal_unique (totalAlgebra methods chosen) ⟨map, atPoint, atLoop, hcomp⟩)

end NatCubical.Glue.Sections.FreeChosenCircle
