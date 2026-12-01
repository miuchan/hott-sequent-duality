import CubicalRawUniverseKanKernel

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.UniverseComposition

open BoundSides (CubeSub Dimension)
open DependentPaths (genericSite generic_restrict generic_endpoint endpointSite)
open DependentKan (Exterior)
open Russell (universeProjection universeKan)
open Russell.UATransport (intervalProduct)
open MixedSubstitution (Code liftDimension)

abbrev Codes := russellUniverse.{0}

variable {context : Presheaf.{0}} {n : Nat}

abbrev Walls (faces : Fin n → Exterior context) :=
  (index : Fin n) → Map (intervalProduct (faces index).face.context) Codes

/-- A generalized cube of this presheaf retains the whole line in
one fresh dimension and restricts only the exterior dimensions. -/
private def wholeLines : Presheaf.{1} where
  At d := Codes.At (d+1)
  restrict value sub := Codes.restrict value sub.lift
  identity value := by rw [cube_lift_identity, Codes.identity]
  compose value first next := by rw [Codes.compose, CubeSub.lift_compose]
  congruent {_ _} value {_ _} same := Codes.congruent value same.lift

def genericLine {base : Presheaf.{0}} (wall : Map (intervalProduct base) Codes) : Map base wholeLines where
  apply site := wall.apply (genericSite base site)
  natural site sub :=
    (wall.natural (genericSite base site) sub.lift).trans (congrArg wall.apply (generic_restrict base site sub))

structure Boundary {faces : Fin n → Exterior context} (cap : Map context Codes) (walls : Walls faces) : Prop where
  lower : ∀ {d} (index : Fin n) (site : (faces index).face.context.At d),
    Codes.restrict ((genericLine (walls index)).apply site) (CubeSub.close false) = cap.apply site.val
  overlap : ∀ {d} (first next : Fin n) (site : context.At d),
    ∀ (onFirst : (faces first).face.holds site) (onNext : (faces next).face.holds site),
      (genericLine (walls first)).apply ⟨site, onFirst⟩ = (genericLine (walls next)).apply ⟨site, onNext⟩

structure BoundaryCheck (faces : Fin n → Exterior context) where
  test : Map context Codes → Walls faces → Bool
  exact : ∀ cap walls, test cap walls = true ↔ Boundary cap walls

private def intersection (first next : Face context) : Face context where
  holds site := first.holds site ∧ next.holds site
  stable value sub := ⟨first.stable value.1 sub, next.stable value.2 sub⟩

private def onLeft (first next : Face context) : Map (intersection first next).context first.context :=
  ⟨fun site => ⟨site.val, site.property.1⟩, fun _ _ => rfl⟩

private def onRight (first next : Face context) : Map (intersection first next).context next.context :=
  ⟨fun site => ⟨site.val, site.property.2⟩, fun _ _ => rfl⟩

private theorem lower_exact {face : Exterior context} (cap : Map context Codes)
    (wall : Map (intervalProduct face.face.context) Codes) :
    (endpointSite face.face.context false).thenMap wall = (forgetFace face.face).thenMap cap ↔
      ∀ {d} (site : face.face.context.At d),
        Codes.restrict ((genericLine wall).apply site) (CubeSub.close false) = cap.apply site.val := by
  have ends {d} (site : face.face.context.At d) :
      Codes.restrict ((genericLine wall).apply site) (CubeSub.close false) =
        wall.apply ((endpointSite face.face.context false).apply site) :=
    (wall.natural (genericSite face.face.context site) (CubeSub.close false)).trans
      (congrArg wall.apply (generic_endpoint face.face.context site false))
  exact ⟨fun same {_} site => (ends site).trans
    (congrArg (fun (map : Map face.face.context Codes) => map.apply site) same),
      fun checked => Map.equal_of_apply_eq fun site => (ends site).symm.trans (checked site)⟩

private theorem overlap_exact {first next : Exterior context}
    (left : Map (intervalProduct first.face.context) Codes) (right : Map (intervalProduct next.face.context) Codes) :
    (onLeft first.face next.face).thenMap (genericLine left) = (onRight first.face next.face).thenMap (genericLine right) ↔
      ∀ {d} (site : context.At d) (onFirst : first.face.holds site) (onNext : next.face.holds site),
        (genericLine left).apply ⟨site, onFirst⟩ = (genericLine right).apply ⟨site, onNext⟩ := by
  exact ⟨fun same {_} site onFirst onNext =>
      congrArg (fun (map : Map (intersection first.face next.face).context wholeLines) =>
        map.apply ⟨site, onFirst, onNext⟩) same,
    fun checked => Map.equal_of_apply_eq fun site => checked site.val site.property.1 site.property.2⟩

/-- A supplied comparison is used only on the formed lower and
intersection maps of the finite table. -/
structure MapComparison where
  test : ∀ {base : Presheaf.{0}} {family : Presheaf.{1}}, Map base family → Map base family → Bool
  exact : ∀ {base : Presheaf.{0}} {family : Presheaf.{1}} (first next : Map base family),
    test first next = true ↔ first = next

def BoundaryCheck.ofMaps (faces : Fin n → Exterior context) (maps : MapComparison) : BoundaryCheck faces where
  test cap walls :=
    (List.finRange n).all (fun i =>
      maps.test ((endpointSite (faces i).face.context false).thenMap (walls i))
        ((forgetFace (faces i).face).thenMap cap)) &&
    (List.finRange n).all (fun i => (List.finRange n).all (fun j =>
      maps.test ((onLeft (faces i).face (faces j).face).thenMap (genericLine (walls i)))
        ((onRight (faces i).face (faces j).face).thenMap (genericLine (walls j)))))
  exact cap walls := by
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, maps.exact]
    constructor
    · intro accepted
      exact ⟨fun i => (lower_exact (face := faces i) cap (walls i)).mp (accepted.1 i),
        fun i j => (overlap_exact (first := faces i) (next := faces j) (walls i) (walls j)).mp (accepted.2 i j)⟩
    · intro checked
      exact ⟨fun i => (lower_exact (face := faces i) cap (walls i)).mpr (checked.lower i),
        fun i j => (overlap_exact (first := faces i) (next := faces j) (walls i) (walls j)).mpr (checked.overlap i j)⟩

private def codeRow {face : Exterior context} (wall : Map (intervalProduct face.face.context) Codes)
    (site : context.At d) : Partial wholeLines (Extent.atParameter face.face site) where
  value sub active := (genericLine wall).apply ⟨context.restrict site sub, active⟩
  natural sub next active _ :=
    ((genericLine wall).natural ⟨context.restrict site sub, active⟩ next).trans
      (congrArg (genericLine wall).apply (Subtype.ext (context.compose site sub next)))
  congruent same _ _ := congrArg (genericLine wall).apply (Subtype.ext (context.congruent site same))

variable {faces : Fin n → Exterior context} {cap : Map context Codes} {walls : Walls faces}

private def presentation (boundary : Boundary cap walls) (site : context.At d) :
    FinitePartialSystems.Presentation wholeLines (Extent.atParameter (DependentKan.cover faces) site) where
  count := n
  branch index := Extent.atParameter (faces index).face site
  test index sub := (faces index).test.exposed (context.restrict site sub)
  test_iff index sub := (faces index).test.exposed_iff (context.restrict site sub)
  part index := codeRow (walls index) site
  covers _ := Iff.rfl
  agrees sub i j onFirst onNext := boundary.overlap i j (context.restrict site sub) onFirst onNext

/-- Codes already live in the next-sized presheaf, so this assembly
needs no small term standing in for a universe code. -/
def box (boundary : Boundary cap walls) (site : context.At d) : Box universeProjection.{0} d where
  parameter := ()
  extent := Extent.atParameter (DependentKan.cover faces) site
  cap := cap.apply site
  side := ⟨(presentation boundary site).assemble.value, (presentation boundary site).assemble.natural,
    (presentation boundary site).assemble.congruent⟩
  capAt := rfl
  sideAt _ _ := rfl
  lower sub active := by
    obtain ⟨index, onRow⟩ := active
    have side := (presentation boundary site).assemble_on sub ⟨index, onRow⟩ index onRow
    change Codes.restrict ((presentation boundary site).assemble.value sub ⟨index, onRow⟩)
      (CubeSub.close false) = Codes.restrict (cap.apply site) sub
    rw [side]
    exact (boundary.lower index ⟨context.restrict site sub, onRow⟩).trans (cap.natural site sub).symm

theorem box_row (boundary : Boundary cap walls) (site : context.At d) (sub : CubeSub d e)
    (active : (box boundary site).extent.holds sub) (index : Fin n)
    (onRow : (faces index).face.holds (context.restrict site sub)) :
    (box boundary site).side.value sub active = (genericLine (walls index)).apply ⟨context.restrict site sub, onRow⟩ :=
  (presentation boundary site).assemble_on sub active index onRow

private theorem cover_allowed (site : context.At d) : (arity : Nat) → (faces : Fin arity → Exterior context) →
    Cofibrations.original.allows (Extent.atParameter (DependentKan.cover faces) site)
  | 0, _ => by
    refine ⟨.bottom, Extent.ext_holds fun probe => ⟨?_, ?_⟩⟩
    · intro impossible; exact Bool.noConfusion impossible
    · rintro ⟨row, _⟩; exact row.elim0
  | arity+1, faces => by
    obtain ⟨first, selectedFirst⟩ := (faces 0).presented site
    obtain ⟨next, selectedNext⟩ := cover_allowed site arity (fun index => faces index.succ)
    refine ⟨.join first next, ?_⟩
    rw [← Extent.formula_union, ← selectedFirst, selectedNext]
    apply Extent.ext_holds
    intro e probe
    constructor
    · rintro (root | ⟨index, active⟩)
      · exact ⟨0, root⟩
      · exact ⟨index.succ, active⟩
    · rintro ⟨index, active⟩
      exact Fin.cases (fun h => Or.inl h) (fun i h => Or.inr ⟨i, h⟩) index active

theorem box_allowed (boundary : Boundary cap walls) (site : context.At d) :
    Cofibrations.original.allows (box boundary site).extent :=
  cover_allowed site n faces

def extentTest (boundary : Boundary cap walls) (site : context.At d) (probe : CubeSub d e) :
    Decidable ((box boundary site).extent.holds probe) :=
  decidable_of_iff (((presentation boundary site).select probe).isSome = true)
    ((presentation boundary site).select_iff probe)

theorem box_restrict (boundary : Boundary cap walls) (site : context.At d) (sub : CubeSub d e) :
    (box boundary site).pull sub = box boundary (context.restrict site sub) := by
  have extent {f : Nat} (probe : CubeSub e f) :
      ((box boundary site).pull sub).extent.holds probe ↔ (box boundary (context.restrict site sub)).extent.holds probe := by
    change (DependentKan.cover faces).holds (context.restrict site (sub.thenDo probe)) ↔
      (DependentKan.cover faces).holds (context.restrict (context.restrict site sub) probe)
    rw [context.compose]
  apply Box.ext_components (left := (box boundary site).pull sub)
    (right := box boundary (context.restrict site sub)) rfl (Extent.ext_holds extent) (cap.natural site sub)
  intro f probe old next
  have active := old
  obtain ⟨index, active⟩ := active
  have here : (faces index).face.holds (context.restrict (context.restrict site sub) probe) :=
    (context.compose site sub probe).symm ▸ active
  exact (box_row boundary site (sub.thenDo probe) old index active).trans
    ((congrArg (genericLine (walls index)).apply (Subtype.ext (context.compose site sub probe).symm)).trans
      (box_row boundary (context.restrict site sub) probe next index here).symm)

/-- At each site compute the chart code with the finite active-row
test, then use the exact chosen universe law to assemble a natural map. -/
def compose (boundary : Boundary cap walls) : Map context Codes where
  apply site := KanKernel.computeRussellCode (box boundary site) (box_allowed boundary site) (extentTest boundary site)
  natural site sub := by
    rw [KanKernel.computeRussellCode_exact, KanKernel.computeRussellCode_exact]
    exact (universeKan.natural (box boundary site) _ sub).trans
      (universeKan.compose_equal (box_restrict boundary site sub) _ _)

theorem compose_exact (boundary : Boundary cap walls) (site : context.At d) :
    (compose boundary).apply site = universeKan.compose (box boundary site) (box_allowed boundary site) :=
  KanKernel.computeRussellCode_exact _ _ _

theorem compose_on_row (boundary : Boundary cap walls) (site : context.At d) (sub : CubeSub d e) (index : Fin n)
    (onRow : (faces index).face.holds (context.restrict site sub)) :
    Codes.restrict ((compose boundary).apply site) sub =
      Codes.restrict ((genericLine (walls index)).apply ⟨context.restrict site sub, onRow⟩) (CubeSub.close true) := by
  rw [compose_exact, universeKan.onSide (box boundary site) _ sub ⟨index, onRow⟩]
  exact congrArg (fun code => Codes.restrict code (CubeSub.close true))
    (box_row boundary site sub ⟨index, onRow⟩ index onRow)

section Substitution

variable {localContext : Presheaf.{0}} (change : Map localContext context)

def reindexWalls (wall : Walls faces) : Walls (fun i => (faces i).pull change) :=
  fun i => (liftDimension ((faces i).face.contextMap change)).thenMap (wall i)

private theorem genericLine_pull {X Y : Presheaf.{0}} (map : Map X Y)
    (wall : Map (intervalProduct Y) Codes) (site : X.At d) :
    (genericLine ((liftDimension map).thenMap wall)).apply site = (genericLine wall).apply (map.apply site) :=
  congrArg wall.apply (Prod.ext (map.natural site CubeSub.weaken).symm rfl)

theorem reindexWalls_value (index : Fin n) (site : ((faces index).pull change).face.context.At d) :
    (genericLine (reindexWalls change walls index)).apply site =
      (genericLine (walls index)).apply (((faces index).face.contextMap change).apply site) :=
  genericLine_pull ((faces index).face.contextMap change) (walls index) site

theorem Boundary.reindex (boundary : Boundary cap walls) :
    Boundary (change.thenMap cap) (reindexWalls change walls) where
  lower index site :=
    (congrArg (fun code => Codes.restrict code (CubeSub.close false))
      (reindexWalls_value change index site)).trans (boundary.lower index (((faces index).face.contextMap change).apply site))
  overlap first next site onFirst onNext :=
    (reindexWalls_value change first ⟨site, onFirst⟩).trans
      ((boundary.overlap first next (change.apply site) onFirst onNext).trans
        (reindexWalls_value change next ⟨site, onNext⟩).symm)

theorem box_reindex (boundary : Boundary cap walls) (site : localContext.At d) :
    box (boundary.reindex change) site = box boundary (change.apply site) := by
  have extent {e : Nat} (probe : CubeSub d e) :
      (box (boundary.reindex change) site).extent.holds probe ↔ (box boundary (change.apply site)).extent.holds probe := by
    change (∃ i, (faces i).face.holds (change.apply (localContext.restrict site probe))) ↔
      ∃ i, (faces i).face.holds (context.restrict (change.apply site) probe)
    rw [change.natural]
  apply Box.ext_components (left := box (boundary.reindex change) site)
    (right := box boundary (change.apply site)) rfl (Extent.ext_holds extent) rfl
  intro e probe old next
  have active := old
  obtain ⟨index, active⟩ := active
  have afterChange : (faces index).face.holds (change.apply (localContext.restrict site probe)) := active
  have afterPull : (faces index).face.holds (context.restrict (change.apply site) probe) :=
    (change.natural site probe).symm ▸ afterChange
  have point : ((faces index).face.contextMap change).apply ⟨localContext.restrict site probe, active⟩ =
      ⟨context.restrict (change.apply site) probe, afterPull⟩ := Subtype.ext (change.natural site probe).symm
  exact (box_row (boundary.reindex change) site probe old index active).trans
    ((reindexWalls_value change index ⟨localContext.restrict site probe, active⟩).trans
      ((congrArg (genericLine (walls index)).apply point).trans
        (box_row boundary (change.apply site) probe next index afterPull).symm))

theorem compose_reindex (boundary : Boundary cap walls) :
    compose (boundary.reindex change) = change.thenMap (compose boundary) := by
  apply Map.equal_of_apply_eq
  intro d site
  change (compose (boundary.reindex change)).apply site = (compose boundary).apply (change.apply site)
  rw [compose_exact, compose_exact]
  exact universeKan.compose_equal (box_reindex change boundary site) _ _

theorem decoded_reindex (boundary : Boundary cap walls) :
    Russell.decodeFibrant (compose (boundary.reindex change)) =
      (Russell.decodeFibrant (compose boundary)).reindex change := by
  rw [compose_reindex]
  exact DependentRussell.reuse_substitute (compose boundary) change

end Substitution

/-- A finite face presentation carries its exact boundary test. The
scoped constructor obtains the faces from actual dimension expressions. -/
structure Rules {context : Presheaf.{0}} (scope : Telescope context count) (arity : Nat) where
  faces : Fin arity → Exterior context
  checking : BoundaryCheck faces

def Rules.scoped {context : Presheaf.{0}} (scope : Telescope context count)
    (guard : Fin arity → Dimension scope.dimensionCount)
    (checking : BoundaryCheck (fun i => Exterior.scoped scope (guard i))) : Rules scope arity :=
  ⟨fun i => Exterior.scoped scope (guard i), checking⟩

abbrev Rules.sideScope {context : Presheaf.{0}} {scope : Telescope context count}
    (written : Rules scope arity) (index : Fin arity) :=
  Telescope.dimension (Telescope.face scope (written.faces index).face)

/-- A larger-universe code expression has its own recursive grammar.
Smaller ordinary expressions enter by the existing written Russell
operations. Each whole wall binds a fresh dimension on its own face. -/
inductive CodeTerm : {context : Presheaf.{0}} → {count : Nat} → Telescope context count → Type 1
  | written {context : Presheaf.{0}} {scope : Telescope context count} : WrittenRussell scope → CodeTerm scope
  | substitute {context next : Presheaf.{0}} {scope : Telescope context count}
      (nextScope : Telescope next nextCount) {change : Map next context} (written : Code next scope change) :
      CodeTerm scope → CodeTerm nextScope
  | compose {context : Presheaf.{0}} {scope : Telescope context count}
      (rules : Rules scope arity) (cap : CodeTerm scope)
      (walls : (index : Fin arity) → CodeTerm (rules.sideScope index)) : CodeTerm scope

inductive Elaborates (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    CodeTerm scope → Map context Codes → Prop
  | written {context : Presheaf.{0}} {scope : Telescope context count} (term : WrittenRussell scope)
      {selected : Map context Codes} (read : term.infer registry = some selected) :
      Elaborates registry (.written term) selected
  | substitute {context next : Presheaf.{0}} {scope : Telescope context count}
      (nextScope : Telescope next nextCount) {change : Map next context} (written : Code next scope change)
      {term : CodeTerm scope} {selected : Map context Codes} (read : Elaborates registry term selected) :
      Elaborates registry (.substitute nextScope written term) (change.thenMap selected)
  | compose {context : Presheaf.{0}} {scope : Telescope context count}
      (rules : Rules scope arity) {cap : CodeTerm scope}
      {walls : (index : Fin arity) → CodeTerm (rules.sideScope index)}
      {lower : Map context Codes} {sides : Walls rules.faces}
      (capRead : Elaborates registry cap lower) (wallReads : ∀ i, Elaborates registry (walls i) (sides i))
      (ready : rules.checking.test lower sides = true) :
      Elaborates registry (.compose rules cap walls) (compose ((rules.checking.exact _ _).mp ready))

namespace CodeTerm

private abbrev Checked {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (term : CodeTerm scope) :=
  {selected : Map context Codes // Elaborates registry term selected}

def certify (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    (term : CodeTerm scope) → Option (Checked registry term)
  | _, _, _, .written term =>
    match read : term.infer registry with
    | none => none
    | some selected => some ⟨selected, .written term read⟩
  | _, _, _, .substitute nextScope substitution term => do
    let old ← certify registry term
    return ⟨_, .substitute nextScope substitution old.property⟩
  | _, _, _, .compose rules cap walls => do
    let lower ← certify registry cap
    let checked ← allTable (fun i => certify registry (walls i))
    if ready : rules.checking.test lower.val (fun i => (checked i).val) = true then
      some ⟨_, .compose rules lower.property (fun i => (checked i).property) ready⟩
    else none

theorem certify_complete {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {term : CodeTerm scope} {code : Map context Codes}
    (checked : Elaborates registry term code) :
    term.certify registry = some ⟨code, checked⟩ := by
  induction checked with
  | written term read =>
    simp only [certify]
    split
    · rename_i missing
      rw [read] at missing
      contradiction
    · rename_i observed selected
      cases Option.some.inj (selected.symm.trans read)
      rfl
  | substitute nextScope written read ih =>
    simp only [certify, ih, Option.bind_eq_bind, Option.bind_some, Pure.pure]
  | compose rules capRead wallReads ready capIH wallIH =>
    have gathered := allTable_complete _ _ wallIH
    simp only [certify, capIH, gathered, Option.bind_eq_bind, Option.bind_some, dite_eq_left ready]

def infer {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (term : CodeTerm scope) : Option (Map context Codes) :=
  (term.certify registry).map Subtype.val

theorem infer_iff {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (term : CodeTerm scope) (selected : Map context Codes) :
    term.infer registry = some selected ↔ Elaborates registry term selected := by
  constructor
  · intro found
    obtain ⟨checked, _, rfl⟩ := Option.map_eq_some_iff.mp found
    exact checked.property
  · intro checked
    unfold infer
    rw [certify_complete checked, Option.map_some]

theorem reject_iff {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (term : CodeTerm scope) :
    term.infer registry = none ↔ ∀ selected, ¬ Elaborates registry term selected := by
  constructor
  · intro failure code read
    have present := (infer_iff _ _ _).mpr read
    rw [failure] at present
    cases present
  · intro noDerivation
    cases found : term.infer registry with
    | none => rfl
    | some code => exact (noDerivation code ((infer_iff _ _ _).mp found)).elim

theorem compose_accepts_iff {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (rules : Rules scope arity) (cap : CodeTerm scope)
    (walls : (i : Fin arity) → CodeTerm (rules.sideScope i)) :
    ((CodeTerm.compose rules cap walls).infer registry).isSome = true ↔
      ∃ (lower : Map context Codes) (sides : Walls rules.faces),
        Elaborates registry cap lower ∧ (∀ i, Elaborates registry (walls i) (sides i)) ∧ Boundary lower sides := by
  constructor
  · intro accepted
    cases found : (CodeTerm.compose rules cap walls).infer registry with
    | none => rw [found] at accepted; cases accepted
    | some code =>
      have checked := (infer_iff registry (.compose rules cap walls) code).mp found
      cases checked with
      | compose _ capRead wallReads ready =>
        exact ⟨_, _, capRead, wallReads, (rules.checking.exact _ _).mp ready⟩
  · rintro ⟨capCode, wallCodes, capRead, wallReads, boundary⟩
    have ready := (rules.checking.exact capCode wallCodes).mpr boundary
    rw [(infer_iff _ _ _).mpr (.compose rules capRead wallReads ready)]
    rfl

def reuse {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (term : CodeTerm scope) : Option (WrittenRussell.Formed (context := context)) :=
  (term.infer registry).map (fun code => ⟨code, DependentRussell.form code⟩)

theorem reuse_exact {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {term : CodeTerm scope} {selected : Map context Codes}
    (accepted : Elaborates registry term selected) :
    term.reuse registry = some ⟨selected, DependentRussell.form selected⟩ := by
  unfold reuse
  rw [(infer_iff _ _ _).mpr accepted, Option.map_some]

theorem infer_substitute {context next : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (nextScope : Telescope next nextCount)
    {change : Map next context} (written : Code next scope change) (term : CodeTerm scope) :
    (CodeTerm.substitute nextScope written term).infer registry =
      (term.infer registry).map (fun codes => change.thenMap codes) := by
  simp only [infer, certify]
  cases term.certify registry <;> rfl

def reindexedRules {context next : Presheaf.{0}} {scope : Telescope context count}
    (nextScope : Telescope next nextCount) (rules : Rules scope arity) (change : Map next context)
    (check : BoundaryCheck (fun i => (rules.faces i).pull change)) : Rules nextScope arity :=
  ⟨fun i => (rules.faces i).pull change, check⟩

/-- Push a written mixed substitution into the cap and into every
whole wall, using the lift of its actual face map under the new dimension. -/
def reindexComposition {context next : Presheaf.{0}} {scope : Telescope context count}
    (nextScope : Telescope next nextCount) (rules : Rules scope arity) {change : Map next context}
    (substitution : Code next scope change) (check : BoundaryCheck (fun i => (rules.faces i).pull change))
    (cap : CodeTerm scope) (walls : (i : Fin arity) → CodeTerm (rules.sideScope i)) : CodeTerm nextScope :=
  let pulled := reindexedRules nextScope rules change check
  .compose pulled (.substitute nextScope substitution cap) fun index =>
    .substitute (pulled.sideScope index)
      (Code.factor (rules.sideScope index) (liftDimension ((rules.faces index).face.contextMap change))) (walls index)

theorem reindexComposition_exact {context next : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (nextScope : Telescope next nextCount)
    {rules : Rules scope arity} {change : Map next context} (substitution : Code next scope change)
    (check : BoundaryCheck (fun i => (rules.faces i).pull change))
    {cap : CodeTerm scope} {walls : (i : Fin arity) → CodeTerm (rules.sideScope i)} {selected : Map context Codes}
    (accepted : (CodeTerm.compose rules cap walls).infer registry = some selected) :
    (reindexComposition nextScope rules substitution check cap walls).infer registry = some (change.thenMap selected) := by
  have accepted := (infer_iff _ _ _).mp accepted
  cases accepted with
  | compose _ capRead wallReads ready =>
    let pulled := reindexedRules nextScope rules change check
    let wallCode := fun i => Code.factor (rules.sideScope i) (liftDimension ((rules.faces i).face.contextMap change))
    let prior := (rules.checking.exact _ _).mp ready
    let boundary := prior.reindex change
    have newCap := Elaborates.substitute nextScope substitution capRead
    have newWalls i := Elaborates.substitute (pulled.sideScope i) (wallCode i) (wallReads i)
    have verified := (check.exact _ _).mpr boundary
    have result := Elaborates.compose pulled newCap newWalls verified
    have rechecked := (infer_iff _ _ _).mpr result
    exact rechecked.trans (congrArg some (compose_reindex change prior))

theorem reindexComposition_reuse {context next : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (nextScope : Telescope next nextCount)
    {rules : Rules scope arity} {change : Map next context} (substitution : Code next scope change)
    (check : BoundaryCheck (fun i => (rules.faces i).pull change))
    {cap : CodeTerm scope} {walls : (i : Fin arity) → CodeTerm (rules.sideScope i)} {selected : Map context Codes}
    (accepted : (CodeTerm.compose rules cap walls).infer registry = some selected) :
    (reindexComposition nextScope rules substitution check cap walls).reuse registry =
      some ⟨change.thenMap selected, DependentRussell.form (change.thenMap selected)⟩ ∧
      Russell.decodeFibrant (change.thenMap selected) = (Russell.decodeFibrant selected).reindex change :=
  ⟨reuse_exact ((infer_iff _ _ _).mp (reindexComposition_exact nextScope substitution check accepted)),
    DependentRussell.reuse_substitute selected change⟩

end CodeTerm

namespace Example

open PresheafNat (terminal fibrantNat discreteMotive)
open ScheduledRussellProducts (Small)

private abbrev scope := Telescope.empty terminal

private def noConversions : Conversions := ⟨fun _ _ => none⟩

private def upperFace (_ : Fin 1) : Exterior terminal := Exterior.scoped scope .top

private noncomputable def equalityQueries : MapComparison where
  test first next := by classical exact decide (first = next)
  exact first next := by
    classical
    change decide (first = next) = true ↔ first = next
    exact ⟨of_decide_eq_true, decide_eq_true⟩

private noncomputable def rules : Rules scope 1 := ⟨upperFace, BoundaryCheck.ofMaps upperFace equalityQueries⟩

private def quoteNat : CodeTerm scope :=
  .written (.quoteType (.given (.given fibrantNat) ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩))

private def singleton : Small.{0} terminal :=
  (discreteMotive (fun _ => Fin 1)).reindex PresheafNat.zero

private def quoteSingleton : CodeTerm scope :=
  .written (.quoteType (.given (.given singleton)
    ⟨⟨fun site => ⟨site, (0 : Fin 1)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩))

private abbrev natCode : Map terminal Codes := fibrantNat.classify
private abbrev singletonCode : Map terminal Codes := singleton.classify

private def toBase (index : Fin 1) : Map (intervalProduct (upperFace index).face.context) terminal :=
  (forgetDimension _).thenMap (forgetFace (upperFace index).face)

private noncomputable def wholeWall (i : Fin 1) : CodeTerm (rules.sideScope i) :=
  .substitute (rules.sideScope i) (Code.factor scope (toBase i)) quoteNat

private def wallCodes : Walls upperFace := fun i => (toBase i).thenMap natCode

private theorem nat_read : Elaborates noConversions quoteNat natCode := .written _ rfl

private theorem wall_read (i : Fin 1) : Elaborates noConversions (wholeWall i) (wallCodes i) :=
  .substitute _ _ nat_read

private theorem same_boundaries : Boundary natCode wallCodes where
  lower index site := by
    obtain ⟨⟨⟩, active⟩ := site
    exact natCode.natural () (CubeSub.close false)
  overlap i j site onFirst onNext := by
    have equal : i = j := Subsingleton.elim _ _
    subst j
    rfl

private theorem active (site : terminal.At d) : (upperFace 0).face.holds site := by
  change (NeutralSpines.DimensionCode.ofExpression ((.top : Dimension scope.dimensionCount).subst (scope.dimensionSub site))).val.erase.eval
    ([].contains : CCHMGeometry.Literal → Bool) = true
  rw [NeutralSpines.DimensionCode.ofExpression_eval]
  rfl

private theorem computed_nat_code : compose same_boundaries = natCode := by
  apply Map.equal_of_apply_eq
  intro d site
  cases site
  have upper := compose_on_row same_boundaries (d := d) () CubeSub.identity 0 (active _)
  exact (Codes.identity _).symm.trans (upper.trans (natCode.natural () (CubeSub.close true)))

/-- Actual written type quotation supplies both the cap and the whole
side under its face and dimension. The selected result forms Nat again. -/
theorem quotation_box_reuses_nat :
    (CodeTerm.compose rules quoteNat wholeWall).reuse noConversions =
      some ⟨natCode, DependentRussell.form natCode⟩ ∧ Russell.decodeFibrant natCode = fibrantNat := by
  have constructed := Elaborates.compose rules nat_read wall_read ((rules.checking.exact _ _).mpr same_boundaries)
  exact ⟨computed_nat_code ▸ CodeTerm.reuse_exact constructed, Russell.decodeFibrant_classify fibrantNat⟩

private theorem distinct_codes : natCode ≠ singletonCode := by
  intro equal
  have types := congrArg (fun map : Map terminal Codes => Russell.decodeFibrant map) equal
  rw [Russell.decodeFibrant_classify, Russell.decodeFibrant_classify] at types
  have fibres : Nat = Fin 1 := congrArg (fun type : Small.{0} terminal => type.family.fibre (d := 0) ()) types
  have one : Subsingleton (Fin 1) := inferInstance
  have nats : Subsingleton Nat := fibres.symm ▸ one
  exact Nat.zero_ne_one (nats.allEq 0 1)

theorem mismatched_quote_rejected :
    (CodeTerm.compose rules quoteSingleton wholeWall).infer noConversions = none := by
  apply (CodeTerm.reject_iff _ _).mpr
  intro selected accepted
  cases accepted with
  | compose _ read sides ready =>
    have lower := Option.some.inj (((CodeTerm.infer_iff _ _ _).mpr read).symm.trans
      (show quoteSingleton.infer noConversions = some singletonCode from rfl))
    have walls := funext fun i => Option.some.inj
      (((CodeTerm.infer_iff _ _ _).mpr (sides i)).symm.trans
        ((CodeTerm.infer_iff _ _ _).mpr (wall_read i)))
    have boundary := (rules.checking.exact _ _).mp ready
    rw [lower, walls] at boundary
    apply distinct_codes
    apply Map.equal_of_apply_eq
    intro d site
    exact (same_boundaries.lower 0 ⟨site, active site⟩).symm.trans
      (boundary.lower 0 ⟨site, active site⟩)

end Example

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.UniverseComposition
