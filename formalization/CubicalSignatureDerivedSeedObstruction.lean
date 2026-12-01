import CubicalSignatureRelativeSeedRoofFibres
import CubicalSignatureSeedLiftComparison

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.DerivedSeedObstruction

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open BoundSides (CubeSub Dimension)
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict)
open SeedLiftComparison.CertifiedSeedObstruction (swapDiagram pointDiagram forget certified)
open AppendConstruction FiniteRawScope RawPrefixRecovery.ScopedDependencyAssembly

private abbrev V : Presheaf.{0} := swapDiagram.carrier ()
private abbrev Point : Presheaf.{0} := pointDiagram.carrier ()

private def BoolDisc : Presheaf.{0} where
  At _ := Bool
  restrict b _ := b
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def Space : Presheaf.{0} where
  At d := V.At d × Bool
  restrict point sub := (V.restrict point.1 sub, point.2)
  identity point := Prod.ext (V.identity point.1) rfl
  compose point first next := Prod.ext (V.compose point.1 first next) rfl
  congruent := by
    intro _ _ point _ _ same
    exact Prod.ext (V.congruent point.1 same) rfl

private def sort : SortCategory.{0,0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  thenDo _ _ := ()
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := rfl

private def diagram (A : Presheaf.{0}) : Diagram.{0,0,0} sort where
  carrier _ := A
  arrow _ := Map.identityMap A
  identity _ := rfl
  compose _ _ _ := rfl

private def diagramMap {A B : Presheaf.{0}} (move : Map A B) :
    DiagramMap (diagram A) (diagram B) :=
  ⟨fun _ => move, fun _ _ => rfl⟩

private def chain : DiagramChain DirectedStages.natural sort where
  stage _ := diagram Point
  advance _ := CoverModels.identity _
  identity _ := rfl
  compose _ _ _ := rfl

private def tagged (bit : Bool) : Space.At 0 := (fun _ => bit, false)
private def outputOf (point : Space.At 0) : Space.At 0 := (fun _ => false, point.1 Fin.elim0)
private def bitMap : Map Space BoolDisc := ⟨Prod.snd, fun _ _ => rfl⟩
private def intoSpace : Map V Space := ⟨fun point => (point, false), fun _ _ => rfl⟩
private def constantVertex (bit : Bool) : Map Point V := ⟨fun _ _ => bit, fun _ _ => rfl⟩
private def collapseToPoint : Map V Point := forget.component ()

private noncomputable def collapseCert : LeftLeg Cofibrations.original (diagramMap collapseToPoint) :=
  fun _ => certified Cofibrations.original ()

private def soleNames : Names Unit sort.Obj where
  lookup _ := some ()
  denotes _ _ := True
  exact _ value := by cases value; simp

private def noneNames (A : Type) : Names Unit A where
  lookup _ := none
  denotes _ _ := False
  exact _ _ := by simp

private def rootNames : Names Unit PUnit where
  lookup _ := some PUnit.unit
  denotes _ _ := True
  exact _ _ := by simp

private def table : Table Unit Unit Unit PUnit Unit where
  names := rootNames
  declare _ := .product PUnit (noneNames _) (fun _ => .literal () 0)
    (.result (noneNames _) (.literal () 0))

private def body : Body (J := sort) table where
  arguments _ := .extend .empty (noneNames _) (fun _ => none)
  IndexLaw _ _ := PEmpty
  index name := name.elim
  Identity := PEmpty
  identity name := name.elim

private def layouts : WrittenLayouts body where
  roots := ConstructorOperands.Layout.unit
  binders _ := .product ConstructorOperands.Layout.unit .result
  indices := ⟨[], fun tag => tag.2.2.elim⟩
  cells := FiniteNamedCompiler.Cover.empty

private def sortEq : DecidableEq sort.Obj := inferInstanceAs (DecidableEq Unit)
private def arrowEq (_ _ : Unit) : DecidableEq Unit := inferInstance

/-- The new operation is actually compiled from guard-free unary
    raw syntax, with its input and output in cube degree zero. -/
def accepted : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) chain soleNames sortEq :=
  ⟨PUnit, Unit, table, body, (layouts.compile chain soleNames sortEq arrowEq).get (by decide)⟩

def oldTable : Table Unit Unit Unit PEmpty Unit :=
  ⟨noneNames _, fun root => root.elim⟩

def oldHeader : Table.Checked soleNames oldTable :=
  ⟨fun root => root.elim⟩

def oldBody : Body (J := sort) oldTable where
  arguments op := op.1.elim
  IndexLaw _ _ := PEmpty
  index name := name.elim
  Identity := PEmpty
  identity name := name.elim

private def oldParts (part : PEmpty) : PrefixLimits.Prefix (C := chain) oldHeader oldBody :=
  part.elim

private theorem oldCover : PrefixLimits.Cover oldHeader oldBody oldParts :=
  PrefixLimits.Cover.of_roots oldHeader oldBody (parts := oldParts)
    (fun root => root.elim) (fun name => name.elim) (fun name => name.elim)

private noncomputable def emptyRows (A : Presheaf.{0}) :
    RowImage.Rows (oldHeader.signature.profile chain) (diagram A) where
  Row _ := PEmpty
  input row _ := row.elim
  output row := row.elim

private noncomputable def oldModel (A : Presheaf.{0}) : RoofLocalization.Model oldCover sortEq :=
  ⟨diagram A, emptyRows A, ⟨⟨fun {_} row => row.elim, fun {op} => op.1.elim,
    fun {_} row => row.elim⟩, by
      intro i d law
      cases law with
      | index name => exact name.elim
      | endpoint name _ => exact name.elim⟩⟩

private noncomputable def oldMap {A B : Presheaf.{0}} (map : Map A B) :
    RoofLocalization.Strict oldCover (oldModel A) (oldModel B) :=
  ⟨diagramMap map, ⟨PEmpty.elim, fun row _ => row.elim, fun row => row.elim⟩⟩

private noncomputable abbrev oldGraph := RoofLocalization.graph (sortEq := sortEq) oldCover Cofibrations.original

/-- The two strict old seed arrows coincide after localization,
    using the underlying certified table projection with both sections. -/
theorem old_seed_arrows_coincide :
    oldGraph.map (oldMap ((constantVertex false).thenMap intoSpace)) =
      oldGraph.map (oldMap ((constantVertex true).thenMap intoSpace)) := by
  let collapsed := oldMap collapseToPoint
  let inverse := RoofLocalization.graph_inverts oldCover Cofibrations.original collapsed collapseCert
  have same : oldGraph.map (oldMap (constantVertex false)) = oldGraph.map (oldMap (constantVertex true)) :=
    RoofLocalization.Inverse.cancel_right inverse
      ((oldGraph.map_comp (oldMap (constantVertex false)) collapsed).symm.trans
        (oldGraph.map_comp (oldMap (constantVertex true)) collapsed))
  have exactComposite (bit : Bool) :
      (RoofLocalization.strictCategory oldCover sortEq).thenDo (oldMap (constantVertex bit)) (oldMap intoSpace) =
        oldMap ((constantVertex bit).thenMap intoSpace) :=
    RoofLocalization.Strict.ext oldCover rfl (fun _ row => row.elim)
  exact (congrArg oldGraph.map (exactComposite false)).symm.trans
    ((oldGraph.map_comp (oldMap (constantVertex false)) (oldMap intoSpace)).trans
      ((congrArg (fun arrow => (RoofLocalization.roofCategory oldCover sortEq Cofibrations.original).thenDo arrow
          (oldGraph.map (oldMap intoSpace))) same).trans
        ((oldGraph.map_comp (oldMap (constantVertex true)) (oldMap intoSpace)).symm.trans
          (congrArg oldGraph.map (exactComposite true)))))

section FibreRead

local instance faceDecision (side : Bool) {d : Nat} (sub : CubeSub 1 d) :
    Decidable ((Extent.newest 0 side).holds sub) := Extent.newestDecidable side sub

private abbrev endFaces : Extent 1 := (Extent.newest 0 false).union (Extent.newest 0 true)

private def zeroSub (d : Nat) : CubeSub 0 d := Fin.elim0

private theorem unique_zero {d : Nat} (first next : CubeSub 0 d) : first = next :=
  funext fun name => name.elim0

private def endpoints {A : Presheaf.{0}} (first next : A.At 0) : Partial A endFaces := by
  refine ⟨fun {d} sub _ => if h : (Extent.newest 0 false).holds sub then A.restrict first (zeroSub d)
    else A.restrict next (zeroSub d), ?_, ?_⟩
  · intro d e sub further present after
    rcases present with zero | one
    · have late := (Extent.newest 0 false).stable zero further
      rw [dite_eq_left zero, dite_eq_left late, A.compose, unique_zero ((zeroSub d).thenDo further) (zeroSub e)]
    · have late := (Extent.newest 0 true).stable one further
      rw [dite_eq_right (fun zero => Extent.newest_disjoint sub zero one),
          dite_eq_right (fun zero => Extent.newest_disjoint (sub.thenDo further) zero late),
          A.compose, unique_zero ((zeroSub d).thenDo further) (zeroSub e)]
  · intro d sub further same firstActive nextActive
    have agree := (Extent.newest 0 false).congruent same
    by_cases zero : (Extent.newest 0 false).holds sub
    · rw [dite_eq_left zero, dite_eq_left (agree.mp zero)]
    · rw [dite_eq_right zero, dite_eq_right (fun there => zero (agree.mpr there))]

private theorem endpoints_known {A : Presheaf.{0}} (first next : A.At 0) (side : Bool)
    (active : endFaces.holds (CubeSub.close (d := 0) side)) :
    (endpoints first next).value (CubeSub.close (d := 0) side) active = if side then next else first := by
  cases side
  · have activeFalse : (Extent.newest 0 false).holds (CubeSub.close (d := 0) false) := by decide
    change (if h : (Extent.newest 0 false).holds (CubeSub.close (d := 0) false) then A.restrict first (zeroSub 0)
      else A.restrict next (zeroSub 0)) = first
    rw [dite_eq_left activeFalse, unique_zero (zeroSub 0) CubeSub.identity, A.identity]
  · have activeTrue : (Extent.newest 0 true).holds (CubeSub.close (d := 0) true) := by decide
    change (if h : (Extent.newest 0 false).holds (CubeSub.close (d := 0) true) then A.restrict first (zeroSub 0)
      else A.restrict next (zeroSub 0)) = next
    rw [dite_eq_right (fun zero => Extent.newest_disjoint _ zero activeTrue),
      unique_zero (zeroSub 0) CubeSub.identity, A.identity]

/-- A vertex label with discrete codomain cannot distinguish two
    vertices over the same value of a certified map. -/
private theorem labels_in_fibre {A B : Presheaf.{0}} {p : Map A B}
    (lifts : CubeLifting.HasFillers p Cofibrations.original) (label : Map A BoolDisc)
    {first next : A.At 0} (same : p.apply first = p.apply next) :
    label.apply first = label.apply next := by
  let parameter := B.restrict (p.apply first) CubeSub.weaken
  let boundary := endpoints first next
  have allowed : Cofibrations.original.allows endFaces :=
    Cofibrations.original.union (Extent.newest_allowed 0 false) (Extent.newest_allowed 0 true)
  have over : CubeLifting.OnCube p parameter boundary := by
    intro d sub active
    change p.apply (if h : (Extent.newest 0 false).holds sub then A.restrict first (zeroSub d)
      else A.restrict next (zeroSub d)) = B.restrict parameter sub
    have endpoint : B.restrict parameter sub = B.restrict (p.apply first) (zeroSub d) :=
      (B.compose (p.apply first) CubeSub.weaken sub).trans
        (congrArg (B.restrict (p.apply first)) (unique_zero _ _))
    by_cases firstSide : (Extent.newest 0 false).holds sub
    · rw [dite_eq_left firstSide]
      exact (p.natural first _).symm.trans endpoint.symm
    · rw [dite_eq_right firstSide]
      exact (p.natural next _).symm.trans
        ((congrArg (fun point => B.restrict point _) same.symm).trans endpoint.symm)
  let line := lifts endFaces allowed parameter boundary over
  have a0 : endFaces.holds (CubeSub.close (d := 0) false) := Or.inl (by decide)
  have a1 : endFaces.holds (CubeSub.close (d := 0) true) := Or.inr (by decide)
  exact ((congrArg label.apply ((line.agrees _ a0).trans (endpoints_known first next false a0))).symm.trans
    ((label.natural line.value (CubeSub.close false)).symm.trans
      ((label.natural line.value (CubeSub.close true)).trans
        (congrArg label.apply ((line.agrees _ a1).trans (endpoints_known first next true a1))))))

end FibreRead

section Model

def operation : accepted.signature.Operation := ⟨PUnit.unit, PUnit.unit⟩

private theorem only_operation (op : accepted.signature.Operation) : op = operation := by
  rcases op with ⟨root, choice⟩
  cases root
  cases choice
  rfl

private def slot : (accepted.signature.head operation).inputs.scope.Variable := .inr PUnit.unit

def terminalRows : accepted.Rows (diagram Space) where
  Row _ := Space.At 0
  input {op} row supplied := by
    cases only_operation op
    rcases supplied with no | one
    · exact no.elim
    · exact row
  output {op} row := by
    cases only_operation op
    exact outputOf row

theorem terminalFull : accepted.Full terminalRows := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro op first next same
    cases only_operation op
    exact congrArg outputOf (same slot)
  · intro op env checks
    cases only_operation op
    refine ⟨env slot, ?_⟩
    rintro (no | one)
    · exact no.elim
    · cases one
      rfl
  · intro op row guard
    cases only_operation op
    rcases guard with no | ⟨someSlot, impossible⟩
    · exact no.elim
    · cases impossible
  · intro i d law
    cases law with
    | index name => exact name.elim
    | endpoint name _ => exact name.elim

private theorem terminalSeparated : RowImage.Separated terminalRows := by
  intro op first next same
  cases only_operation op
  exact same slot

private noncomputable def scopeSource : ScopedRaw accepted.compiled.headers body :=
  Classical.choice ((scoped_raw_iff accepted.compiled.headers body sortEq).mpr
    ⟨accepted.compiled.named, accepted.compiled.read, accepted.compiled.scope,
      accepted.compiled.named.scope_replay sortEq Assembly.classical Assembly.classical_complete accepted.compiled.scope,
      accepted.compiled.guards.2.2.1⟩)

private def retainAll : Selection accepted.compiled.headers body where
  keeps _ := True
  closed _ _ := True.intro

private theorem foundPrefix :
    ∃ part : PrefixLimits.Prefix (C := chain) accepted.compiled.headers body, part.visible = (fun _ => True) := by
  have original := (whole_check_conditions scopeSource chain sortEq).mp (Option.isSome_of_eq_some accepted.replays)
  have guards := conditions_restrict scopeSource chain sortEq retainAll original
  let checked := accept scopeSource retainAll chain sortEq guards
  obtain ⟨part, same, _, _, _⟩ :=
    PrefixLimits.Prefix.exists_of_compiled
      (header := accepted.compiled.headers) (body := body) (fun _ => True) checked rfl
      (fun key => key.val) (fun key => key.val)
      (scoped_raw_domain scopeSource retainAll)
      (scoped_raw_index scopeSource retainAll)
      (scoped_raw_cell scopeSource retainAll)
  exact ⟨part,same⟩

private noncomputable def parts (_ : Unit) :
    PrefixLimits.Prefix (C := chain) accepted.compiled.headers body := Classical.choose foundPrefix

private theorem cover : PrefixLimits.Cover accepted.compiled.headers body parts :=
  PrefixLimits.Cover.of_roots accepted.compiled.headers body (parts := parts)
    (fun root => ⟨(), congrFun (Classical.choose_spec foundPrefix).symm root ▸ True.intro⟩)
    (fun name => name.elim) (fun name => name.elim)

private theorem joinedCompilation : PrefixLimits.compile (sortEq := sortEq) cover = accepted.compiled :=
  Option.some.inj ((PrefixLimits.compiler_exact (sortEq := sortEq) cover).symm.trans accepted.replays)

private theorem sameWritten : (PrefixLimits.stage (sortEq := sortEq) cover).written = accepted.written := by
  have preserve (first next : AdaptiveSequential.Compiled chain soleNames sortEq body) (same : first = next) :
      HEq ((⟨PUnit, Unit, table, body, first⟩ : AdaptiveSequential.Stage chain soleNames sortEq).written)
        ((⟨PUnit, Unit, table, body, next⟩ : AdaptiveSequential.Stage chain soleNames sortEq).written) := by
    cases same
    rfl
  exact eq_of_heq (preserve _ _ joinedCompilation)

noncomputable def terminalModel : RoofLocalization.Model cover sortEq :=
  ⟨diagram Space, terminalRows, sameWritten.symm ▸ terminalFull⟩

private def forgetOps : PEmpty → accepted.signature.Constructor := PEmpty.elim

private def reduct := RelativeSeedSlices.Restriction.indexed (C := chain) (big := accepted.signature) forgetOps

private def seedRows : RowImage.Rows ((OperationReindex.indexed accepted.signature forgetOps).profile chain) (diagram Point) where
  Row _ := PEmpty
  input row _ := row.elim
  output row := row.elim

/-- The strict endpoints differ only by the cube chosen by the old seed. -/
noncomputable def seeded (bit : Bool) : RelativeSeedSlices.Object reduct (PrefixLimits.stage (sortEq := sortEq) cover).written seedRows :=
  ⟨terminalModel.carrier, terminalModel.rows, terminalModel.full,
    ⟨diagramMap ((constantVertex bit).thenMap intoSpace), ⟨PEmpty.elim, fun row _ => row.elim, fun row => row.elim⟩⟩⟩

theorem old_signature : (OperationReindex.indexed accepted.signature forgetOps) = oldHeader.signature := by
  apply congrArg (Signature.mk PEmpty)
  funext op
  exact op.elim

end Model

section RoofRead

private abbrev AmbientRoof := WholeRoof (sortEq := sortEq) cover Cofibrations.original terminalRows terminalRows
private abbrev AmbientClass := WholeClasses (sortEq := sortEq) cover Cofibrations.original terminalRows terminalRows

private theorem bottom_absent {d : Nat} (sub : CubeSub 0 d) : ¬ (Extent.formula (.bottom : Dimension 0)).holds sub := by
  intro h
  have impossible := (Extent.formula_holds (.bottom : Dimension 0) sub).mp h
  cases impossible

private def vacant (A : Presheaf.{0}) : Partial A (Extent.formula (.bottom : Dimension 0)) :=
  ⟨fun sub h => (bottom_absent sub h).elim, fun sub _ h _ => (bottom_absent sub h).elim,
    fun {_} {sub} {_} _ h _ => (bottom_absent sub h).elim⟩

private noncomputable def chosen (roof : AmbientRoof) (value : Space.At 0) :
    {vertex : (roof.1.carrier.carrier ()).At 0 // (roof.1.left.component ()).apply vertex = value} :=
  let answer := roof.1.lifting () _ ⟨.bottom,rfl⟩ value (vacant (roof.1.carrier.carrier ()))
    (fun sub visible => (bottom_absent sub visible).elim)
  ⟨answer.value, answer.over⟩

private noncomputable def readLabel (roof : AmbientRoof) (value : Space.At 0) : Bool :=
  ((roof.1.right.component ()).apply (chosen roof value).val).2

private theorem read_at (roof : AmbientRoof) {value : Space.At 0}
    (vertex : (roof.1.carrier.carrier ()).At 0)
    (same : (roof.1.left.component ()).apply vertex = value) :
    readLabel roof value = ((roof.1.right.component ()).apply vertex).2 :=
  labels_in_fibre (roof.1.lifting ()) ((roof.1.right.component ()).thenMap bitMap)
    ((chosen roof value).property.trans same.symm)

private theorem read_refinement {first next : AmbientRoof} (move : Refinement cover first.2 next.2) (value : Space.At 0) :
    readLabel first value = readLabel next value := by
  let vertex := (chosen first value).val
  let moved := (move.value.component ()).apply vertex
  have onLeft : (next.1.left.component ()).apply moved = value :=
    (congrArg (fun map : DiagramMap first.1.carrier (diagram Space) => (map.component ()).apply vertex) move.left).trans
      (chosen first value).property
  have onRight : (next.1.right.component ()).apply moved = (first.1.right.component ()).apply vertex :=
    congrArg (fun map : DiagramMap first.1.carrier (diagram Space) => (map.component ()).apply vertex) move.right
  exact (congrArg Prod.snd onRight).symm.trans (read_at next moved onLeft).symm

private theorem read_related {first next : AmbientRoof}
    (change : Zigzag (Refines (sortEq := sortEq) cover Cofibrations.original terminalRows terminalRows) first next)
    (value : Space.At 0) : readLabel first value = readLabel next value := by
  induction change with
  | refl => rfl
  | step h => exact h.elim (fun move => read_refinement move value)
  | reverse _ ih => exact ih.symm
  | trans _ _ first next => exact first.trans next

/-- The discrete output label can be read on the actual ordinary
    localization hom, independently of the representative roof. -/
noncomputable def observeClass (value : Space.At 0) : AmbientClass → Bool :=
  Quot.lift (fun roof => readLabel roof value) (fun _ _ change => read_related change value)

private theorem identity_read (value : Space.At 0) :
    observeClass value (identityClass (cof := Cofibrations.original) cover terminalRows terminalModel.full) = value.2 :=
  read_at ⟨_, Roof.identity terminalModel.full Cofibrations.original⟩ value rfl

private theorem no_guard (guard : ((PrefixLimits.stage (sortEq := sortEq) cover).written.domains.context operation).Guard) :
    False := by
  have selected : (accepted.written.domains.context operation).Guard :=
    cast (congrArg (fun written : Presentation accepted.signature => (written.domains.context operation).Guard) sameWritten) guard
  rcases selected with no | ⟨_, impossible⟩
  · exact no.elim
  · cases impossible

local notation "SeedRoof" =>
  RelativeSeedSlices.RoofFibres.DirectRoof cover Cofibrations.original reduct seedRows (seeded false) (seeded true)

/-- No strict seeded roof between the two given strict objects maps
    to the ambient identity class. Both literal seed triangles and
    the actual unary constructor row are used. -/
theorem no_seeded_roof_over_identity (roof : SeedRoof) :
    Quot.mk _ (RelativeSeedSlices.RoofFibres.encode cover Cofibrations.original reduct seedRows
      (seeded false) (seeded true) roof).1 ≠
      identityClass (cof := Cofibrations.original) cover terminalRows terminalModel.full := by
  intro same
  let ambient := (RelativeSeedSlices.RoofFibres.encode cover Cofibrations.original reduct seedRows
    (seeded false) (seeded true) roof).1
  let seedVertex : (roof.apex.carrier.carrier ()).At 0 := (roof.apex.unit.1.component ()).apply ()
  have pSeed : (roof.left.val.1.component ()).apply seedVertex = tagged false :=
    congrArg (fun maps : RowImage.Strict seedRows ((reduct).rows terminalRows) => (maps.1.component ()).apply ()) roof.left.property
  have qSeed : (roof.right.val.1.component ()).apply seedVertex = tagged true :=
    congrArg (fun maps : RowImage.Strict seedRows ((reduct).rows terminalRows) => (maps.1.component ()).apply ()) roof.right.property
  let env : (accepted.signature.head operation).inputs.scope.Env roof.apex.carrier := fun argument => by
    rcases argument with no | yes
    · exact no.elim
    · exact seedVertex
  obtain ⟨row, inputs⟩ := roof.apex.full.1.eligible (op := operation) env (fun guard => (no_guard guard).elim)
  let value := roof.apex.rows.output row
  have pRow : roof.left.val.2.row (op := operation) row = tagged false :=
    (roof.left.val.2.input row slot).trans ((congrArg (roof.left.val.1.component ()).apply (inputs slot)).trans pSeed)
  have qRow : roof.right.val.2.row (op := operation) row = tagged true :=
    (roof.right.val.2.input row slot).trans ((congrArg (roof.right.val.1.component ()).apply (inputs slot)).trans qSeed)
  have pRead : (roof.left.val.1.component ()).apply value = outputOf (tagged false) :=
    (roof.left.val.2.output row).symm.trans (congrArg outputOf pRow)
  have qRead : (roof.right.val.1.component ()).apply value = outputOf (tagged true) :=
    (roof.right.val.2.output row).symm.trans (congrArg outputOf qRow)
  have read : observeClass (outputOf (tagged false)) (Quot.mk _ ambient) = true :=
    (read_at ambient value pRead).trans (congrArg Prod.snd qRead)
  have unchanged : observeClass (outputOf (tagged false))
      (identityClass (cof := Cofibrations.original) cover terminalRows terminalModel.full) = false :=
    identity_read (outputOf (tagged false))
  exact Bool.noConfusion (read.symm.trans ((congrArg (observeClass (outputOf (tagged false))) same).trans unchanged))

end RoofRead

/-- The indexed old reduct is full for every terminal model because
    it has no retained operation, index law or cell. -/
theorem indexed_reduct_full {Y : Diagram.{0,0,0} sort} (rows : accepted.Rows Y) :
    RawPrefixRecovery.Models.Full (PrefixLimits.stage (sortEq := sortEq) oldCover).written
      (cast (congrArg (fun sig : Signature sort => RowImage.Rows (sig.profile chain) Y) old_signature)
        (reduct.rows rows)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro op
    exact op.1.elim
  · intro op
    exact op.1.elim
  · intro op
    exact op.1.elim
  · intro i d law
    cases law with
    | index name => exact name.elim
    | endpoint name _ => exact name.elim

/-- The old point seed splits every certified leg even though the
    derived comma comparison in this example is not full. -/
theorem point_seed_projective :
    SeedLiftComparison.SeedProjective oldCover sortEq Cofibrations.original (oldModel Point) := by
  intro upper leg lifts
  let point := lifts () _ ⟨.bottom,rfl⟩ () (vacant (upper.carrier.carrier ()))
    (fun sub visible => (bottom_absent sub visible).elim)
  let sectionMap : DiagramMap (diagram Point) upper.carrier :=
    ⟨fun _ => ⟨fun {d} _ => (upper.carrier.carrier ()).restrict point.value (zeroSub d),
      fun value sub =>
        ((upper.carrier.carrier ()).compose point.value (zeroSub _) sub).trans
          (congrArg ((upper.carrier.carrier ()).restrict point.value) (unique_zero _ _))⟩,
      by
        intro a b d arrow value
        cases a
        cases b
        cases arrow
        exact upper.carrier.identity _⟩
  refine ⟨⟨sectionMap, ⟨PEmpty.elim, fun row _ => row.elim, fun row => row.elim⟩⟩, ?_⟩
  apply DiagramMap.ext_components
  intro _ _ _
  exact Subsingleton.elim (α := Unit) _ _

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.DerivedSeedObstruction
