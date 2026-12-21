import CubicalSignatureBrownMappingPaths
import CubicalSignatureCoherentArityModels

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownPathRows

open BoundSides (CubeSub Dimension)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open BrownMappingPaths

universe m

section Transport

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {X Y : Diagram.{m,m,m} J}

/-- An isomorphism of actual structural carriers. The row witnesses
will be retained when their values are interpreted in the new carriers. -/
structure CarrierIso (X Y : Diagram.{m,m,m} J) where
  into : DiagramMap X Y
  out : DiagramMap Y X
  out_into : ∀ {i d} (value : (X.carrier i).At d), (out.component i).apply ((into.component i).apply value) = value
  into_out : ∀ {i d} (value : (Y.carrier i).At d), (into.component i).apply ((out.component i).apply value) = value

namespace CarrierIso

variable (iso : CarrierIso X Y) (original : Rows (C := C) sig X)

def transport : Rows (C := C) sig Y where
  Row := original.Row
  input row slot := (iso.into.component _).apply (original.input row slot)
  output row := (iso.into.component _).apply (original.output row)

def send : DemandInterpretation.Map original (iso.transport original) iso.into where
  row := id
  input _ _ := rfl
  output _ := rfl

def read : DemandInterpretation.Map (iso.transport original) original iso.out where
  row := id
  input row slot := (iso.out_into (original.input row slot)).symm
  output row := (iso.out_into (original.output row)).symm

/-- Every actual guard and consequent law transports along a literal
isomorphism, with the very same operation row witnesses. -/
theorem transport_full (written : Presentation sig) (full : Full written original) :
    Full written (iso.transport original) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro op first next same
    exact congrArg (iso.into.component _).apply (full.1.functional first next fun slot =>
      (iso.out_into (original.input first slot)).symm.trans
        ((congrArg (iso.out.component _).apply (same slot)).trans (iso.out_into (original.input next slot))))
  · intro op env checks
    obtain ⟨row, fits⟩ := full.1.eligible (env.map iso.out)
      (fun check => DemandTest.holds_map (iso.read original) (checks check))
    exact ⟨row, fun slot => (congrArg (iso.into.component _).apply (fits slot)).trans (iso.into_out (env slot))⟩
  · intro op row guard
    exact DemandTest.holds_map (iso.send original) (full.1.reverse row guard)
  · intro i d law
    dsimp only
    intro row
    let equation := (written.equation law).lower C
    exact (equation.observe_map iso.into (original.output row)).symm ▸ (full.2 law row).map (iso.send original)

theorem holds_iff {scope : DemandScope.{m,m,m} J} (env : scope.Env Y)
    (test : DemandTest (sig.profile C) scope) :
    test.Holds (iso.transport original) env ↔ test.Holds original (env.map iso.out) := by
  constructor
  · exact DemandTest.holds_map (iso.read original)
  · intro holds
    have moved := DemandTest.holds_map (iso.send original) holds
    have same : (env.map iso.out).map iso.into = env := funext fun slot => iso.into_out (env slot)
    exact same ▸ moved

theorem eval_iff {scope : DemandScope.{m,m,m} J} {i : J.Obj} {d : Nat}
    (env : scope.Env Y) (term : DemandTerm (sig.profile C) scope i d) (value : (Y.carrier i).At d) :
    DemandTerm.Eval (iso.transport original) env term value ↔
      DemandTerm.Eval original (env.map iso.out) term ((iso.out.component i).apply value) := by
  constructor
  · exact fun evaluation => evaluation.map (iso.read original)
  · intro evaluation
    have moved := evaluation.map (iso.send original)
    have same : (env.map iso.out).map iso.into = env := funext fun slot => iso.into_out (env slot)
    exact (iso.into_out value) ▸ (same ▸ moved)

end CarrierIso

end Transport

section PairGeometry

variable {J : SortCategory.{m,m}} {X D : Diagram.{m,m,m} J} (p : DiagramMap X D)

abbrev paired := DiagramPullback.diagram p p

private def pairEnd {i : J.Obj} {d : Nat} (value : ((paired p).carrier i).At d) (side : Bool) :
    (X.carrier i).At d :=
  if side then value.val.2 else value.val.1

/-- A carrier property saying that genuine paths are uniquely readable
as two endpoints with equal projected values. This is independent of
the chosen constructor rows and works over any structural diagram. -/
structure EndpointPairs where
  compatible : ∀ {i d} (line : (X.carrier i).At (d+1)),
    (p.component i).apply ((X.carrier i).restrict line (CubeSub.close true)) =
      (p.component i).apply ((X.carrier i).restrict line (CubeSub.close false))
  assemble : ∀ {i d}, ((paired p).carrier i).At d → (X.carrier i).At (d+1)
  reads : ∀ {i d} (value : ((paired p).carrier i).At d) (side : Bool),
    (X.carrier i).restrict (assemble value) (CubeSub.close side) = pairEnd p value side
  detect : ∀ {i d} {first next : (X.carrier i).At (d+1)},
    (∀ side, (X.carrier i).restrict first (CubeSub.close side) =
      (X.carrier i).restrict next (CubeSub.close side)) → first = next

namespace EndpointPairs

variable (pairs : EndpointPairs p)

def record : DiagramMap (pathDiagram X) (paired p) where
  component i := {
    apply line := ⟨((endpoint (X.carrier i) false).apply line,(endpoint (X.carrier i) true).apply line), pairs.compatible line⟩
    natural line move := Subtype.ext (Prod.ext ((endpoint (X.carrier i) false).natural line move)
      ((endpoint (X.carrier i) true).natural line move)) }
  commutes move line := Subtype.ext (Prod.ext ((endpointDiagram X false).commutes move line)
    ((endpointDiagram X true).commutes move line))

private theorem pair_restrict {i : J.Obj} {d e : Nat} (value : ((paired p).carrier i).At d)
    (move : CubeSub d e) (side : Bool) :
    pairEnd p (((paired p).carrier i).restrict value move) side = (X.carrier i).restrict (pairEnd p value side) move := by
  cases side <;> rfl

private theorem pair_project {i j : J.Obj} {d : Nat} (value : ((paired p).carrier i).At d)
    (arrow : J.Hom i j) (side : Bool) :
    pairEnd p (((paired p).arrow arrow).apply value) side = (X.arrow arrow).apply (pairEnd p value side) := by
  cases side <;> rfl

def realize : DiagramMap (paired p) (pathDiagram X) where
  component i := {
    apply := pairs.assemble
    natural value move := pairs.detect fun side =>
      ((Box.end_restrict (pairs.assemble value) move side).symm.trans
        ((congrArg (fun point => (X.carrier i).restrict point move) (pairs.reads value side)).trans
          (pair_restrict p value move side).symm)).trans (pairs.reads _ side).symm }
  commutes arrow value := pairs.detect fun side =>
    (((X.arrow arrow).natural (pairs.assemble value) (CubeSub.close side)).trans
      ((congrArg (X.arrow arrow).apply (pairs.reads value side)).trans
        (pair_project p value arrow side).symm)).trans (pairs.reads _ side).symm

def carrierIso : CarrierIso (paired p) (pathDiagram X) where
  into := pairs.realize p
  out := pairs.record p
  out_into value := Subtype.ext (Prod.ext (pairs.reads value false) (pairs.reads value true))
  into_out line := pairs.detect fun side => by
    cases side
    · exact pairs.reads ((pairs.record p).component _ |>.apply line) false
    · exact pairs.reads ((pairs.record p).component _ |>.apply line) true

theorem assemble_diagonal {i : J.Obj} {d : Nat} (value : (X.carrier i).At d) :
    pairs.assemble (⟨(value,value),rfl⟩ : ((paired p).carrier i).At d) =
      (X.carrier i).restrict value CubeSub.weaken := by
  apply pairs.detect
  intro side
  exact (pairs.reads _ side).trans (by cases side <;> exact (restrict_weaken_close _ value _).symm)

end EndpointPairs

end PairGeometry

section Tables

open VertexLabelKernel (Vertex pre evaluate)
open CoherentTableSeedComparison (space)
open CubicalMaps (Iso)

private def extendVertex (side : Bool) (vertex : Vertex d) : Vertex (d+1) :=
  Fin.cases side vertex

private theorem vertex_close (side : Bool) (vertex : Vertex d) :
    pre (CubeSub.close side) vertex = extendVertex side vertex := by
  funext name
  refine Fin.cases ?_ (fun _ => rfl) name
  cases side <;> rfl

private theorem vertex_decompose (vertex : Vertex (d+1)) :
    extendVertex (vertex 0) (fun name => vertex name.succ) = vertex := by
  funext name
  exact Fin.cases rfl (fun _ => rfl) name

private def tableLine (T : CoherentTableSeedComparison.Table.{m}) (lower upper : (space T).At d) : (space T).At (d+1) :=
  (lower.1, fun vertex => if vertex 0 then upper.2 (fun name => vertex name.succ) else lower.2 (fun name => vertex name.succ))

private theorem tableLine_end (T : CoherentTableSeedComparison.Table.{m}) (lower upper : (space T).At d)
    (compatible : upper.1 = lower.1) (side : Bool) :
    (space T).restrict (tableLine T lower upper) (CubeSub.close side) = if side then upper else lower := by
  apply Prod.ext
  · cases side
    · rfl
    · exact compatible.symm
  · funext vertex
    change (tableLine T lower upper).2 (pre (CubeSub.close side) vertex) = (if side then upper else lower).2 vertex
    rw [vertex_close]
    cases side <;> rfl

private theorem table_detect (T : CoherentTableSeedComparison.Table.{m}) {first next : (space T).At (d+1)}
    (agrees : ∀ side, (space T).restrict first (CubeSub.close side) = (space T).restrict next (CubeSub.close side)) :
    first = next := by
  have components : first.1 = next.1 := congrArg (fun cube : (space T).At d => cube.1) (agrees false)
  apply Prod.ext components
  funext vertex
  let tail : Vertex d := fun name => vertex name.succ
  have atVertex := congrArg (fun cube : (space T).At d => cube.2 tail) (agrees (vertex 0))
  change first.2 (pre (CubeSub.close (vertex 0)) tail) = next.2 (pre (CubeSub.close (vertex 0)) tail) at atVertex
  rwa [vertex_close, vertex_decompose] at atVertex

variable {J : SortCategory.{m,m}} {X D : Diagram.{m,m,m} J} (projection : DiagramMap X D)

/-- A cubical table presentation only needs the component kernel
of the actual diagram projection. Its labels may vary at every vertex. -/
structure TableGeometry where
  table : J.Obj → CoherentTableSeedComparison.Table.{m}
  coordinates : ∀ sort, Iso (X.carrier sort) (space (table sort))
  componentKernel : ∀ {sort d} (first next : (X.carrier sort).At d),
    (projection.component sort).apply first = (projection.component sort).apply next ↔
      ((coordinates sort).forward.apply first).1 = ((coordinates sort).forward.apply next).1

namespace TableGeometry

variable (geometry : TableGeometry projection)

private theorem endComponent {sort : J.Obj} {d : Nat} (line : (X.carrier sort).At (d+1)) (side : Bool) :
    ((geometry.coordinates sort).forward.apply ((X.carrier sort).restrict line (CubeSub.close side))).1 =
      ((geometry.coordinates sort).forward.apply line).1 :=
  (congrArg Prod.fst ((geometry.coordinates sort).forward.natural line (CubeSub.close side))).symm

private def pairLine {sort : J.Obj} {d : Nat}
    (value : ((paired projection).carrier sort).At d) : (space (geometry.table sort)).At (d+1) :=
  tableLine _ ((geometry.coordinates sort).forward.apply value.val.1)
    ((geometry.coordinates sort).forward.apply value.val.2)

def endpointPairs : EndpointPairs projection where
  compatible line :=
    (geometry.componentKernel _ _).mpr ((geometry.endComponent projection line true).trans (geometry.endComponent projection line false).symm)
  assemble value := (geometry.coordinates _).backward.apply (geometry.pairLine projection value)
  reads := by
    intro sort d value side
    let coordinate := geometry.coordinates sort
    have image := (geometry.componentKernel value.val.2 value.val.1).mp value.property
    have ends := tableLine_end (geometry.table sort) (coordinate.forward.apply value.val.1)
      (coordinate.forward.apply value.val.2) image side
    have exactEnd : (space (geometry.table sort)).restrict (geometry.pairLine projection value) (CubeSub.close side) =
        coordinate.forward.apply (pairEnd projection value side) := by
      cases side <;> exact ends
    exact (coordinate.backward.natural (geometry.pairLine projection value) (CubeSub.close side)).trans
      ((congrArg coordinate.backward.apply exactEnd).trans (coordinate.backward_forward _))
  detect := by
    intro sort d first next ends
    let coordinate := geometry.coordinates sort
    have same : coordinate.forward.apply first = coordinate.forward.apply next := by
      apply table_detect (geometry.table sort)
      intro side
      exact (coordinate.forward.natural first (CubeSub.close side)).trans
        ((congrArg coordinate.forward.apply (ends side)).trans
          (coordinate.forward.natural next (CubeSub.close side)).symm)
    exact (coordinate.backward_forward first).symm.trans
      ((congrArg coordinate.backward.apply same).trans (coordinate.backward_forward next))

end TableGeometry

end Tables

section Accepted

open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict)
open ReflectedEndpointRoofs (mixedPullback)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written

variable {target common : Models} (projection : Strict covers target common)
  (geometry : EndpointPairs projection.carrier)

/-- Retain the full input-compatible rows of the strict pullback,
moving only the carrier values to the actual path diagram. -/
noncomputable def pathRows : Rows (C := C) header.signature (pathDiagram target.carrier) :=
  (geometry.carrierIso projection.carrier).transport (mixedPullback covers projection projection).rows

theorem pathFull : Full Written (pathRows covers projection geometry) :=
  (geometry.carrierIso projection.carrier).transport_full _ Written (mixedPullback covers projection projection).full

/-- A guard succeeds on a path environment exactly when its two
projected evaluations in the original accepted model succeed. -/
theorem path_holds_iff {scope : DemandScope.{m,m,m} J}
    (env : scope.Env (pathDiagram target.carrier))
    (test : DemandTest (header.signature.profile C) scope) :
    test.Holds (pathRows covers projection geometry) env ↔
      test.Holds target.rows (env.map (endpointDiagram target.carrier false)) ∧
      test.Holds target.rows (env.map (endpointDiagram target.carrier true)) :=
  ((geometry.carrierIso projection.carrier).holds_iff _ env test).trans
    (DemandInterpretation.Pullback.holds_iff projection.rows projection.rows common.full.1.functional test)

/-- The same endpoint characterization holds for actual dependent
constructor expressions, including recursive calls in the term. -/
theorem path_eval_iff {scope : DemandScope.{m,m,m} J} {i : J.Obj} {d : Nat}
    (env : scope.Env (pathDiagram target.carrier))
    (term : DemandTerm (header.signature.profile C) scope i d)
    (value : ((pathDiagram target.carrier).carrier i).At d) :
    DemandTerm.Eval (pathRows covers projection geometry) env term value ↔
      DemandTerm.Eval target.rows (env.map (endpointDiagram target.carrier false)) term
        (((endpointDiagram target.carrier false).component i).apply value) ∧
      DemandTerm.Eval target.rows (env.map (endpointDiagram target.carrier true)) term
        (((endpointDiagram target.carrier true).component i).apply value) :=
  ((geometry.carrierIso projection.carrier).eval_iff _ env term value).trans
    (DemandInterpretation.Pullback.eval_iff projection.rows projection.rows common.full.1.functional term _)

private noncomputable def endpointRows (side : Bool) :
    DemandInterpretation.Map (pathRows covers projection geometry) target.rows (endpointDiagram target.carrier side) where
  row row := if side then row.right else row.left
  input row slot := by
    have read := geometry.reads ((mixedPullback covers projection projection).rows.input row slot) side
    cases side <;> exact read.symm
  output row := by
    have read := geometry.reads ((mixedPullback covers projection projection).rows.output row) side
    cases side <;> exact read.symm

private noncomputable def constantRows :
    DemandInterpretation.Map target.rows (pathRows covers projection geometry) (constantDiagram target.carrier) where
  row row := ⟨row,row,fun _ => rfl⟩
  input row slot := geometry.assemble_diagonal projection.carrier (target.rows.input row slot)
  output row := geometry.assemble_diagonal projection.carrier (target.rows.output row)

/-- Produce the full checked path interpretation of the accepted
signature, with its generated guards, recursive computation laws,
and strict constant and endpoint row maps. -/
noncomputable def checkedPathRows : CheckedPathRows covers target where
  rows := pathRows covers projection geometry
  full := pathFull covers projection geometry
  atEnd := endpointRows covers projection geometry
  reflexive := constantRows covers projection geometry
  constantEnds side _ row := by cases side <;> rfl

end Accepted

namespace AcceptedBinaryExample

open ProfileCompiler.Independent
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open AppendConstruction
open RawPrefixRecovery.ScopedDependencyAssembly
open CoherentArityModels
open CoherentArityModels.AcceptedBinary (accepted binaryProfile bitAlgebra actualRows actualFull actualStrict symbol)
open CoherentTableSeedComparison (space)

private def chainOf {J : SortCategory.{0,0}} {S : DirectedStages.{0}}
    {C : DiagramChain.{0,0,0,0} S J} {sorts : Names Unit J.Obj} {sortEq : DecidableEq J.Obj}
    (_ : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) C sorts sortEq) := C

private abbrev actualChain := chainOf accepted

private def namesOf {J : SortCategory.{0,0}} {S : DirectedStages.{0}}
    {C : DiagramChain.{0,0,0,0} S J} {sorts : Names Unit J.Obj} {sortEq : DecidableEq J.Obj}
    (_ : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) C sorts sortEq) := sorts

private abbrev decisionOf {J : SortCategory.{0,0}} {S : DirectedStages.{0}}
    {C : DiagramChain.{0,0,0,0} S J} {sorts : Names Unit J.Obj} {sortEq : DecidableEq J.Obj}
    (_ : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) C sorts sortEq) := sortEq

private abbrev sortEq := decisionOf accepted

private noncomputable def scopeSource : ScopedRaw accepted.compiled.headers accepted.body :=
  Classical.choice ((scoped_raw_iff accepted.compiled.headers accepted.body sortEq).mpr
    ⟨accepted.compiled.named, accepted.compiled.read, accepted.compiled.scope,
      accepted.compiled.named.scope_replay sortEq Assembly.classical Assembly.classical_complete accepted.compiled.scope,
      accepted.compiled.guards.2.2.1⟩)

private def retainAll : Selection accepted.compiled.headers accepted.body where
  keeps _ := True
  closed _ _ := True.intro

private theorem foundPrefix :
    ∃ part : PrefixLimits.Prefix (C := actualChain) accepted.compiled.headers accepted.body, part.visible = (fun _ => True) := by
  have original := (whole_check_conditions scopeSource _ sortEq).mp (Option.isSome_of_eq_some accepted.replays)
  have guards := conditions_restrict scopeSource _ sortEq retainAll original
  let checked := accept scopeSource retainAll _ sortEq guards
  obtain ⟨part, same, _, _, _⟩ :=
    PrefixLimits.Prefix.exists_of_compiled
      (header := accepted.compiled.headers) (body := accepted.body) (fun _ => True) checked rfl
      (fun key => key.val) (fun key => key.val)
      (scoped_raw_domain scopeSource retainAll)
      (scoped_raw_index scopeSource retainAll)
      (scoped_raw_cell scopeSource retainAll)
  exact ⟨part,same⟩

private noncomputable def parts (_ : Unit) :
    PrefixLimits.Prefix (C := actualChain) accepted.compiled.headers accepted.body := Classical.choose foundPrefix

private theorem cover : PrefixLimits.Cover accepted.compiled.headers accepted.body parts :=
  PrefixLimits.Cover.of_roots accepted.compiled.headers accepted.body (parts := parts)
    (fun root => ⟨(), congrFun (Classical.choose_spec foundPrefix).symm root ▸ True.intro⟩)
    (fun name => name.elim) (fun name => name.elim)

private theorem joinedCompilation : PrefixLimits.compile (sortEq := sortEq) cover = accepted.compiled :=
  Option.some.inj ((PrefixLimits.compiler_exact (sortEq := sortEq) cover).symm.trans accepted.replays)

private theorem sameWritten : (PrefixLimits.stage (sortEq := sortEq) cover).written = accepted.written := by
  let read (candidate : AdaptiveSequential.Compiled actualChain (namesOf accepted) sortEq accepted.body) :=
    ({ accepted with compiled := candidate }).written
  have keep {first next} (same : first = next) : HEq (read first) (read next) := by
    cases same
    rfl
  exact eq_of_heq (keep joinedCompilation)

private noncomputable def toModel (model : Algebra binaryProfile) : RoofLocalization.Model cover sortEq :=
  ⟨_, actualRows model, sameWritten.symm ▸ actualFull model⟩

private def componentAlgebra : Algebra binaryProfile :=
  (includeComponents binaryProfile).obj ((reflect binaryProfile).obj bitAlgebra)

private noncomputable def collapse :
    RoofLocalization.Strict cover (toModel bitAlgebra) (toModel componentAlgebra) :=
  let strict := actualStrict ((CoherentArityModels.projection binaryProfile).component bitAlgebra)
  ⟨strict.1, strict.2⟩

private noncomputable def tableGeometry : TableGeometry collapse.carrier where
  table _ := bitAlgebra.carrier ()
  coordinates _ := ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩
  componentKernel first next := by
    constructor
    · exact congrArg Prod.fst
    · intro equal
      exact Prod.ext equal rfl

/-- The path interpretation is generated from the accepted literal
binary source and its actual coherent XOR model. -/
noncomputable def checked : CheckedPathRows cover (toModel bitAlgebra) :=
  checkedPathRows cover collapse (tableGeometry.endpointPairs collapse.carrier)

private def lowRow : (actualRows bitAlgebra).Row symbol := fun slot => by
  rcases slot with (none | first) | second
  · exact none.elim
  · exact (false, fun _ => false)
  · exact (false, fun _ => false)

private def highRow : (actualRows bitAlgebra).Row symbol := fun slot => by
  rcases slot with (none | first) | second
  · exact none.elim
  · exact (false, fun _ => true)
  · exact (false, fun _ => false)

private noncomputable def XORpath : checked.rows.Row symbol :=
  ⟨lowRow, highRow, fun slot => by
    rcases slot with (none | first) | second
    · exact none.elim
    · rfl
    · rfl⟩

private theorem lowerRead :
    ((actualRows bitAlgebra).output (checked.atEnd false |>.row XORpath)).2 Fin.elim0 = false :=
  rfl

private theorem upperRead :
    ((actualRows bitAlgebra).output (checked.atEnd true |>.row XORpath)).2 Fin.elim0 = true :=
  rfl

/-- The generated checked operation computes a nonconstant path:
its left and right actual output labels are false and true. -/
theorem generated_xor_endpoints :
    ((actualRows bitAlgebra).output (checked.atEnd false |>.row XORpath)).2 Fin.elim0 = false ∧
      ((actualRows bitAlgebra).output (checked.atEnd true |>.row XORpath)).2 Fin.elim0 = true :=
  ⟨lowerRead, upperRead⟩

theorem nonconstant_generated_path :
    ((endpointDiagram (toModel bitAlgebra).carrier false).component ()).apply (checked.rows.output XORpath) ≠
      ((endpointDiagram (toModel bitAlgebra).carrier true).component ()).apply (checked.rows.output XORpath) := by
  intro same
  have lower := (checked.atEnd false).output XORpath
  have upper := (checked.atEnd true).output XORpath
  have onVertices := congrArg (fun cube => cube.2 Fin.elim0) (lower.trans (same.trans upper.symm))
  exact Bool.noConfusion (lowerRead.symm.trans (onVertices.trans upperRead))

end AcceptedBinaryExample

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownPathRows
