import CubicalSignatureDeclarativeRawModels
import CubicalSignatureVaryingInfinitary

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open BoundSides (CubeSub)

universe m

namespace PresentationEquivalence

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J}

namespace Observation

/-- Observe the output of the same operation at a further cubical
    restriction and sort projection, applying both to the right side. -/
def further {i k d e} (written : Equation sig i d) (face : CubeSub d e) (arrow : J.Hom i k) :
    Equation sig k e :=
  ⟨written.op, written.face.thenDo face, J.thenDo written.project arrow,
    .project arrow (.restrict face written.result)⟩

variable {X : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X)

def Computes {i d} (written : Equation sig i d) : Prop :=
  ∀ row : records.Row written.op,
    DemandTerm.Eval records (fun slot => records.input row slot) (written.result.lower C)
      ((written.lower C).observe (records.output row))

theorem computes_further {i k d e} {written : Equation sig i d}
    (face : CubeSub d e) (arrow : J.Hom i k) (computes : Computes records written) :
    Computes records (further written face arrow) := by
  intro row
  have evaluation := DemandTerm.Eval.project arrow (DemandTerm.Eval.restrict face (computes row))
  exact (congrArg (DemandTerm.Eval records (fun slot => records.input row slot)
    ((further written face arrow).result.lower C))
      ((written.lower C).observe_compose face arrow (records.output row))) ▸ evaluation

end Observation

/-- Written laws generate consequences by watching the same row at
    further faces and projections. All intermediate equations are typed. -/
inductive Derives (source : Presentation sig) : ∀ {i d}, Equation sig i d → Prop
  | law {i d} (rule : source.Law i d) : Derives source (source.equation rule)
  | further {i k d e} {written : Equation sig i d} (face : CubeSub d e) (arrow : J.Hom i k) :
      Derives source written → Derives source (Observation.further written face arrow)

namespace Derives

variable {source target : Presentation sig} {i d} {written : Equation sig i d}

theorem translate (map : ∀ {i d} (rule : source.Law i d), Derives target (source.equation rule))
    (derivation : Derives source written) : Derives target written := by
  induction derivation with
  | law rule => exact map rule
  | further face arrow _ ih => exact .further face arrow ih

theorem sound {X : Diagram.{m,m,m} J}
    {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X}
    (derivation : Derives source written) (laws : source.RowsCompute records) :
    Observation.Computes records written := by
  induction derivation with
  | law rule => exact laws rule
  | further face arrow _ ih => exact Observation.computes_further records face arrow ih

end Derives

/-- Coverage concerns the test itself at its indicated slot scope.
    Addresses may change, be reordered, or repeat the same test. -/
def CoversDomains (C : DiagramChain.{m,m,m,m} S J) (source target : Domains sig) : Prop :=
  ∀ (op : sig.Operation) (query : (source.context op).Guard),
    ∃ listed : (target.context op).Guard, (target.context op).test C listed = (source.context op).test C query

theorem CoversDomains.refl (C : DiagramChain.{m,m,m,m} S J) (written : Domains sig) :
    CoversDomains C written written := fun _ query => ⟨query, rfl⟩

theorem CoversDomains.trans {first next last : Domains sig}
    (forward : CoversDomains C first next) (subsequent : CoversDomains C next last) :
    CoversDomains C first last := by
  intro op query
  obtain ⟨there, thereEq⟩ := forward op query
  obtain ⟨final, finalEq⟩ := subsequent op there
  exact ⟨final, finalEq.trans thereEq⟩

/-- Coherent representations of the same row semantics may use
    different law names, equations and domain-test addresses. -/
structure Alignment (C : DiagramChain.{m,m,m,m} S J) (left right : Presentation sig) : Prop where
  domainsForward : CoversDomains C left.domains right.domains
  domainsBackward : CoversDomains C right.domains left.domains
  lawsForward : ∀ {i d} (law : left.Law i d), Derives right (left.equation law)
  lawsBackward : ∀ {i d} (law : right.Law i d), Derives left (right.equation law)

namespace Alignment

variable {left right last : Presentation sig}

theorem refl (C : DiagramChain.{m,m,m,m} S J) (source : Presentation sig) : Alignment C source source :=
  ⟨CoversDomains.refl C source.domains, CoversDomains.refl C source.domains, fun law => .law law, fun law => .law law⟩

theorem symm (equiv : Alignment C left right) : Alignment C right left :=
  ⟨equiv.domainsBackward, equiv.domainsForward, equiv.lawsBackward, equiv.lawsForward⟩

theorem trans (first : Alignment C left right) (second : Alignment C right last) : Alignment C left last :=
  ⟨first.domainsForward.trans second.domainsForward, second.domainsBackward.trans first.domainsBackward,
    fun law => (first.lawsForward law).translate second.lawsForward,
    fun law => (second.lawsBackward law).translate first.lawsBackward⟩

variable (equiv : Alignment C left right)
  {X : Diagram.{m,m,m} J} (records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X)

include equiv in
theorem full_left (full : FullTarget records (right.domains.templates C)) :
    FullTarget records (left.domains.templates C) where
  functional := full.functional
  eligible {op} input checked := full.eligible input fun query => by
    obtain ⟨listed, same⟩ := equiv.domainsBackward op query
    exact (congrArg (DemandTest.Holds records input) same) ▸ checked listed
  reverse {op} row query := by
    obtain ⟨listed, same⟩ := equiv.domainsForward op query
    exact (congrArg (DemandTest.Holds records (fun slot => records.input row slot)) same) ▸ full.reverse row listed

include equiv in
theorem computes_left (computed : right.RowsCompute records) : left.RowsCompute records :=
  fun law => (equiv.lawsForward law).sound computed

include equiv in
/-- The model equivalence acts on the very same row interpretation. -/
theorem full_models_iff :
    (FullTarget records (left.domains.templates C) ∧ left.RowsCompute records) ↔
      (FullTarget records (right.domains.templates C) ∧ right.RowsCompute records) :=
  ⟨fun ⟨full, laws⟩ => ⟨equiv.symm.full_left records full, equiv.symm.computes_left records laws⟩,
    fun ⟨full, laws⟩ => ⟨equiv.full_left records full, equiv.computes_left records laws⟩⟩

end Alignment

namespace RelativeModel

variable (written : Presentation sig) {X Y : Diagram.{m,m,m} J}
  (original : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X)

def seed : State (sig.profile C) where
  carrier := X
  live := { records := original, templates := written.domains.templates C, prior := ⟨fun _ _ => False⟩ }

set_option hygiene false in
local notation "Seed" => seed written original
set_option hygiene false in
local notation "Theory" => MultiSortedBoundaries.canonicalTheory (Signature.Presentation.lower C written) Seed

noncomputable abbrev Free := ((Theory).canonicalChain Seed).colimit
noncomputable abbrev rows := (Theory).canonicalRecords Seed

noncomputable def unit : DiagramMap X (Free written original) := ((Theory).canonicalSeed Seed).map

noncomputable def unitRows : DemandInterpretation.Map original (rows written original) (unit written original) :=
  ((Theory).canonicalSeed Seed).rows

theorem full : FullTarget (rows written original) (written.domains.templates C) := (Theory).canonical_full Seed

theorem computes (typed : ConsequentLaws.Typed (C := C) written) : written.RowsCompute (rows written original) :=
  (ConsequentLaws.rows_compute_iff _ _ (full written original) typed).mpr ((Theory).canonical_guarded_model Seed)

theorem initial (typed : ConsequentLaws.Typed (C := C) written)
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y)
    (targetFull : FullTarget target (written.domains.templates C)) (targetLaws : written.RowsCompute target)
    (base : DiagramMap X Y) (oldRows : DemandInterpretation.Map original target base) :
    ∃ extended : DiagramMap (Free written original) Y,
      Nonempty (DemandInterpretation.Map (rows written original) target extended) ∧
      composeMap (unit written original) extended = base ∧
      ∀ other, DemandInterpretation.Map (rows written original) target other →
        composeMap (unit written original) other = base → other = extended :=
  (Theory).initial_over_seed Seed target targetFull ⟨base, oldRows, fun impossible => impossible.elim⟩
    ((ConsequentLaws.rows_compute_iff _ _ targetFull typed).mp targetLaws)

private def identity : DiagramMap X X where
  component i := Map.identityMap (X.carrier i)
  commutes _ _ := rfl

private def identityRows : DemandInterpretation.Map original original identity where
  row row := row
  input _ _ := rfl
  output _ := rfl

variable {left right : Presentation sig}

/-- A comparison keeps actual rows of both presentations and the
    literal map of the given original seed. -/
structure Comparison (left right : Presentation sig) where
  forward : DiagramMap (Free left original) (Free right original)
  backward : DiagramMap (Free right original) (Free left original)
  forwardRows : DemandInterpretation.Map (rows left original) (rows right original) forward
  backwardRows : DemandInterpretation.Map (rows right original) (rows left original) backward
  forwardUnit : composeMap (unit left original) forward = unit right original
  backwardUnit : composeMap (unit right original) backward = unit left original
  leftInverse : composeMap forward backward = identity
  rightInverse : composeMap backward forward = identity

/-- Comparisons compose without changing which rows their seed contains. -/
noncomputable def Comparison.then {last : Presentation sig} (first : Comparison original left right)
    (next : Comparison original right last) : Comparison original left last where
  forward := composeMap first.forward next.forward
  backward := composeMap next.backward first.backward
  forwardRows := composeRows first.forwardRows next.forwardRows
  backwardRows := composeRows next.backwardRows first.backwardRows
  forwardUnit := (congrArg (fun f => composeMap f next.forward) first.forwardUnit).trans next.forwardUnit
  backwardUnit := (congrArg (fun f => composeMap f first.backward) next.backwardUnit).trans first.backwardUnit
  leftInverse := (congrArg (fun middle => composeMap (composeMap first.forward middle) first.backward)
    next.leftInverse).trans first.leftInverse
  rightInverse := (congrArg (fun middle => composeMap (composeMap next.backward middle) next.forward)
    first.rightInverse).trans next.rightInverse

variable (alignment : Alignment C left right)
  (leftTyped : ConsequentLaws.Typed (C := C) left) (rightTyped : ConsequentLaws.Typed (C := C) right)

include alignment leftTyped rightTyped in
/-- The two independent Knaster constructions are isomorphic over the
    original seed when their typed law presentations align. -/
theorem comparison : Nonempty (Comparison original left right) := by
  let leftRows := rows left original
  let rightRows := rows right original
  let leftUnit := unit left original
  let rightUnit := unit right original
  have leftFull := full left original
  have leftLaws : left.RowsCompute leftRows := computes left original leftTyped
  have rightFull := full right original
  have rightLaws : right.RowsCompute rightRows := computes right original rightTyped
  obtain ⟨forward, ⟨forwardRows⟩, forwardUnit, _⟩ := initial left original leftTyped rightRows
    (alignment.full_left rightRows rightFull) (alignment.computes_left rightRows rightLaws) rightUnit (unitRows right original)
  obtain ⟨backward, ⟨backwardRows⟩, backwardUnit, _⟩ := initial right original rightTyped leftRows
    (alignment.symm.full_left leftRows leftFull) (alignment.symm.computes_left leftRows leftLaws) leftUnit (unitRows left original)
  refine ⟨⟨forward, backward, forwardRows, backwardRows, forwardUnit, backwardUnit, ?_, ?_⟩⟩
  · obtain ⟨_, _, _, unique⟩ := initial left original leftTyped leftRows leftFull leftLaws leftUnit (unitRows left original)
    have onSeed : composeMap leftUnit (composeMap forward backward) = leftUnit :=
      (congrArg (fun f => composeMap f backward) forwardUnit).trans backwardUnit
    exact (unique _ (composeRows forwardRows backwardRows) onSeed).trans (unique _ (identityRows leftRows) rfl).symm
  · obtain ⟨_, _, _, unique⟩ := initial right original rightTyped rightRows rightFull rightLaws rightUnit (unitRows right original)
    have onSeed : composeMap rightUnit (composeMap backward forward) = rightUnit :=
      (congrArg (fun f => composeMap f forward) backwardUnit).trans forwardUnit
    exact (unique _ (composeRows backwardRows forwardRows) onSeed).trans (unique _ (identityRows rightRows) rfl).symm

include alignment leftTyped rightTyped in
/-- Once the row presentations align, strict comparison maps over the
    seed are unique at the level of the underlying diagrams. -/
theorem Comparison.unique_maps (first next : Comparison original left right) :
    first.forward = next.forward ∧ first.backward = next.backward := by
  let leftRows := rows left original
  let rightRows := rows right original
  obtain ⟨_, _, _, forward⟩ := initial left original leftTyped rightRows
    (alignment.full_left rightRows (full right original))
    (alignment.computes_left rightRows (computes right original rightTyped)) (unit right original) (unitRows right original)
  obtain ⟨_, _, _, backward⟩ := initial right original rightTyped leftRows
    (alignment.symm.full_left leftRows (full left original))
    (alignment.symm.computes_left leftRows (computes left original leftTyped)) (unit left original) (unitRows left original)
  exact ⟨(forward _ first.forwardRows first.forwardUnit).trans (forward _ next.forwardRows next.forwardUnit).symm,
    (backward _ first.backwardRows first.backwardUnit).trans (backward _ next.backwardRows next.backwardUnit).symm⟩

/-- The diagrams of two compiled raw certificates can be compared as
    soon as the evidence gives the same domain tests and derives the
    original observations in both directions. -/
theorem checked_sources {first next : DeclarativeRaw.Source sig}
    (source : first.Certificate C) (target : next.Certificate C)
    (coherent : Alignment C source.lower target.lower) : Nonempty (Comparison original source.lower target.lower) :=
  comparison original coherent source.typed target.typed

end RelativeModel

namespace CheckedExample

open DeclarativeRaw

private abbrev sorts := UnboundedProfile.sorts
private abbrev chain := UnboundedProfile.chain
private abbrev arity : Arity sorts := (.empty : Arity sorts).small () 1

private def signature : Signature sorts where
  Constructor := PUnit
  declare _ := .decoded ⟨arity, (), 1⟩

private def line : signature.Operation := ⟨PUnit.unit, PUnit.unit⟩
private def slot : arity.scope.Variable := .inr PUnit.unit

private def domains : Domains signature := ⟨fun _ => .extend .empty (fun _ => none)⟩

inductive IndexLaw (extra : Bool) : sorts.Obj → Nat → Type
  | full : IndexLaw extra () 1
  | upper (enabled : extra = true) : IndexLaw extra () 0

private def corner (side : Bool) : Expr signature arity.scope :=
  .restrict (CubeSub.close side : CubeSub 1 0) (.var slot)

private def upperCode : Code signature arity.scope () 0 :=
  .project (i := ()) () (.restrict (CubeSub.close true) (.var slot))

private def raw (extra : Bool) : Source signature where
  arguments _ := .extend .empty (fun _ => none)
  IndexLaw := IndexLaw extra
  index {_ _} law := by
    cases law with
    | full => exact ⟨line, CubeSub.identity, (), .var slot⟩
    | upper _ => exact ⟨line, CubeSub.identity.thenDo (CubeSub.close true), sorts.thenDo (b := ()) () (),
      .project (i := ()) (k := ()) () (corner true)⟩
  Cell := PUnit
  cell _ := line
  dimension _ := 0
  endpoint _ := corner

private def checked (extra : Bool) : (raw extra).Certificate chain where
  domains := domains
  reads _ := .extend .empty (fun _ => rfl)
  prefixes _ := ⟨True.intro, fun place => by cases place.property⟩
  index {_ _} law := by
    cases law with
    | full => exact ⟨.var slot, .var slot, .var slot⟩
    | upper _ =>
      refine ⟨upperCode, (Expr.reads_iff_erasure).mpr rfl, ?_⟩
      exact .project () (.restrict (CubeSub.close true) (.var slot))
  dimension _ := rfl
  face _ side := ⟨.restrict (CubeSub.close side) (.var slot),
    .restrict (CubeSub.close side) (.var slot), .restrict (CubeSub.close side) (.var slot)⟩

private abbrev short := (checked false).lower
private abbrev long := (checked true).lower

/-- The added law occurs in a previously empty result-index address
    family. Both presentations also contain the original path cell. -/
theorem distinct_raw_sources : raw false ≠ raw true := by
  intro same
  have family : IndexLaw false () 0 = IndexLaw true () 0 :=
    congrArg (fun source : Source signature => source.IndexLaw () 0) same
  have impossible : IndexLaw false () 0 := family.symm ▸ (show IndexLaw true () 0 from .upper rfl)
  cases impossible with
  | upper enabled => cases enabled

private def addedLaw : long.Law () 0 := .index (.upper rfl)

theorem added_upper_derivable : Derives short (long.equation addedLaw) := by
  let full : short.Law () 1 := .index IndexLaw.full
  let arrow : sorts.Hom () () := ()
  have same : long.equation addedLaw = Observation.further (short.equation full) (CubeSub.close true) arrow := rfl
  exact same.symm ▸ Derives.further (CubeSub.close true) arrow (.law full)

theorem aligned : Alignment chain short long where
  domainsForward := CoversDomains.refl chain domains
  domainsBackward := CoversDomains.refl chain domains
  lawsForward law := by
    cases law with
    | index rule =>
      cases rule with
      | full => exact Derives.law (source := long) (.index (IndexLaw.full (extra := true)))
      | upper disabled => cases disabled
    | endpoint name side => exact Derives.law (source := long) (.endpoint (written := long) name side)
  lawsBackward law := by
    cases law with
    | index rule =>
      cases rule with
      | full => exact Derives.law (source := short) (.index (IndexLaw.full (extra := false)))
      | upper _ => exact added_upper_derivable
    | endpoint name side => exact Derives.law (source := short) (.endpoint (written := short) name side)

private abbrev labels := SignatureVaryingInfinitary.naturalDiagram sorts

private def original : DemandInterpretation (signature.profile chain) labels where
  Row _ := PUnit
  input _ _ := (7 : Nat)
  output _ := (7 : Nat)

theorem checked_cube_comparison : Nonempty (RelativeModel.Comparison original short long) :=
  RelativeModel.checked_sources original (checked false) (checked true) aligned

/-- The earlier canonical model already computes the newly written
    upper-face law at the image of a literal original assigned row. -/
theorem added_upper_computes_on_original_row :
    let eqn := long.equation addedLaw
    let rows := RelativeModel.rows short original
    let actual := (RelativeModel.unitRows short original).row (op := line) PUnit.unit
    DemandTerm.Eval rows (fun slot => rows.input actual slot) (eqn.result.lower chain)
      ((eqn.lower chain).observe (rows.output actual)) :=
  added_upper_derivable.sound (RelativeModel.computes short original (checked false).typed) _

/-- The comparison carries the old row and its new upper-face
    computation to the included label, using the exact written law. -/
theorem comparison_upper_at_seven (map : RelativeModel.Comparison original short long) :
    let eqn := long.equation addedLaw
    let rows := RelativeModel.rows long original
    let actual := map.forwardRows.row ((RelativeModel.unitRows short original).row (op := line) PUnit.unit)
    DemandTerm.Eval rows (fun slot => rows.input actual slot) (eqn.result.lower chain)
      (((RelativeModel.unit long original).component ()).apply (d := 0) (7 : Nat)) := by
  let eqn := long.equation addedLaw
  let rows := RelativeModel.rows long original
  let before := (RelativeModel.unitRows short original).row (op := line) PUnit.unit
  let actual := map.forwardRows.row before
  have stored : rows.output actual = ((RelativeModel.unit long original).component ()).apply (d := 1) (7 : Nat) :=
    (map.forwardRows.output before).trans
      ((congrArg (map.forward.component ()).apply ((RelativeModel.unitRows short original).output PUnit.unit)).trans
        (congrArg (fun f : DiagramMap labels (RelativeModel.Free long original) => (f.component ()).apply (d := 1) (7 : Nat))
          map.forwardUnit))
  have observed : (eqn.lower chain).observe (rows.output actual) =
      ((RelativeModel.unit long original).component ()).apply (d := 0) (7 : Nat) :=
    (congrArg (eqn.lower chain).observe stored).trans
      ((eqn.lower chain).observe_map (RelativeModel.unit long original) (7 : Nat))
  exact (congrArg (DemandTerm.Eval rows (fun slot => rows.input actual slot) (eqn.result.lower chain)) observed) ▸
    RelativeModel.computes long original (checked true).typed addedLaw actual

end CheckedExample

end PresentationEquivalence

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors
