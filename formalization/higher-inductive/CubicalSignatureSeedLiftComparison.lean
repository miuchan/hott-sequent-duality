import CubicalSignatureRelativeSeedSlices
import CubicalVertexLabelKernel

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.SeedLiftComparison

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Inverse)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (sortEq : DecidableEq J.Obj) (cof : Cofibrations)

set_option hygiene false in
local notation "StrictCat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local notation "RoofCat" => RoofLocalization.roofCategory covers sortEq cof
set_option hygiene false in
local notation "Graph" => RoofLocalization.graph (sortEq := sortEq) covers cof

/-- Every certified leg into the old seed admits a strict map back
    whose composite is the identity on the carrier. -/
def SeedProjective (seed : (StrictCat).Obj) : Prop :=
  ∀ (over : (StrictCat).Obj) (p : (StrictCat).Hom over seed), LeftLeg cof p.carrier →
    ∃ sectionMap : (StrictCat).Hom seed over,
      composeMap sectionMap.carrier p.carrier = CoverModels.identity seed.carrier

/-- This weaker, purely localized splitting condition is necessary
    and sufficient for representing outgoing roofs by strict maps. -/
def GraphSplits (seed : (StrictCat).Obj) : Prop :=
  ∀ (over : (StrictCat).Obj) (p : (StrictCat).Hom over seed), LeftLeg cof p.carrier →
    ∃ sectionMap : (StrictCat).Hom seed over,
      (Graph).map ((StrictCat).thenDo sectionMap p) = (RoofCat).id seed

theorem projective_graphSplits (seed : (StrictCat).Obj) (splits : SeedProjective covers sortEq cof seed) :
    GraphSplits covers sortEq cof seed := by
  intro over leg lifts
  obtain ⟨lift, agrees⟩ := splits over leg lifts
  let exactGraph : RoofLocalization.Inverts covers cof Graph := RoofLocalization.graph_inverts covers cof
  exact ⟨lift,
    (RoofLocalization.ignores_witnesses covers cof (F := Graph) exactGraph agrees).trans ((Graph).map_id seed)⟩

private theorem strict_representation_from_split (seed target : (StrictCat).Obj)
    (splits : GraphSplits covers sortEq cof seed)
    (arrow : (RoofCat).Hom seed target) :
    ∃ strict : (StrictCat).Hom seed target, (Graph).map strict = arrow := by
  induction arrow using Quot.ind with
  | mk roof =>
    let apex : (StrictCat).Obj := ⟨roof.1.carrier, roof.2.rows, roof.2.full⟩
    let p : (StrictCat).Hom apex seed := ⟨roof.1.left, roof.2.left⟩
    let q : (StrictCat).Hom apex target := ⟨roof.1.right, roof.2.right⟩
    obtain ⟨lift, agrees⟩ := splits apex p roof.1.lifting
    let invert := RoofLocalization.graph_inverts covers cof p roof.1.lifting
    have cancel : (RoofCat).thenDo ((Graph).map lift) ((Graph).map p) = (RoofCat).id seed :=
      ((Graph).map_comp lift p).symm.trans agrees
    have backwards : (Graph).map lift = invert.inv :=
      Inverse.cancel_right invert (cancel.trans invert.inv_forward.symm)
    refine ⟨(StrictCat).thenDo lift q, ?_⟩
    exact ((Graph).map_comp lift q).trans
      ((congrArg (fun edge => (RoofCat).thenDo edge ((Graph).map q)) backwards).trans
        (roofClass_eq_fraction covers roof).symm)

/-- A lifting-projective seed represents every outgoing ordinary roof
    class by a strict map to the same full target. -/
theorem strict_representation (seed target : (StrictCat).Obj) (splits : SeedProjective covers sortEq cof seed)
    (arrow : (RoofCat).Hom seed target) :
    ∃ strict : (StrictCat).Hom seed target, (Graph).map strict = arrow :=
  strict_representation_from_split covers sortEq cof seed target
    (projective_graphSplits covers sortEq cof seed splits) arrow

theorem strict_representation_iff (seed : (StrictCat).Obj) :
    (∀ target : (StrictCat).Obj, ∀ arrow : (RoofCat).Hom seed target,
      ∃ strict : (StrictCat).Hom seed target, (Graph).map strict = arrow) ↔ GraphSplits covers sortEq cof seed := by
  constructor
  · intro all target leg lifts
    let invert := RoofLocalization.graph_inverts covers cof leg lifts
    obtain ⟨strict, same⟩ := all target invert.inv
    exact ⟨strict, ((Graph).map_comp strict leg).trans
      ((congrArg (fun edge => (RoofCat).thenDo edge ((Graph).map leg)) same).trans invert.inv_forward)⟩
  · intro splits target arrow
    exact strict_representation_from_split covers sortEq cof seed target splits arrow

section RepresentableSeed

set_option hygiene false in
local notation "Stage" => PrefixLimits.stage (sortEq := sortEq) covers

private theorem map_at_generic {Y : Presheaf.{m}} {d : Nat} (first next : Map (representable d) Y)
    (same : first.apply (genericCube d) = next.apply (genericCube d)) : first = next := by
  apply Map.equal_of_apply_eq
  intro e name
  induction name using Quot.ind with
  | mk sub =>
    have named : (representable d).restrict (genericCube d) sub = Quot.mk _ sub :=
      congrArg (Quot.mk _) (cube_left_identity sub)
    exact (congrArg first.apply named.symm).trans
      (((first.natural (genericCube d) sub).symm.trans (congrArg (fun value => Y.restrict value sub) same)).trans
        ((next.natural (genericCube d) sub).trans (congrArg next.apply named)))

open BoundSides (Dimension CubeSub)

private theorem bottomEmpty {d e : Nat} (sub : CubeSub d e) :
    ¬ (Extent.formula (.bottom : Dimension d)).holds sub := by
  intro h
  have nope := (Extent.formula_holds (.bottom : Dimension d) sub).mp h
  cases nope

private def bottomBoundary (A : Presheaf.{m}) (d : Nat) : Partial A (Extent.formula (.bottom : Dimension d)) where
  value sub h := (bottomEmpty sub h).elim
  natural sub _ h _ := (bottomEmpty sub h).elim
  congruent {_e} {first} {_next} _ h _ := (bottomEmpty first h).elim

set_option hygiene false in
local notation "Generator(" sort "," dim ")" => Principal.free (J := J) (representable dim) sort

/-- Full free model over the diagram freely generated by a single
    representable cube at its specified sort. -/
noncomputable def freeSeed (sort : J.Obj) (d : Nat) : (StrictCat).Obj :=
  let base := Generator(sort,d)
  let source := (Stage).written
  let seed := source.domains.seed C base
  let theory := (source.lower C).canonicalTheory seed
  ⟨ConsequentLaws.canonicalAt source C base, source.model C base,
    ⟨theory.canonical_full seed, ConsequentLaws.canonical_computes source base (Stage).certificate.typed⟩⟩

/-- Cubical lifting on the empty face suffices for projectivity of the
    free model generated by a representable cube. -/
theorem freeSeed_projective (sort : J.Obj) (d : Nat)
    (allowed : cof.allows (Extent.formula (.bottom : Dimension d))) :
    SeedProjective covers sortEq cof (freeSeed covers sortEq sort d) := by
  intro upper leg hasLifts
  let base := Generator(sort,d)
  let presentation := (Stage).written
  let unit := ConsequentLaws.seedInclusion presentation C base
  let value := (Principal.onRoot unit).apply (genericCube d)
  let vacant := bottomBoundary (upper.carrier.carrier sort) d
  let lifted := hasLifts sort _ allowed value vacant
    (fun sub present => (bottomEmpty sub present).elim)
  let cube := nameMap lifted.value
  let seedLift : DiagramMap base upper.carrier := Principal.extend cube
  have onRoot : Principal.onRoot (composeMap seedLift leg.carrier) = Principal.onRoot unit := by
    apply map_at_generic
    change (leg.carrier.component sort).apply ((Principal.onRoot seedLift).apply (genericCube d)) = value
    exact (congrArg (fun maps : Map (representable d) (upper.carrier.carrier sort) =>
      (leg.carrier.component sort).apply (maps.apply (genericCube d))) (Principal.onRoot_extend cube)).trans
        ((congrArg (leg.carrier.component sort).apply (nameMap_generic lifted.value)).trans lifted.over)
  have overUnit : composeMap seedLift leg.carrier = unit :=
    (Principal.extend_onRoot _).symm.trans
      ((congrArg Principal.extend onRoot).trans (Principal.extend_onRoot _))
  obtain ⟨sectionValue, ⟨sectionRows⟩, induced, _⟩ :=
    (Stage).certificate.original_seed_initial base upper.rows upper.full.1 upper.full.2 seedLift
  let source := freeSeed covers sortEq sort d
  let sectionMap : (StrictCat).Hom source upper := ⟨sectionValue,sectionRows⟩
  have exactUnit : composeMap unit (composeMap sectionValue leg.carrier) = unit :=
    (congrArg (fun map => composeMap map leg.carrier) induced).trans overUnit
  obtain ⟨_,_,_,unique⟩ := (Stage).certificate.original_seed_initial base source.rows source.full.1 source.full.2 unit
  exact ⟨sectionMap, (unique _ (composeRows sectionRows leg.rows) exactUnit).trans
    (unique _ (RoofLocalization.Strict.identity covers source).rows rfl).symm⟩

theorem freeSeed_projective_original (sort : J.Obj) (d : Nat) :
    SeedProjective covers sortEq Cofibrations.original (freeSeed covers sortEq sort d) :=
  freeSeed_projective covers sortEq Cofibrations.original sort d ⟨.bottom,rfl⟩

theorem freeSeed_strict_representation (sort : J.Obj) (d : Nat)
    (allowed : cof.allows (Extent.formula (.bottom : Dimension d))) (target : (StrictCat).Obj)
    (arrow : (RoofCat).Hom (freeSeed covers sortEq sort d) target) :
    ∃ strict : (StrictCat).Hom (freeSeed covers sortEq sort d) target, (Graph).map strict = arrow :=
  strict_representation covers sortEq cof _ target (freeSeed_projective covers sortEq cof sort d allowed) arrow

end RepresentableSeed

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.SeedLiftComparison

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.SeedLiftComparison.CertifiedSeedObstruction

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open BoundSides (CubeSub)
open VertexLabelKernel (Vertex vertexSub pre evaluate_subst pre_congruent vertex_square)
open DependentVectors.RecursiveCircle (booleanVertexSub)

private abbrev vertexTables : Presheaf.{0} where
  At d := Vertex d → Bool
  restrict table sub vertex := table (pre sub vertex)
  identity _ := rfl
  compose table first next := by
    funext vertex
    apply congrArg table
    funext name
    exact (evaluate_subst (first name) next vertex).symm
  congruent table := by
    intro _ _ same
    exact funext fun vertex => congrArg table (pre_congruent same vertex)

private theorem vertex_on_point {d : Nat} (v : Vertex d) : pre (vertexSub v) Fin.elim0 = v := by
  funext name
  unfold pre
  cases h : v name <;> simp [booleanVertexSub, CubeSub.fromBasic, VertexLabelKernel.evaluate, h]

private abbrev terminalTables : Presheaf.{0} where
  At _ := Unit
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl
private def forgetTable : Map vertexTables terminalTables := ⟨fun _ => (), fun _ _ => rfl⟩

/-- Freely complete a partial vertex table. The proof works for every
    extent, so in particular for every allowed class of cofibrations. -/
private noncomputable def forgetFillers (cof : Cofibrations) : CubeLifting.HasFillers forgetTable cof := by
  classical
  intro d extent _allowed parameter boundary _
  let total : Vertex d → Bool := fun vertex =>
    if h : extent.holds (vertexSub vertex) then boundary.value (vertexSub vertex) h Fin.elim0
    else false
  refine ⟨total, Subsingleton.elim _ _, ?_⟩
  intro e sub visible
  funext v
  let q := vertexSub v
  let r := vertexSub (pre sub v)
  have along := extent.stable visible q
  have same : CubeEquivalent (sub.thenDo q) r := vertex_square sub v
  have active : extent.holds r := (extent.congruent same).mp along
  change (if h : extent.holds r then boundary.value r h Fin.elim0 else false) =
    boundary.value sub visible v
  rw [dite_eq_left active]
  have atAxis := congrArg (fun result : vertexTables.At 0 => result Fin.elim0)
    (boundary.natural sub q visible along)
  have read : boundary.value sub visible v = boundary.value (sub.thenDo q) along Fin.elim0 :=
    (congrArg (boundary.value sub visible) (vertex_on_point v)).symm.trans atAxis
  exact ((congrArg (fun result : vertexTables.At 0 => result Fin.elim0)
    (boundary.congruent same along active)).symm).trans read.symm

/-- One object with the two automorphisms of the Boolean group. -/
def sorts : SortCategory.{0,0} where
  Obj := Unit
  Hom _ _ := Bool
  id _ := false
  thenDo first next := Bool.xor first next
  id_then arrow := by cases arrow <;> rfl
  then_id arrow := by cases arrow <;> rfl
  assoc first next last := by cases first <;> cases next <;> cases last <;> rfl

private def act (toggle : Bool) : Map vertexTables vertexTables where
  apply table vertex := Bool.xor toggle (table vertex)
  natural _ _ := rfl

def swapDiagram : Diagram.{0,0,0} sorts where
  carrier _ := vertexTables
  arrow := act
  identity table := by
    funext vertex
    change Bool.xor false (table vertex) = table vertex
    cases table vertex <;> rfl
  compose first next table := by
    funext vertex
    change Bool.xor next (Bool.xor first (table vertex)) = Bool.xor (Bool.xor first next) (table vertex)
    cases first <;> cases next <;> cases table vertex <;> rfl

def pointDiagram : Diagram.{0,0,0} sorts where
  carrier _ := terminalTables
  arrow _ := Map.identityMap _
  identity _ := rfl
  compose _ _ _ := rfl

def forget : DiagramMap swapDiagram pointDiagram where
  component _ := forgetTable
  commutes _ _ := rfl

noncomputable def certified (cof : Cofibrations) : LeftLeg cof forget :=
  fun _ => forgetFillers cof

/-- A strict diagram map out of the point would make a Boolean
    vertex label fixed by the swap on the zero cube. -/
theorem no_lift : ¬ Nonempty (DiagramMap pointDiagram swapDiagram) := by
  rintro ⟨choose⟩
  have functionEquality : (act true).apply (d := 0) ((choose.component ()).apply ()) =
      (choose.component ()).apply (d := 0) () :=
    choose.commutes (a := ()) (b := ()) (d := 0) true ()
  have fixed := congrFun functionEquality Fin.elim0
  change Bool.xor true (((choose.component ()).apply (d := 0) ()) Fin.elim0) =
    ((choose.component ()).apply (d := 0) ()) Fin.elim0 at fixed
  generalize val : ((choose.component ()).apply (d := 0) ()) Fin.elim0 = label at fixed
  cases label <;> cases fixed

section AcceptedModel

open DeclarativeRaw.Named (Names)
open AppendConstruction FiniteRawScope

private def constantChain : DiagramChain DirectedStages.natural sorts where
  stage _ := pointDiagram
  advance _ := CoverModels.identity pointDiagram
  identity _ := rfl
  compose _ _ _ := rfl

private def sortNames : Names Unit sorts.Obj where
  lookup _ := some ()
  denotes _ x := () = x
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def constructorNames : Names Unit PUnit where
  lookup _ := some PUnit.unit
  denotes _ x := PUnit.unit = x
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def noSlots : Names Unit PEmpty where
  lookup _ := none
  denotes _ x := x.elim
  exact _ x := x.elim

private def table : Table Unit Unit Unit PUnit Unit where
  names := constructorNames
  declare _ := .result noSlots (.literal () 0)

private def body : Body (J := sorts) table where
  arguments _ := .empty
  IndexLaw _ _ := PEmpty
  index law := law.elim
  Identity := PEmpty
  identity name := name.elim

private def written : WrittenLayouts body where
  roots := ConstructorOperands.Layout.unit
  binders _ := .result
  indices := ⟨[], fun tag => tag.2.2.elim⟩
  cells := FiniteNamedCompiler.Cover.empty

private def sortEq : DecidableEq sorts.Obj := inferInstanceAs (DecidableEq Unit)
private def arrowEq (_ _ : Unit) : DecidableEq Bool := inferInstance

/-- The obstruction already occurs in the actual accepted raw
    signature with one nullary operation. -/
def accepted : AdaptiveSequential.Stage (VarLabel := Unit) (Token := Unit) constantChain sortNames sortEq :=
  ⟨PUnit, Unit, table, body, (written.compile constantChain sortNames sortEq arrowEq).get (by decide)⟩

def swapRows : accepted.Rows swapDiagram where
  Row _ := PUnit
  input _ slot := slot.elim
  output _ _ := false

def pointRows : accepted.Rows pointDiagram where
  Row _ := PUnit
  input _ slot := slot.elim
  output _ := ()

theorem swapFull : accepted.Full swapRows :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ => ⟨PUnit.unit, fun slot => slot.elim⟩, fun _ guard => guard.elim⟩,
    by
      intro i d law
      cases law with
      | index name => exact name.elim
      | endpoint name _ => exact name.elim⟩

theorem pointFull : accepted.Full pointRows :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ => ⟨PUnit.unit, fun slot => slot.elim⟩, fun _ guard => guard.elim⟩,
    by
      intro i d law
      cases law with
      | index name => exact name.elim
      | endpoint name _ => exact name.elim⟩

def forgetStrict : RowImage.Strict swapRows pointRows :=
  ⟨forget, ⟨id, fun _ slot => slot.elim, fun _ => rfl⟩⟩

theorem swapSeparated : RowImage.Separated swapRows :=
  fun one two _ => Subsingleton.elim (α := PUnit) one two

theorem pointSeparated : RowImage.Separated pointRows :=
  fun one two _ => Subsingleton.elim (α := PUnit) one two

theorem no_strict_seed_arrow : ¬ Nonempty (RowImage.Strict pointRows swapRows) :=
  fun ⟨maps⟩ => no_lift ⟨maps.1⟩

private noncomputable def originalRestriction :=
  RelativeSeedSlices.AcceptedChains.routeRestriction (earlier := accepted) (terminal := accepted) AdaptiveSequential.Chain.nil

/-- Fixing the target carrier gives an empty strict seed fiber. -/
theorem fixed_carrier_empty :
    ¬ ∃ model : RelativeSeedSlices.Object originalRestriction accepted.written pointRows,
      model.carrier = swapDiagram := by
  rintro ⟨model, actual⟩
  exact no_lift ⟨actual ▸ model.unit.1⟩

section RoofWitness

open RawPrefixRecovery.ScopedDependencyAssembly
open DeclarativeRaw (Assembly)

private noncomputable def scopeSource : ScopedRaw accepted.compiled.headers body :=
  Classical.choice ((scoped_raw_iff accepted.compiled.headers body sortEq).mpr
    ⟨accepted.compiled.named, accepted.compiled.read, accepted.compiled.scope,
      accepted.compiled.named.scope_replay sortEq Assembly.classical Assembly.classical_complete accepted.compiled.scope,
      accepted.compiled.guards.2.2.1⟩)

private def retainAll : Selection accepted.compiled.headers body where
  keeps _ := True
  closed _ _ := True.intro

private theorem foundPrefix :
    ∃ part : PrefixLimits.Prefix (C := constantChain) accepted.compiled.headers body,
      part.visible = (fun _ => True) := by
  have original := (whole_check_conditions scopeSource constantChain sortEq).mp (Option.isSome_of_eq_some accepted.replays)
  have guards := conditions_restrict scopeSource constantChain sortEq retainAll original
  let checked := accept scopeSource retainAll constantChain sortEq guards
  obtain ⟨part, same, _, _, _⟩ :=
    PrefixLimits.Prefix.exists_of_compiled
      (header := accepted.compiled.headers) (body := body) (fun _ => True) checked rfl
      (fun key => key.val) (fun key => key.val)
      (scoped_raw_domain scopeSource retainAll)
      (scoped_raw_index scopeSource retainAll)
      (scoped_raw_cell scopeSource retainAll)
  exact ⟨part,same⟩

private noncomputable def parts (_ : Unit) :
    PrefixLimits.Prefix (C := constantChain) accepted.compiled.headers body :=
  Classical.choose foundPrefix

private theorem cover : PrefixLimits.Cover accepted.compiled.headers body parts :=
  PrefixLimits.Cover.of_roots accepted.compiled.headers body (parts := parts)
    (fun root => ⟨(), congrFun (Classical.choose_spec foundPrefix).symm root ▸ True.intro⟩)
    (fun name => name.elim) (fun name => name.elim)

private theorem joinedCompilation :
    PrefixLimits.compile (sortEq := sortEq) cover = accepted.compiled :=
  Option.some.inj ((PrefixLimits.compiler_exact (sortEq := sortEq) cover).symm.trans accepted.replays)

private theorem sameWritten :
    (PrefixLimits.stage (sortEq := sortEq) cover).written = accepted.written := by
  have preserve (first next : AdaptiveSequential.Compiled constantChain sortNames sortEq body)
      (same : first = next) :
      HEq ((⟨PUnit, Unit, table, body, first⟩ : AdaptiveSequential.Stage constantChain sortNames sortEq).written)
        ((⟨PUnit, Unit, table, body, next⟩ : AdaptiveSequential.Stage constantChain sortNames sortEq).written) := by
    cases same
    rfl
  exact eq_of_heq (preserve _ _ joinedCompilation)

noncomputable def swapModel : RoofLocalization.Model cover sortEq :=
  ⟨swapDiagram, swapRows, sameWritten.symm ▸ swapFull⟩

noncomputable def seedModel : RoofLocalization.Model cover sortEq :=
  ⟨pointDiagram, pointRows, sameWritten.symm ▸ pointFull⟩

noncomputable def certifiedStrict : RoofLocalization.Strict cover swapModel seedModel :=
  ⟨forget, forgetStrict.2⟩

/-- In the actual roof category, the reversed graph of the certified
    leg supplies a seed arrow to the prescribed fixed target. -/
noncomputable def inverseRoof (cof : Cofibrations) :
    (RoofLocalization.roofCategory cover sortEq cof).Hom seedModel swapModel :=
  (RoofLocalization.graph_inverts cover cof certifiedStrict (certified cof)).inv

theorem inverseRoof_has_no_strict_representative (cof : Cofibrations) :
    ¬ ∃ strict : RoofLocalization.Strict cover seedModel swapModel,
      (RoofLocalization.graph (sortEq := sortEq) cover cof).map strict = inverseRoof cof :=
  fun ⟨strict,_⟩ => no_lift ⟨strict.carrier⟩

theorem inverseRoof_over_seed (cof : Cofibrations) :
    (RoofLocalization.roofCategory cover sortEq cof).thenDo (inverseRoof cof)
      ((RoofLocalization.graph (sortEq := sortEq) cover cof).map certifiedStrict) =
      (RoofLocalization.roofCategory cover sortEq cof).id seedModel :=
  (RoofLocalization.graph_inverts cover cof certifiedStrict (certified cof)).inv_forward

theorem seed_fails_graphSplits (cof : Cofibrations) : ¬ GraphSplits cover sortEq cof seedModel := by
  intro splits
  obtain ⟨sectionMap, _⟩ := splits swapModel certifiedStrict (certified cof)
  exact no_lift ⟨sectionMap.carrier⟩

end RoofWitness

end AcceptedModel

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.SeedLiftComparison.CertifiedSeedObstruction
