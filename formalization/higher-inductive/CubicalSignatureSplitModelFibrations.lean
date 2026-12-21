import CubicalSignatureConsequentDisplayedElimination

namespace NatCubical.Glue.Sections.PrincipalMatching

open LedgerIteration ConstructorCharts ScheduledTarget
open BoundSides (CubeSub)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C} {X Y : Diagram.{m,m,m} J}

namespace SplitMotive

variable (p : DiagramMap Y X)

/-- The literal fibre of a cubical structural diagram map. -/
def Fibre {i d} (point : (X.carrier i).At d) :=
  { value : (Y.carrier i).At d // (p.component i).apply value = point }

private theorem fibre_heq {i d} {first next : (X.carrier i).At d} (same : first = next)
    {a : Fibre p first} {b : Fibre p next} (value : a.val = b.val) : HEq a b := by
  cases same
  exact heq_of_eq (Subtype.ext value)

/-- The fibre description has chosen restrictions and structural lifts. -/
def ofMap : SplitMotive X where
  family i := {
    fibre := Fibre p
    restrict {_ _ point} value sub := ⟨(Y.carrier i).restrict value.val sub,
      ((p.component i).natural value.val sub).symm.trans
        (congrArg (fun base => (X.carrier i).restrict base sub) value.property)⟩
    identity value := fibre_heq p ((X.carrier i).identity _) ((Y.carrier i).identity value.val)
    compose value first next := fibre_heq p ((X.carrier i).compose _ first next)
      ((Y.carrier i).compose value.val first next)
    congruent := by
      intro d e point value first next eq
      exact fibre_heq p ((X.carrier i).congruent point eq) ((Y.carrier i).congruent value.val eq) }
  lift {_ _ _} arrow {_} value := ⟨(Y.arrow arrow).apply value.val,
    (p.commutes arrow value.val).symm.trans (congrArg (X.arrow arrow).apply value.property)⟩
  natural {_ _ _ _} arrow {_} value sub := fibre_heq p ((X.arrow arrow).natural _ sub) ((Y.arrow arrow).natural value.val sub)
  identity value := fibre_heq p (X.identity _) (Y.identity value.val)
  compose {_ _ _ _} first next {_} value := fibre_heq p (X.compose first next _) (Y.compose first next value.val)

def pack : DiagramMap Y (ofMap p).total where
  component i := {
    apply value := ⟨(p.component i).apply value, ⟨value, rfl⟩⟩
    natural value sub := Sigma.ext ((p.component i).natural value sub)
      (fibre_heq p ((p.component i).natural value sub) rfl) }
  commutes arrow value := Sigma.ext (p.commutes arrow value)
    (fibre_heq p (p.commutes arrow value) rfl)

def unpack : DiagramMap (ofMap p).total Y where
  component _ := ⟨fun point => point.2.val, fun _ _ => rfl⟩
  commutes _ _ := rfl

theorem unpack_pack {i d} (point : (Y.carrier i).At d) :
    ((unpack p).component i).apply (((pack p).component i).apply point) = point := rfl

theorem pack_unpack {i d} (point : ((ofMap p).total.carrier i).At d) :
    ((pack p).component i).apply (((unpack p).component i).apply point) = point :=
  Sigma.ext point.2.property (fibre_heq p point.2.property rfl)

theorem unpack_injective {i d} {first next : ((ofMap p).total.carrier i).At d}
    (equal : ((unpack p).component i).apply first = ((unpack p).component i).apply next) : first = next :=
  (pack_unpack p first).symm.trans ((congrArg ((pack p).component i).apply equal).trans (pack_unpack p next))

end SplitMotive

namespace DisplayedMethods.OfMap

variable {p : DiagramMap Y X}
  {source : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R Y}
  {base : DemandInterpretation.{m,m,m,m,m,m,m,m,m} R X}
  (pRows : DemandInterpretation.Map source base p)
  (baseFunctional : TargetEvaluation.Functional base)

private def Admitted {op} {row : base.Row op}
    (arguments : ∀ slot, SplitMotive.Fibre p (base.input row slot)) : Prop :=
  ∃ actual : source.Row op, ∀ slot, source.input actual slot = (arguments slot).val

include pRows baseFunctional in
private theorem output_fibre {op} {row : base.Row op}
    {arguments : ∀ slot, SplitMotive.Fibre p (base.input row slot)}
    {actual : source.Row op} (fits : ∀ slot, source.input actual slot = (arguments slot).val) :
    (p.component (R.outputSort op)).apply (source.output actual) = base.output row :=
  (pRows.output actual).symm.trans
    (baseFunctional (pRows.row actual) row (fun slot => (pRows.input actual slot).trans
      ((congrArg ((p.component (R.inputSort op slot)).apply) (fits slot)).trans (arguments slot).property)))

/-- A displayed method is admitted exactly when an actual row in the
    source has the prescribed total inputs. Its output lies over the
    selected base row by functionality of the base. -/
noncomputable def methods : DisplayedMethods (SplitMotive.ofMap p) base where
  admissible _ arguments := Admitted (source := source) arguments
  method _ _ admitted := ⟨source.output (Classical.choose admitted),
    output_fibre pRows baseFunctional (Classical.choose_spec admitted)⟩

local notation "Methods" => methods pRows baseFunctional

noncomputable def unpackRows : DemandInterpretation.Map (Methods).totalRows source (SplitMotive.unpack p) where
  row use := Classical.choose use.admitted
  input use slot := Classical.choose_spec use.admitted slot
  output _ := rfl

variable (sourceFunctional : TargetEvaluation.Functional source)

/-- The packed row may choose a different witness internally. Actual
    output agreement uses functionality on its unchanged input table. -/
def packedRow {op} (actual : source.Row op) : (Methods).totalRows.Row op :=
  ⟨pRows.row actual, fun slot => ⟨source.input actual slot, (pRows.input actual slot).symm⟩, ⟨actual, fun _ => rfl⟩⟩

noncomputable def packRows : DemandInterpretation.Map source (Methods).totalRows (SplitMotive.pack p) where
  row actual := packedRow pRows baseFunctional actual
  input _ _ := SplitMotive.unpack_injective p rfl
  output actual := by
    apply SplitMotive.unpack_injective p
    let packed := packedRow pRows baseFunctional actual
    change source.output ((unpackRows pRows baseFunctional).row packed) = source.output actual
    exact sourceFunctional _ actual (fun slot => (unpackRows pRows baseFunctional).input packed slot)

theorem admission_extensional : (Methods).AdmissionExtensional := by
  intro op first next firstArgs nextArgs same
  have pointwise : ∀ slot, (firstArgs slot).val = (nextArgs slot).val :=
    fun slot => congrArg ((SplitMotive.unpack p).component (R.inputSort op slot)).apply (same slot)
  exact ⟨fun ⟨row, inputs⟩ => ⟨row, fun slot => (inputs slot).trans (pointwise slot)⟩,
    fun ⟨row, inputs⟩ => ⟨row, fun slot => (inputs slot).trans (pointwise slot).symm⟩⟩

/-- Full positive domains and functionality transport to the displayed
    presentation along the two strict row maps. -/
theorem full {templates} (sourceFull : FullTarget source templates) : FullTarget (Methods).totalRows templates := by
  let unpack := unpackRows pRows baseFunctional
  let pack := packRows pRows baseFunctional sourceFull.functional
  refine ⟨?_, ?_, ?_⟩
  · intro op first next equal
    apply SplitMotive.unpack_injective p
    rw [← unpack.output first, ← unpack.output next]
    exact sourceFull.functional _ _ fun slot => (unpack.input first slot).trans
      ((congrArg ((SplitMotive.unpack p).component (R.inputSort op slot)).apply (equal slot)).trans
        (unpack.input next slot).symm)
  · intro op env guards
    obtain ⟨actual, fits⟩ := sourceFull.eligible (env.map (SplitMotive.unpack p))
      (fun guard => DemandTest.holds_map unpack (guards guard))
    exact ⟨pack.row actual, fun slot => (pack.input actual slot).trans
      ((congrArg ((SplitMotive.pack p).component (R.inputSort op slot)).apply (fits slot)).trans
        (SplitMotive.pack_unpack p (env slot)))⟩
  · intro op row guard
    have lifted := DemandTest.holds_map pack (sourceFull.reverse (unpack.row row) guard)
    have envSame : (fun slot => ((SplitMotive.pack p).component (R.inputSort op slot)).apply
        (source.input (unpack.row row) slot)) = (fun slot => (Methods).totalRows.input row slot) :=
      funext fun slot => (congrArg ((SplitMotive.pack p).component (R.inputSort op slot)).apply (unpack.input row slot)).trans
        (SplitMotive.pack_unpack p ((Methods).totalRows.input row slot))
    exact envSame ▸ lifted

/-- Guards in the packed model are precisely those read in the original
    model via the inverse carrier map. -/
theorem holds_unpack_iff (sourceFunctional : TargetEvaluation.Functional source)
    {scope : DemandScope.{m,m,m} J} (test : DemandTest R scope) (env : scope.Env (SplitMotive.ofMap p).total) :
    test.Holds (Methods).totalRows env ↔ test.Holds source (env.map (SplitMotive.unpack p)) := by
  constructor
  · exact DemandTest.holds_map (unpackRows pRows baseFunctional)
  · intro holds
    have carried := DemandTest.holds_map (packRows pRows baseFunctional sourceFunctional) holds
    have equal : (env.map (SplitMotive.unpack p)).map (SplitMotive.pack p) = env :=
      funext fun name => SplitMotive.pack_unpack p (env name)
    exact equal ▸ carried

end DisplayedMethods.OfMap

namespace DecodedConstructors.Signature.Presentation

variable {sig : Signature J} (written : Presentation sig)
  {p : DiagramMap Y X}
  {source : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y}
  {base : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) X}
  (pRows : DemandInterpretation.Map source base p)
  (baseFunctional : TargetEvaluation.Functional base)

local notation "Methods" => DisplayedMethods.OfMap.methods pRows baseFunctional

/-- Every original law evaluates at the observation of the actual
    displayed output after repacking a strict model over the base. -/
theorem rows_compute_in_fibres (sourceFunctional : TargetEvaluation.Functional source)
    (laws : written.RowsCompute source) : written.RowsCompute (Methods).totalRows := by
  intro i d law
  dsimp only
  intro row
  let equation := (written.equation law).lower C
  let unpack := DisplayedMethods.OfMap.unpackRows pRows baseFunctional
  let pack := DisplayedMethods.OfMap.packRows pRows baseFunctional sourceFunctional
  let actual := unpack.row row
  have moved := (laws law actual).map pack
  have inputValues : (fun slot => ((SplitMotive.pack p).component _).apply (source.input actual slot)) =
      (fun slot => (Methods).totalRows.input row slot) := funext fun slot =>
    (congrArg ((SplitMotive.pack p).component _).apply (unpack.input row slot)).trans
      (SplitMotive.pack_unpack p ((Methods).totalRows.input row slot))
  have outputValue : ((SplitMotive.pack p).component _).apply (source.output actual) =
      (Methods).totalRows.output row :=
    (congrArg ((SplitMotive.pack p).component _).apply (unpack.output row)).trans
      (SplitMotive.pack_unpack p ((Methods).totalRows.output row))
  have observed := (equation.observe_map (SplitMotive.pack p) (source.output actual)).symm.trans
    (congrArg equation.observe outputValue)
  exact observed ▸ (inputValues ▸ moved)

end DecodedConstructors.Signature.Presentation

end NatCubical.Glue.Sections.PrincipalMatching
