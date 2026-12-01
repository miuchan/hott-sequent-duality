import CubicalSignatureBrownMappingPaths
import CubicalVertexLabelKernel
import CubicalSignatureGuardedRoofComposition

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.StructuralPathModels

open BoundSides (CubeSub)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open DeclarativeRaw.Named (Names)
open BrownMappingPaths (pathDiagram endpointDiagram constantDiagram CheckedPathRows)

universe m

section StructuralTerms

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {scope : DemandScope.{m,m,m} J}
  {X Y : Diagram.{m,m,m} J}

set_option hygiene false in
local notation "Profile" => sig.profile C

/-- These expressions involve no operation call. They are defined
    for a bare checked signature, independently of its presentation. -/
def Structural : ∀ {i d}, DemandTerm (Profile) scope i d → Prop
  | _, _, .var _ => True
  | _, _, .restrict _ term => Structural term
  | _, _, .project _ term => Structural term
  | _, _, .call _ _ => False

def StructuralGuard : DemandTest (Profile) scope → Prop
  | .defined term => Structural term
  | .equal first next => Structural first ∧ Structural next

/-- Structural terms read a chosen input, a cubical restriction, or
    a structural projection. No applied operation row is needed. -/
def value (input : scope.Env X) : ∀ {i d}, (term : DemandTerm (Profile) scope i d) →
    Structural term → (X.carrier i).At d
  | _, _, .var name, _ => input name
  | _, _, .restrict move term, found => (X.carrier _).restrict (value input term found) move
  | _, _, .project arrow term, found => (X.arrow arrow).apply (value input term found)
  | _, _, .call _ _, impossible => impossible.elim

theorem value_natural (map : DiagramMap X Y) (input : scope.Env X) {i d}
    (term : DemandTerm (Profile) scope i d) (found : Structural term) :
    (map.component i).apply (value input term found) = value (input.map map) term found := by
  induction term with
  | var _ => rfl
  | restrict move term ih =>
    exact ((map.component _).natural (value input term found) move).symm.trans
      (congrArg (fun cube => (Y.carrier _).restrict cube move) (ih found))
  | project arrow term ih =>
    exact (map.commutes arrow (value input term found)).symm.trans
      (congrArg (Y.arrow arrow).apply (ih found))
  | call _ _ _ => exact found.elim

theorem value_evaluates (records : Rows (C := C) sig X) (input : scope.Env X) {i d}
    (term : DemandTerm (Profile) scope i d) (found : Structural term) :
    DemandTerm.Eval records input term (value input term found) := by
  induction term with
  | var name => exact .var name
  | restrict move term ih => exact .restrict move (ih found)
  | project arrow term ih => exact .project arrow (ih found)
  | call _ _ _ => exact found.elim

theorem value_exact (records : Rows (C := C) sig X) (input : scope.Env X)
    {i d} {term : DemandTerm (Profile) scope i d} {result : (X.carrier i).At d}
    (evaluation : DemandTerm.Eval records input term result) :
    ∀ (found : Structural term), result = value input term found := by
  induction evaluation with
  | var _ => intro _; rfl
  | restrict move _ ih => exact fun found => congrArg (fun cube => (X.carrier _).restrict cube move) (ih found)
  | project arrow _ ih => exact fun found => congrArg (X.arrow arrow).apply (ih found)
  | call _ _ _ _ => exact fun found => found.elim

def test (input : scope.Env X) : (test : DemandTest (Profile) scope) →
    StructuralGuard test → Prop
  | .defined _, _ => True
  | .equal left right, found => value input left found.1 = value input right found.2

theorem test_iff_holds (records : Rows (C := C) sig X) (input : scope.Env X)
    (guard : DemandTest (Profile) scope) (found : StructuralGuard guard) :
    test input guard found ↔ guard.Holds records input := by
  cases guard with
  | defined term =>
    exact ⟨fun _ => ⟨_,value_evaluates records input term found⟩,fun _ => trivial⟩
  | equal first next =>
    refine ⟨?_ ,?_⟩
    · intro same
      have nextReads := value_evaluates records input next found.2
      exact ⟨value input first found.1,value_evaluates records input first found.1,same.symm ▸ nextReads⟩
    · rintro ⟨_,firstReads,nextReads⟩
      exact (value_exact records input firstReads found.1).symm.trans (value_exact records input nextReads found.2)

theorem test_natural (map : DiagramMap X Y) (input : scope.Env X)
    (guard : DemandTest (Profile) scope) (found : StructuralGuard guard)
    (holds : test input guard found) : test (input.map map) guard found := by
  cases guard with
  | defined _ => trivial
  | equal first next =>
    exact (value_natural map input first found.1).symm.trans
      ((congrArg (map.component _).apply holds).trans (value_natural map input next found.2))

end StructuralTerms

section Recipe

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} (written : Presentation sig)

set_option hygiene false in
local notation "Profile" => sig.profile C
set_option hygiene false in
local notation "Tests" => written.domains.templates C

/-- A structural interpretation chooses a concrete expression for
    each output. Guard terms retain their actual sorts, cube degrees
    and signed maps; none of the degrees is required to coincide. -/
structure Recipe where
  output : ∀ op : sig.Operation,
    DemandTerm (Profile) ((Profile).scopeOf op) ((Profile).outputSort op) ((Profile).outputCube op)
  outputStructural : ∀ op, Structural (output op)
  guardStructural : ∀ op guard, StructuralGuard ((Tests).test op guard)

namespace Recipe

variable (recipe : Recipe (C := C) written) (X : Diagram.{m,m,m} J)

def records : Rows (C := C) sig X where
  Row op := {input : ((Profile).scopeOf op).Env X //
    ∀ guard, test input ((Tests).test op guard) (recipe.guardStructural op guard)}
  input row slot := row.val slot
  output {op} row := value row.val (recipe.output op) (recipe.outputStructural op)

theorem full_domains : FullTarget (records written recipe X) (Tests) where
  functional _ _ same :=
    congrArg (fun input => value input (recipe.output _) (recipe.outputStructural _)) (funext same)
  eligible {op} input checks := ⟨⟨input,fun guard =>
    (test_iff_holds (records written recipe X) input ((Tests).test op guard)
      (recipe.guardStructural op guard)).mpr (checks guard)⟩,fun _ => rfl⟩
  reverse row guard :=
    (test_iff_holds (records written recipe X) row.val ((Tests).test _ guard)
      (recipe.guardStructural _ guard)).mp (row.property guard)

/-- A law certificate compares two computations on the actual
    carrier: the observed chosen output and its structural reading.
    It does not prescribe the guards on the path carriers. -/
structure Laws where
  resultStructural : ∀ {i d} (law : written.Law i d),
    Structural ((written.equation law).result.lower C)
  compares : ∀ (carrier : Diagram.{m,m,m} J) {i d} (law : written.Law i d)
      (row : (records written recipe carrier).Row (written.equation law).op),
    value row.val ((written.equation law).result.lower C) (resultStructural law) =
      ((written.equation law).lower C).observe ((records written recipe carrier).output row)

theorem Laws.noLaws (absent : ∀ i d, written.Law i d → False) : Laws written recipe where
  resultStructural {i d} law := (absent i d law).elim
  compares _ {i d} law _ := (absent i d law).elim

theorem full (laws : Laws written recipe) : Full written (records written recipe X) := by
  refine ⟨full_domains written recipe X,?_⟩
  intro i d law
  dsimp only
  intro row
  exact (laws.compares X law row) ▸ value_evaluates (records written recipe X) row.val
    ((written.equation law).result.lower C) (laws.resultStructural law)

variable {X} {Y : Diagram.{m,m,m} J}

def rowMap (map : DiagramMap X Y) :
    DemandInterpretation.Map (records written recipe X) (records written recipe Y) map where
  row {op} row := ⟨row.val.map map,fun guard =>
    test_natural map row.val ((Tests).test op guard) (recipe.guardStructural op guard) (row.property guard)⟩
  input _ _ := rfl
  output {op} row := (value_natural map row.val (recipe.output op) (recipe.outputStructural op)).symm

end Recipe

end Recipe

section Models

open RoofLocalization (Model Strict Functor)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written

variable (recipe : Recipe (C := C) (Written)) (laws : recipe.Laws (Written))

noncomputable def model (carrier : Diagram.{m,m,m} J) : Model covers sortEq :=
  ⟨carrier,recipe.records (Written) carrier,recipe.full (Written) carrier laws⟩

noncomputable def map {X Y : Diagram.{m,m,m} J} (arrow : DiagramMap X Y) :
    Strict covers (model covers recipe laws X) (model covers recipe laws Y) :=
  ⟨arrow,recipe.rowMap (Written) arrow⟩

/-- The full literal path model is obtained by applying the same
    written guard and output expressions to an extra cube dimension.
    The path itself is retained in every argument. -/
noncomputable def checkedPaths (carrier : Diagram.{m,m,m} J) : CheckedPathRows covers (model covers recipe laws carrier) where
  rows := recipe.records (Written) (pathDiagram carrier)
  full := recipe.full (Written) (pathDiagram carrier) laws
  atEnd side := recipe.rowMap (Written) (endpointDiagram carrier side)
  reflexive := recipe.rowMap (Written) (constantDiagram carrier)
  constantEnds side op row := by
    apply Subtype.ext
    funext slot
    exact restrict_weaken_close _ (row.val slot) side


section Relative

open BrownMappingPaths (paths applyPaths endpoint relativeLower relativeLowerUniform)
open BrownDenominators (UniformFillers UniformLeg)
open GuardedRoofComposition (Denominator)

variable {X B : Diagram.{m,m,m} J} (over : DiagramMap X B)

/-- The path data are compatible with every projection of the actual
    diagram. Applying the map keeps the whole path cube. -/
def pathMap : DiagramMap (pathDiagram X) (pathDiagram B) where
  component sort := applyPaths (over.component sort)
  commutes move cube := over.commutes move cube

/-- This is the literal subdiagram of paths with a fixed base value,
    with equality to its constant base line in every cube. -/
abbrev relativeDiagram :=
  DiagramPullback.diagram (pathMap over) (constantDiagram B)

def relativeEnd (side : Bool) : DiagramMap (relativeDiagram over) X :=
  composeMap (DiagramPullback.left (pathMap over) (constantDiagram B)) (endpointDiagram X side)

def relativeBase : DiagramMap (relativeDiagram over) B :=
  DiagramPullback.right (pathMap over) (constantDiagram B)

def relativeConstant : DiagramMap X (relativeDiagram over) :=
  DiagramPullback.lift (pathMap over) (constantDiagram B) (constantDiagram X) over
    (DiagramMap.ext_components fun sort _ cube =>
      ((over.component sort).natural cube CubeSub.weaken).symm)

theorem relativeEnd_over (side : Bool) :
    composeMap (relativeEnd over side) over = relativeBase over := by
  apply DiagramMap.ext_components
  intro sort degree cube
  change (over.component sort).apply ((X.carrier sort).restrict cube.val.1 (CubeSub.close side)) = cube.val.2
  have base := congrArg (fun value => (B.carrier sort).restrict value (CubeSub.close side)) cube.property.symm
  exact (((over.component sort).natural cube.val.1 (CubeSub.close side)).symm.trans base).trans
    (restrict_weaken_close _ cube.val.2 side)

theorem relativeConstant_end (side : Bool) :
    composeMap (relativeConstant over) (relativeEnd over side) = CoverModels.identity X :=
  BrownMappingPaths.constant_endpointDiagram X side

/-- Constructor rows depend on the whole relative line through the
    original geometric guard, without an endpoint-uniqueness premise. -/
noncomputable def relativeModel : Model covers sortEq :=
  model covers recipe laws (relativeDiagram over)

noncomputable def strictRelativeEnd (side : Bool) :
    Strict covers (relativeModel covers recipe laws over) (model covers recipe laws X) :=
  map covers recipe laws (relativeEnd over side)

noncomputable def strictRelativeBase :
    Strict covers (relativeModel covers recipe laws over) (model covers recipe laws B) :=
  map covers recipe laws (relativeBase over)

noncomputable def strictRelativeConstant :
    Strict covers (model covers recipe laws X) (relativeModel covers recipe laws over) :=
  map covers recipe laws (relativeConstant over)

theorem strictRelativeEnd_over (side : Bool) :
    Strict.compose covers (strictRelativeEnd covers recipe laws over side) (map covers recipe laws over) =
      strictRelativeBase covers recipe laws over :=
  congrArg (map covers recipe laws) (relativeEnd_over over side)

theorem strictRelativeConstant_end (side : Bool) :
    Strict.compose covers (strictRelativeConstant covers recipe laws over) (strictRelativeEnd covers recipe laws over side) =
      Strict.identity covers (model covers recipe laws X) :=
  congrArg (map covers recipe laws) (relativeConstant_end over side)

section Filling

variable {A D : Presheaf.{m}} (scalar : Map A D)

private def endpointRequest : Map A ((endpoint D false).pullback scalar) where
  apply cube := ⟨(cube,D.restrict (scalar.apply cube) CubeSub.weaken),restrict_weaken_close D _ false⟩
  natural cube move := Subtype.ext (Prod.ext rfl
    ((restrict_weaken_lift D (scalar.apply cube) move).trans
      (congrArg (fun read => D.restrict read CubeSub.weaken) (scalar.natural cube move))))

private abbrev fixedPaths := (BrownMappingPaths.constant D).pullback (applyPaths scalar)

private def fixedLower : Map (fixedPaths scalar) A where
  apply cube := (endpoint A false).apply cube.val.1
  natural cube move := (endpoint A false).natural cube.val.1 move

private theorem fixed_over (cube : (fixedPaths scalar).At d) :
    scalar.apply ((fixedLower scalar).apply cube) = cube.val.2 :=
  ((scalar.natural cube.val.1 (CubeSub.close false)).symm.trans
    (congrArg (fun value => D.restrict value (CubeSub.close false)) cube.property.symm)).trans
    (restrict_weaken_close D _ false)

private def packRequest : Map (fixedPaths scalar) ((relativeLower scalar).pullback (endpointRequest scalar)) where
  apply cube := ⟨((fixedLower scalar).apply cube,cube.val.1),Subtype.ext (Prod.ext rfl
    (cube.property.symm.trans (congrArg (fun value => D.restrict value CubeSub.weaken) (fixed_over scalar cube).symm)))⟩
  natural cube move := Subtype.ext (Prod.ext ((fixedLower scalar).natural cube move) rfl)

private def unpackRequest : Map ((relativeLower scalar).pullback (endpointRequest scalar)) (fixedPaths scalar) where
  apply cube := ⟨(cube.val.2,scalar.apply cube.val.1),(congrArg (fun value => value.val.2) cube.property).symm⟩
  natural cube move := Subtype.ext (Prod.ext rfl (scalar.natural cube.val.1 move))

/-- The lower endpoint of a fixed-base path is the retract of a
    base change of the full relative path-lifting problem. -/
def fixedLowerUniform (kan : Kan Cofibrations.original scalar) :
    UniformFillers (over := fixedLower scalar) Cofibrations.original := by
  let retract : BrownDenominators.UniformFillers.ArrowRetract (fixedLower scalar)
      ((relativeLower scalar).pullbackProjection (endpointRequest scalar)) := {
    intoDomain := packRequest scalar
    backDomain := unpackRequest scalar
    intoBase := Map.identityMap A
    backBase := Map.identityMap A
    intoSquare _ := rfl
    backSquare cube := congrArg (fun value => value.val.1) cube.property
    domainCancel cube := Subtype.ext (Prod.ext rfl (fixed_over scalar cube))
    baseCancel _ := rfl }
  exact BrownDenominators.UniformFillers.retract retract ((relativeLowerUniform scalar kan).pullback (endpointRequest scalar))

end Filling

variable (kan : ∀ sort, Kan Cofibrations.original (over.component sort))

include kan in
/-- Uniform cover together with strict coverage of each original row
    is obtained from the actual relative Kan operations and the
    constant-path section. -/
theorem relativeLower_denominator : Denominator covers (strictRelativeEnd covers recipe laws over false) :=
  ⟨⟨fun sort => fixedLowerUniform (over.component sort) (kan sort)⟩,
    Denominator.rows_of_split covers (strictRelativeConstant covers recipe laws over)
      (strictRelativeConstant_end covers recipe laws over false)⟩

end Relative

end Models

namespace ProbeTables

open BrownDenominators (UniformFillers)

private abbrev Incoming (degree probeDegree : Nat) := (representable degree).At probeDegree

private def route {d e probeDegree : Nat} (move : CubeSub d e) :
    Incoming e probeDegree → Incoming d probeDegree :=
  Quot.lift (fun probe => Quot.mk _ (move.thenDo probe))
    (fun _ _ same => Quot.sound (same.before move))

/-- Instead of only vertices, store independent labels on all
    incoming cubes of the fixed probe degree. Restrictions compose
    the original signed De Morgan maps. -/
def space (probeDegree : Nat) (Label : Type m) : Presheaf.{m} where
  At d := Incoming d probeDegree → Label
  restrict value move := value ∘ route move
  identity value := by
    funext probe
    induction probe using Quot.ind
    rfl
  compose value first next := by
    funext probe
    induction probe using Quot.ind with
    | mk probe =>
      exact congrArg (fun map => value (Quot.mk _ map)) (cube_compose first next probe).symm
  congruent := by
    intro d e value first next equal
    funext probe
    induction probe using Quot.ind with
    | mk probe => exact congrArg value (Quot.sound (equal.after probe))

abbrev point : Presheaf.{m} :=
  ⟨fun _ => PUnit,fun _ _ => PUnit.unit,fun _ => rfl,fun _ _ _ => rfl,fun {_ _} _ {_ _} _ => rfl⟩

def forget (probeDegree : Nat) (Label : Type m) : Map (space probeDegree Label) (point.{m}) :=
  ⟨fun _ => PUnit.unit,fun _ _ => rfl⟩

variable {probeDegree : Nat} {Label : Type m} (default : Label)
  {face : Extent d} (boundary : Partial (space probeDegree Label) face)

private noncomputable def probeLabel (probe : CubeSub d probeDegree) : Label := by
  classical
  exact if active : face.holds probe then boundary.value probe active (Quot.mk _ CubeSub.identity) else default

private theorem probeLabel_congruent {first next : CubeSub d probeDegree}
    (same : CubeEquivalent first next) :
    probeLabel default boundary first = probeLabel default boundary next := by
  classical
  unfold probeLabel
  by_cases active : face.holds first
  · have after := (face.congruent same).mp active
    rw [dite_eq_left active,dite_eq_left after]
    exact congrArg (fun value : (space probeDegree Label).At probeDegree => value (Quot.mk _ CubeSub.identity))
      (boundary.congruent same active after)
  · have hidden := fun later => active ((face.congruent same).mpr later)
    rw [dite_eq_right active,dite_eq_right hidden]

private noncomputable def extended : (space probeDegree Label).At d :=
  Quot.lift (probeLabel default boundary) (fun _ _ => probeLabel_congruent default boundary)

private theorem extended_agrees {e : Nat} (move : CubeSub d e) (active : face.holds move) :
    (space probeDegree Label).restrict (extended default boundary) move = boundary.value move active := by
  funext probe
  induction probe using Quot.ind with
  | mk probe =>
    have there := face.stable active probe
    classical
    change probeLabel default boundary (move.thenDo probe) = _
    unfold probeLabel
    rw [dite_eq_left there]
    have lookup := congrArg (fun value : (space probeDegree Label).At probeDegree => value (Quot.mk _ CubeSub.identity))
      (boundary.natural move probe active there)
    change boundary.value move active (Quot.mk _ (probe.thenDo CubeSub.identity)) =
      boundary.value (move.thenDo probe) there (Quot.mk _ CubeSub.identity) at lookup
    rw [cube_right_identity] at lookup
    exact lookup.symm

/-- Copy every visible probe's label from the actual prescribed
    partial cube. All other labels are filled independently, and
    the rule is uniform under every signed cube map. -/
noncomputable def uniform : UniformFillers (over := forget probeDegree Label) Cofibrations.original where
  lifts _ _ parameter boundary _ := ⟨extended default boundary,Subsingleton.elim (α := PUnit.{m+1}) _ _,
    extended_agrees default boundary⟩
  natural _ _ boundary _ move _ := by
    funext probe
    induction probe using Quot.ind
    rfl

section DistinctPaths

open VertexLabelKernel (pre pre_congruent)

def higherLoop : (space 1 Bool).At 1 :=
  Quot.lift (fun probe => Bool.xor (pre probe (fun _ => false) 0) (pre probe (fun _ => true) 0))
    (fun _ _ same => by rw [pre_congruent same,pre_congruent same])

theorem higherLoop_end (side : Bool) :
    (space 1 Bool).restrict higherLoop (CubeSub.close side) = fun _ => false := by
  funext probe
  induction probe using Quot.ind
  cases side <;> rfl

theorem higherLoop_nonconstant : higherLoop ≠ fun _ => false := by
  intro equal
  exact Bool.noConfusion (congrFun equal (Quot.mk _ CubeSub.identity))

end DistinctPaths

end ProbeTables

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.StructuralPathModels
