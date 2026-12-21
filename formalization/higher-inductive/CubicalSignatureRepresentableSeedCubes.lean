import CubicalSignatureSeedLiftComparison

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RepresentableSeedCubes

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open ProfileCompiler.Independent.RawPrefixRecovery.Models (Full)
open ProfileCompiler.Independent.PrefixLimits.CoverModels
open ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open BoundSides (CubeSub)
open RowImage (Strict Separated)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J}

variable (written : Presentation sig)

/-- Full models with exactly one row at each realized tuple. -/
structure Model (C : DiagramChain.{m,m,m,m} S J) (written : Presentation sig) where
  carrier : Diagram.{m,m,m} J
  rows : RowImage.Rows (sig.profile C) carrier
  full : Full written rows
  separated : Separated rows

variable (typed : ConsequentLaws.Typed (C := C) written) (sort : J.Obj)

private abbrev base (sort : J.Obj) (d : Nat) := Principal.free (J := J) (representable d) sort
private noncomputable abbrev Free (sort : J.Obj) (d : Nat) := ConsequentLaws.canonicalAt written C (base sort d)

/-- Saturate the representable single-sort seed and take its actual
    row image. The underlying free carrier is retained literally. -/
noncomputable def generator (d : Nat) : Model C written :=
  let original := written.model C (base sort d)
  let seed := written.domains.seed C (base sort d)
  let theory := (written.lower C).canonicalTheory seed
  let full := theory.canonical_full seed
  ⟨Free written sort d, RowImage.image original,
    ⟨RowImage.full original full,
     RowImage.laws written full.functional (ConsequentLaws.canonical_computes written (base sort d) typed)⟩,
    RowImage.image_separated original⟩

private noncomputable def unit (d : Nat) : DiagramMap (base sort d) (Free (C := C) written sort d) :=
  ConsequentLaws.seedInclusion written C (base sort d)

/-- The specified generating cube in the actual free diagram. -/
noncomputable def root (d : Nat) : ((Free (C := C) written sort d).carrier sort).At d :=
  (Principal.onRoot (unit written sort d)).apply (genericCube d)

noncomputable def eval (target : Model C written) {d : Nat}
    (maps : Strict (generator written typed sort d).rows target.rows) :
    (target.carrier.carrier sort).At d :=
  (maps.1.component sort).apply (root written sort d)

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

private noncomputable def projection (d : Nat) :
    Strict (written.model C (base sort d)) (generator written typed sort d).rows :=
  let seed := written.domains.seed C (base sort d)
  let full := ((written.lower C).canonicalTheory seed).canonical_full seed
  RowImage.project (written.model C (base sort d)) full.functional

theorem eval_inj (target : Model C written) {d : Nat}
    {first next : Strict (generator written typed sort d).rows target.rows}
    (same : eval written typed sort target first = eval written typed sort target next) : first = next := by
  let start := composeMap (unit written sort d) first.1
  let finish := composeMap (unit written sort d) next.1
  have roots : Principal.onRoot start = Principal.onRoot finish := map_at_generic _ _ same
  have coordinate : start = finish :=
    (Principal.extend_onRoot start).symm.trans ((congrArg Principal.extend roots).trans (Principal.extend_onRoot finish))
  obtain ⟨_,_,_,unique⟩ := ConsequentLaws.initial_over_original_seed written (base sort d) typed
    target.rows target.full.1 target.full.2 finish
  exact Strict.ext target.separated
    ((unique _ ((projection written typed sort d).thenMap first).2 coordinate).trans
      (unique _ ((projection written typed sort d).thenMap next).2 rfl).symm)

theorem eval_onto (target : Model C written) {d : Nat} (value : (target.carrier.carrier sort).At d) :
    ∃ maps : Strict (generator written typed sort d).rows target.rows, eval written typed sort target maps = value := by
  let baseMap : DiagramMap (base sort d) target.carrier := Principal.extend (nameMap value)
  obtain ⟨map,⟨rows⟩,agrees,_⟩ := ConsequentLaws.initial_over_original_seed written (base sort d) typed
    target.rows target.full.1 target.full.2 baseMap
  let strict := RowImage.descend (written.model C (base sort d)) (⟨map,rows⟩ :
    Strict (written.model C (base sort d)) target.rows)
  refine ⟨strict, ?_⟩
  exact (congrArg (fun p => (Principal.onRoot p).apply (genericCube d)) agrees).trans
    ((congrArg (fun p : Map (representable d) (target.carrier.carrier sort) => p.apply (genericCube d))
      (Principal.onRoot_extend (nameMap value))).trans (nameMap_generic value))

/-- Decode a generalized cube as a strict map with its actual row
    function. The inverse is unique because the target is separated. -/
noncomputable def quoteMap (target : Model C written) {d : Nat} (value : (target.carrier.carrier sort).At d) :
    Strict (generator written typed sort d).rows target.rows :=
  Classical.choose (eval_onto written typed sort target value)

theorem eval_quote (target : Model C written) {d : Nat} (value : (target.carrier.carrier sort).At d) :
    eval written typed sort target (quoteMap written typed sort target value) = value :=
  Classical.choose_spec (eval_onto written typed sort target value)

theorem quote_eval (target : Model C written) {d : Nat}
    (maps : Strict (generator written typed sort d).rows target.rows) :
    quoteMap written typed sort target (eval written typed sort target maps) = maps :=
  eval_inj written typed sort target (eval_quote written typed sort target _)

theorem eval_comp {source target : Model C written} {d : Nat}
    (first : Strict (generator written typed sort d).rows source.rows) (next : Strict source.rows target.rows) :
    eval written typed sort target (first.thenMap next) =
      (next.1.component sort).apply (eval written typed sort source first) :=
  rfl

theorem respects_seed_iff {source target : Model C written} {d : Nat}
    (first : Strict (generator written typed sort d).rows source.rows)
    (last : Strict (generator written typed sort d).rows target.rows) (maps : Strict source.rows target.rows) :
    first.thenMap maps = last ↔
      (maps.1.component sort).apply (eval written typed sort source first) = eval written typed sort target last :=
  ⟨fun agrees => congrArg (eval written typed sort target) agrees,
    fun agrees => eval_inj written typed sort target (first := first.thenMap maps) (next := last) agrees⟩

/-- The unreduced free seed has exactly the same strict maps into a
    separated target. The projection leaves the carrier map fixed. -/
noncomputable def rawMap (target : Model C written) {d : Nat}
    (maps : Strict (generator written typed sort d).rows target.rows) :
    Strict (written.model C (base sort d)) target.rows :=
  (projection written typed sort d).thenMap maps

noncomputable def descendRawMap (target : Model C written) {d : Nat}
    (maps : Strict (written.model C (base sort d)) target.rows) :
    Strict (generator written typed sort d).rows target.rows :=
  RowImage.descend (written.model C (base sort d)) maps

theorem rawMap_descend (target : Model C written) {d : Nat}
    (maps : Strict (written.model C (base sort d)) target.rows) :
    rawMap written typed sort target (descendRawMap written typed sort target maps) = maps :=
  Strict.ext target.separated rfl

theorem descend_rawMap (target : Model C written) {d : Nat}
    (maps : Strict (generator written typed sort d).rows target.rows) :
    descendRawMap written typed sort target (rawMap written typed sort target maps) = maps :=
  Strict.ext target.separated rfl

/-- Change the written seed dimension by the strict map corresponding
    to the substituted generic cube, including its row witnesses. -/
noncomputable def seedSubstitution {d e : Nat} (sub : CubeSub d e) :
    Strict (generator written typed sort e).rows (generator written typed sort d).rows :=
  quoteMap written typed sort (generator written typed sort d) (((Free (C := C) written sort d).carrier sort).restrict
    (root written sort d) sub)

theorem eval_precompose (target : Model C written) {d e : Nat}
    (maps : Strict (generator written typed sort d).rows target.rows) (sub : CubeSub d e) :
    eval written typed sort target ((seedSubstitution written typed sort sub).thenMap maps) =
      (target.carrier.carrier sort).restrict (eval written typed sort target maps) sub := by
  exact (congrArg (maps.1.component sort).apply
    (eval_quote written typed sort (generator written typed sort d) _)).trans
      ((maps.1.component sort).natural (root written sort d) sub).symm

noncomputable def assignments (target : Model C written) : Presheaf.{m} where
  At d := Strict (generator written typed sort d).rows target.rows
  restrict maps sub := (seedSubstitution written typed sort sub).thenMap maps
  identity maps := eval_inj written typed sort target
    ((eval_precompose written typed sort target maps _).trans ((target.carrier.carrier sort).identity _))
  compose maps first next := eval_inj written typed sort target
    ((eval_precompose written typed sort target _ next).trans
      ((congrArg (fun cube => (target.carrier.carrier sort).restrict cube next)
        (eval_precompose written typed sort target maps first)).trans
        (((target.carrier.carrier sort).compose _ first next).trans
          (eval_precompose written typed sort target maps (first.thenDo next)).symm)))
  congruent := by
    intro d e maps first next same
    exact eval_inj written typed sort target
      ((eval_precompose written typed sort target maps first).trans
        (((target.carrier.carrier sort).congruent _ same).trans (eval_precompose written typed sort target maps next).symm))

/-- The presheaf of complete strict assignments is isomorphic to
    the original carrier at the selected sort, in every dimension. -/
noncomputable def evaluationIso (target : Model C written) :
    Iso (assignments written typed sort target) (target.carrier.carrier sort) where
  forward := ⟨eval written typed sort target, fun maps sub => (eval_precompose written typed sort target maps sub).symm⟩
  backward := ⟨quoteMap written typed sort target, fun value sub => by
    apply eval_inj written typed sort target
    exact (eval_precompose written typed sort target _ sub).trans
      ((congrArg (fun cube => (target.carrier.carrier sort).restrict cube sub)
        (eval_quote written typed sort target value)).trans (eval_quote written typed sort target _).symm)⟩
  backward_forward := quote_eval written typed sort target
  forward_backward := eval_quote written typed sort target

noncomputable def postcompose {source target : Model C written} (maps : Strict source.rows target.rows) :
    Map (assignments written typed sort source) (assignments written typed sort target) where
  apply assignment := assignment.thenMap maps
  natural _ _ := rfl

theorem postcompose_eval {source target : Model C written} (maps : Strict source.rows target.rows) :
    (postcompose written typed sort maps).thenMap (evaluationIso written typed sort target).forward =
      (evaluationIso written typed sort source).forward.thenMap (maps.1.component sort) :=
  rfl

/-- A chosen carrier filler becomes a chosen filler between the
    corresponding presheaves of actual strict seed assignments. -/
noncomputable def assignmentFillers {cof : Cofibrations} {source target : Model C written}
    (maps : Strict source.rows target.rows) (lifts : CubeLifting.HasFillers (maps.1.component sort) cof) :
    CubeLifting.HasFillers (postcompose written typed sort maps) cof := by
  intro d extent allowed parameter boundary agrees
  let actualBoundary := CubeLifting.mapPartial (evaluationIso written typed sort source).forward boundary
  have onCube : CubeLifting.OnCube (maps.1.component sort) (eval written typed sort target parameter) actualBoundary := by
    intro e sub visible
    exact (congrArg (eval written typed sort target (d := e)) (agrees sub visible)).trans
      (eval_precompose written typed sort target parameter sub)
  let actual := lifts extent allowed (eval written typed sort target parameter) actualBoundary onCube
  let assignment := quoteMap written typed sort source actual.value
  refine ⟨assignment, ?_, ?_⟩
  · apply eval_inj written typed sort target
    exact (congrArg (maps.1.component sort).apply (eval_quote written typed sort source actual.value)).trans
      actual.over
  · intro e sub visible
    apply eval_inj written typed sort source
    exact (eval_precompose written typed sort source assignment sub).trans
      ((congrArg (fun cube => (source.carrier.carrier sort).restrict cube sub)
        (eval_quote written typed sort source actual.value)).trans (actual.agrees sub visible))

/-- Universe-preserving representable parameters for a fixed selected
    generalized assignment, with the original cube substitutions. -/
def cubeParameters (d : Nat) : Presheaf.{m} where
  At e := ULift.{m,0} ((representable d).At e)
  restrict value sub := ⟨(representable d).restrict value.down sub⟩
  identity value := congrArg ULift.up ((representable d).identity value.down)
  compose value first next := congrArg ULift.up ((representable d).compose value.down first next)
  congruent := by
    intro e f value first next same
    exact congrArg ULift.up ((representable d).congruent value.down same)

private def readParameter (d : Nat) : Map (cubeParameters.{m} d) (representable d) :=
  ⟨ULift.down, fun _ _ => rfl⟩

noncomputable def assignedParameter (target : Model C written) {d : Nat}
    (selected : (assignments written typed sort target).At d) :
    Map (cubeParameters.{m} d) (assignments written typed sort target) :=
  (readParameter d).thenMap (nameMap selected)

theorem parameter_generic (target : Model C written) {d : Nat}
    (selected : (assignments written typed sort target).At d) :
    (assignedParameter written typed sort target selected).apply ⟨genericCube d⟩ = selected :=
  nameMap_generic selected

/-- Cubes of the pullback are actual strict assignments whose images
    are the corresponding substitutions of the prescribed assignment. -/
noncomputable def liftFamily {source target : Model C written} (maps : Strict source.rows target.rows)
    {d : Nat} (selected : (assignments written typed sort target).At d) : Presheaf.{m} :=
  (postcompose written typed sort maps).pullback (assignedParameter written typed sort target selected)

noncomputable def liftProjection {source target : Model C written} (maps : Strict source.rows target.rows)
    {d : Nat} (selected : (assignments written typed sort target).At d) :
    Map (liftFamily written typed sort maps selected) (cubeParameters.{m} d) :=
  (postcompose written typed sort maps).pullbackProjection (assignedParameter written typed sort target selected)

/-- This is a relative filling operation over the complete fixed
    generalized assignment and each of its substitutions. -/
noncomputable def liftFamilyFillers {cof : Cofibrations} {source target : Model C written}
    (maps : Strict source.rows target.rows) (lifts : CubeLifting.HasFillers (maps.1.component sort) cof)
    {d : Nat} (selected : (assignments written typed sort target).At d) :
    CubeLifting.HasFillers (liftProjection written typed sort maps selected) cof :=
  CubeLifting.pullback (assignmentFillers written typed sort maps lifts) (assignedParameter written typed sort target selected)

/-- Read a fixed relative lift as an equality of complete strict maps,
    with the actual old row functions intact. -/
theorem lifted_assignment_exact {source target : Model C written} (maps : Strict source.rows target.rows)
    {d : Nat} (selected : (assignments written typed sort target).At d)
    {e : Nat} (point : (liftFamily written typed sort maps selected).At e) :
    (point.val.2 : (assignments written typed sort source).At e).thenMap maps =
      (assignedParameter written typed sort target selected).apply point.val.1 :=
  point.property

/-- The fiber at the original generic cube consists of precisely the
    literal strict lifts of the selected assignment. -/
abbrev LiftAtGeneric {source target : Model C written} (maps : Strict source.rows target.rows)
    {d : Nat} (selected : (assignments written typed sort target).At d) :=
  {point : (liftFamily written typed sort maps selected).At d // point.val.1 = ⟨genericCube d⟩}

abbrev ActualLift {source target : Model C written} (maps : Strict source.rows target.rows)
    {d : Nat} (selected : (assignments written typed sort target).At d) :=
  {arrow : (assignments written typed sort source).At d // arrow.thenMap maps = selected}

noncomputable def atGeneric {source target : Model C written} (maps : Strict source.rows target.rows)
    {d : Nat} (selected : (assignments written typed sort target).At d)
    (arrow : ActualLift written typed sort maps selected) : LiftAtGeneric written typed sort maps selected :=
  ⟨⟨⟨ULift.up (genericCube d), arrow.val⟩, arrow.property.trans (parameter_generic written typed sort target selected).symm⟩, rfl⟩

noncomputable def readGeneric {source target : Model C written} (maps : Strict source.rows target.rows)
    {d : Nat} (selected : (assignments written typed sort target).At d)
    (lifted : LiftAtGeneric written typed sort maps selected) : ActualLift written typed sort maps selected :=
  ⟨lifted.val.val.2,
    (lifted_assignment_exact written typed sort maps selected lifted.val).trans
      ((congrArg (assignedParameter written typed sort target selected).apply lifted.property).trans
        (parameter_generic written typed sort target selected))⟩

theorem read_atGeneric {source target : Model C written} (maps : Strict source.rows target.rows)
    {d : Nat} (selected : (assignments written typed sort target).At d) (arrow : ActualLift written typed sort maps selected) :
    readGeneric written typed sort maps selected (atGeneric written typed sort maps selected arrow) = arrow :=
  Subtype.ext rfl

theorem atGeneric_read {source target : Model C written} (maps : Strict source.rows target.rows)
    {d : Nat} (selected : (assignments written typed sort target).At d) (lifted : LiftAtGeneric written typed sort maps selected) :
    atGeneric written typed sort maps selected (readGeneric written typed sort maps selected lifted) = lifted :=
  Subtype.ext (Subtype.ext (Prod.ext lifted.property.symm rfl))

/-- The corresponding parameter in the physical carrier is the
    evaluation of the entire selected strict assignment. -/
noncomputable def physicalParameter (target : Model C written) {d : Nat}
    (selected : (assignments written typed sort target).At d) :
    Map (cubeParameters.{m} d) (target.carrier.carrier sort) :=
  (assignedParameter written typed sort target selected).thenMap
    (evaluationIso written typed sort target).forward

theorem physicalParameter_exact (target : Model C written) {d : Nat}
    (selected : (assignments written typed sort target).At d) :
    physicalParameter written typed sort target selected =
      (readParameter.{m} d).thenMap (nameMap (eval written typed sort target selected)) := by
  apply Map.equal_of_apply_eq
  intro e value
  rcases value with ⟨point⟩
  induction point using Quot.ind with
  | mk sub => exact eval_precompose written typed sort target selected sub

private def transportPullback {A B P A' B' : Presheaf.{m}}
    (first : Iso A A') (next : Iso B B') (p : Map A B) (q : Map A' B')
    (square : ∀ {e : Nat} (x : A.At e), next.forward.apply (p.apply x) = q.apply (first.forward.apply x))
    (parameter : Map P B) :
    Iso (p.pullback parameter) (q.pullback (parameter.thenMap next.forward)) where
  forward := ⟨fun point =>
    ⟨(point.val.1, first.forward.apply point.val.2),
      (square point.val.2).symm.trans (congrArg next.forward.apply point.property)⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (first.forward.natural point.val.2 sub))⟩
  backward := ⟨fun point => ⟨(point.val.1, first.backward.apply point.val.2), by
    let value := p.apply (first.backward.apply point.val.2)
    have forward :
        next.forward.apply value = next.forward.apply (parameter.apply point.val.1) :=
      (square (first.backward.apply point.val.2)).trans
        ((congrArg q.apply (first.forward_backward point.val.2)).trans point.property)
    exact (next.backward_forward value).symm.trans
      ((congrArg next.backward.apply forward).trans (next.backward_forward _))⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (first.backward.natural point.val.2 sub))⟩
  backward_forward point := Subtype.ext (Prod.ext rfl (first.backward_forward point.val.2))
  forward_backward point := Subtype.ext (Prod.ext rfl (first.forward_backward point.val.2))

/-- Evaluation identifies the entire strict lift family with the
    carrier pullback over the same parameter. -/
noncomputable def liftFamilyIso {source target : Model C written} (maps : Strict source.rows target.rows)
    {d : Nat} (selected : (assignments written typed sort target).At d) :
    Iso (liftFamily written typed sort maps selected)
      ((maps.1.component sort).pullback (physicalParameter written typed sort target selected)) :=
  transportPullback (evaluationIso written typed sort source) (evaluationIso written typed sort target)
    (postcompose written typed sort maps) (maps.1.component sort) (fun _ => rfl)
    (assignedParameter written typed sort target selected)

namespace AcceptedChains

open ProfileCompiler.Independent.AppendConstruction
open DeclarativeRaw.Named (Names)

variable {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {earlier terminal : StageType} (route : AdaptiveSequential.Chain earlier terminal)

private noncomputable abbrev reduction := RelativeSeedSlices.AcceptedChains.routeRestriction route

/-- An arbitrary separated full model of the actual upper checked
    presentation gives the actual restricted old model. -/
noncomputable def modelReduct (model : Model C terminal.written) : Model C earlier.written :=
  ⟨model.carrier, route.reduct model.rows, route.reduct_full model.rows model.full,
    (reduction route).separated model.rows model.separated⟩

noncomputable def mapReduct {source target : Model C terminal.written} (maps : Strict source.rows target.rows) :
    Strict (modelReduct route source).rows (modelReduct route target).rows :=
  (reduction route).strict maps

variable (j : J.Obj)

set_option hygiene false in
local notation "Seed(" d ")" => generator earlier.written earlier.certificate.typed j d
set_option hygiene false in
local notation "Assignments(" model ")" => assignments earlier.written earlier.certificate.typed j (modelReduct route model)

/-- Each generalized point is a literal object of the old-seed comma
    category for the represented free seed at that dimension. -/
noncomputable def seeded (model : Model C terminal.written) {d : Nat} (chosen : (Assignments(model)).At d) :
    RelativeSeedSlices.Object (reduction route) terminal.written (Seed(d)).rows :=
  ⟨model.carrier, model.rows, model.full, chosen⟩

theorem seed_commutes {source target : Model C terminal.written} {d : Nat}
    (first : (Assignments(source)).At d) (last : (Assignments(target)).At d)
    (move : Strict source.rows target.rows) :
    (seeded route j source first).unit.thenMap ((reduction route).strict move) = (seeded route j target last).unit ↔
    (move.1.component j).apply (eval earlier.written earlier.certificate.typed j (modelReduct route source) first) =
      eval earlier.written earlier.certificate.typed j (modelReduct route target) last :=
  respects_seed_iff earlier.written earlier.certificate.typed j first last (mapReduct route move)

noncomputable def seededLifts {source target : Model C terminal.written} (move : Strict source.rows target.rows)
    {d : Nat} (chosen : (Assignments(target)).At d) : Presheaf.{m} :=
  liftFamily earlier.written earlier.certificate.typed j (mapReduct route move) chosen

noncomputable def seededLiftProjection {source target : Model C terminal.written} (move : Strict source.rows target.rows)
    {d : Nat} (chosen : (Assignments(target)).At d) :
    Map (seededLifts route j move chosen) (cubeParameters.{m} d) :=
  liftProjection earlier.written earlier.certificate.typed j (mapReduct route move) chosen

/-- The chosen certification of the actual upper leg fills the
    strict old seed lifts in every allowed relative cubical face. -/
noncomputable def seededFillers {cof : Cofibrations} {source target : Model C terminal.written}
    (move : Strict source.rows target.rows) (lifts : LeftLeg cof move.1)
    {d : Nat} (chosen : (Assignments(target)).At d) :
    CubeLifting.HasFillers (seededLiftProjection route j move chosen) cof :=
  liftFamilyFillers earlier.written earlier.certificate.typed j (mapReduct route move) (lifts j) chosen

end AcceptedChains

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RepresentableSeedCubes
