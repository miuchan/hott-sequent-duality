import CubicalLexicalReplayIdentity
import CubicalParameterPathConfluenceObstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.CubicalReplayIdentity.Example

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)
open DependentPaths (Ambient endpointSite genericSite)
open DependentKan (BoundaryCheck Exterior Sides Valid capMember capMember_parameter sideLine sideLine_parameter)
open PathConfluenceObstruction (registry eqIso convert_section_heq)
open OrdinaryReplayIdentity (identityContext identity_admissible)

variable {context : Presheaf.{0}} {count : Nat}

private def terminalMap (context : Presheaf.{0}) : Map context terminal :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private def natIn (context : Presheaf.{0}) : ExpectedType context :=
  ⟨fibrantNat.reindex (terminalMap context), .pull (.given fibrantNat) (terminalMap context)⟩

private def numeral (context : Presheaf.{0}) (label : Nat) : Section (natIn context).type :=
  ⟨⟨fun site => ⟨site, label⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def supplied (scope : Telescope context count) (label : Nat) : SurfaceReading scope :=
  .ofDecorated (.given (natIn context).form (numeral context label))

private noncomputable def exactBoundary {arity : Nat} (faces : Fin arity → Exterior context)
    (ambient : Ambient context) : BoundaryCheck faces ambient where
  test cap sides := by
    classical
    exact decide (Valid faces cap sides)
  exact cap sides := by
    classical
    exact Iff.intro of_decide_eq_true decide_eq_true

private noncomputable def host : LexicalHost where
  conversions := registry
  typeName {context} {_} _ label := if label = 0 then some (natIn context) else none
  termName scope label := if label = 7 ∨ label = 3 then some (supplied scope label) else none
  pathHead _ := none
  pathBoundary _ := none
  glueBoundary _ := none
  kanBoundary faces ambient := some (exactBoundary faces ambient)

private abbrev scope := Telescope.empty terminal
private def declarations := VariableDeclarations.default scope
private def ctx := identityContext scope declarations
private abbrev family := (natIn (intervalProduct terminal)).type
private abbrev form := (natIn (intervalProduct terminal)).form
private def guard := WrittenFace.ofScoped scope .top
private def capForm := Derivation.pull form (endpointSite terminal false)
private def wallForm := Derivation.pull form guard.interpret.includeInterval

private theorem natAlong {context other : Presheaf.{0}} (map : Map other context) :
    (natIn other).type = (natIn context).type.reindex map := by
  symm
  change (fibrantNat.reindex (terminalMap context)).reindex map = fibrantNat.reindex (terminalMap other)
  rw [fibrantNat.reindex_compose]
  exact congrArg fibrantNat.reindex (Map.equal_of_apply_eq fun _ => rfl)

private def checkedNumeral (scope : Telescope context count) {type : Small context} (form : Derivation context type)
    (same : (natIn context).type = type) (label : Nat) : SurfaceAt scope form :=
  ⟨_, .convert form (eqIso same) (supplied scope label).term, rfl⟩

private theorem checksNumeral (scope : Telescope context count) (declarations : VariableDeclarations scope)
    {type : Small context} (form : Derivation context type) (same : (natIn context).type = type) (label : Nat)
    (provided : label = 7 ∨ label = 3) :
    Checks host scope declarations (.name label) ⟨⟨type, form⟩, none⟩ (checkedNumeral scope form same label) := by
  have named : host.termName scope label = some (supplied scope label) := by
    change (if label = 7 ∨ label = 3 then some (supplied scope label) else none) = _
    rw [ite_eq_left provided]
  apply Checks.convert (.name named)
  classical
  change (if equal : (natIn context).type = type then some (eqIso equal) else none) = _
  rw [dite_eq_left same]
  rfl

private def cap : SurfaceAt scope capForm := checkedNumeral scope capForm (natAlong (endpointSite terminal false)) 7
private def wall (label : Nat) : SurfaceAt (.dimension (.face scope guard.interpret.face)) wallForm :=
  checkedNumeral _ wallForm (natAlong guard.interpret.includeInterval) label

private def oneWall (label : Nat) : LexicalWalls 0 scope.dimensionCount := .extend .top (.name label) .empty
private def table (label : Nat) : WallReadings scope form :=
  extendWalls guard (wall label) ⟨0, fun i => i.elim0, fun i => i.elim0⟩

private theorem capChecks : Checks host scope declarations (.name 7) ⟨⟨_, capForm⟩, none⟩ cap :=
  checksNumeral scope declarations capForm _ 7 (.inl rfl)

private theorem wallChecks (label : Nat) (provided : label = 7 ∨ label = 3) :
    ChecksWalls host scope declarations form (oneWall label) (table label) :=
  .extend (checksNumeral _ ((declarations.faceExtension guard.interpret.face).dimensionExtension)
    wallForm _ label provided) (.empty declarations form)

private theorem wallNat (label : Nat) (site : (intervalProduct guard.interpret.face.context).At d) :
    ((wall label).member.member.apply site).2 = label := by
  have exactValue := convert_section_heq (natAlong guard.interpret.includeInterval) (numeral _ label) site
  exact congrArg (fun value => value.2) (eq_of_heq exactValue)

private theorem capNat (site : terminal.At d) : (cap.member.member.apply site).2 = (7 : Nat) := by
  have exactValue := convert_section_heq (natAlong (endpointSite terminal false)) (numeral terminal 7) site
  exact congrArg (fun value => value.2) (eq_of_heq exactValue)

private theorem fits : Valid (wallExteriors (table 7)) cap.member (wallSections (table 7)) := by
  constructor
  · intro d index site
    change Fin 1 at index
    have only : (index : Fin 1) = 0 := Subsingleton.elim _ _
    subst index
    have atSite : family.family.projection.apply
        (family.family.total.restrict (sideLine guard.interpret (wall 7).member site) (BoundSides.CubeSub.close false)) =
      ((capMember false cap.member).apply site.val).1 := by
      exact (family.family.projection.natural _ (BoundSides.CubeSub.close false)).symm.trans
        ((congrArg (fun point => (intervalProduct terminal).restrict point (BoundSides.CubeSub.close false))
          (sideLine_parameter guard.interpret (wall 7).member site)).trans (capMember_parameter false cap.member site.val).symm)
    apply Sigma.ext atSite
    exact heq_of_eq ((wallNat 7 (genericSite guard.interpret.face.context site)).trans (capNat site.val).symm)
  · intro d left right site onLeft onRight
    change Fin 1 at left right
    have same : (left : Fin 1) = (right : Fin 1) := Subsingleton.elim _ _
    subst right
    rfl

private def written : LexicalTerm 0 scope.dimensionCount := .compose (.name 0) (.name 7) (oneWall 7)
private def reading : SurfaceReading scope := .ofDecorated
  (.compose (wallExteriors (table 7)) (table 7).guards rfl form cap.term (fun i => ((table 7).checked i).term) fits)

private theorem accepts : Synthesizes host scope declarations written reading := by
  have formed : Forms host (.dimension scope) declarations.dimensionExtension (.name 0) ⟨⟨family, form⟩, none⟩ :=
    .name rfl
  exact .compose formed capChecks (wallChecks 7 (.inl rfl)) rfl fits

/-- At the full written face, the computed upper value is the actual
numeral carried by the independently checked whole wall. -/
theorem one_wall_computes_seven : (reading.member.member.apply (d := 0) ()).2 = (7 : Nat) := by
  let index : Fin (table 7).arity := ⟨0, by decide⟩
  have active : (wallExteriors (table 7) index).face.holds (terminal.restrict (d := 0) () BoundSides.CubeSub.identity) := by
    cbv
  have upper := congrArg (fun (value : family.family.total.At 0) => value.2)
    (DependentKan.compose_on_row fits () BoundSides.CubeSub.identity index active)
  change (reading.member.member.apply (d := 0) ()).2 =
    ((wall 7).member.member.apply (genericSite guard.interpret.face.context ⟨(), active⟩)).2 at upper
  exact upper.trans (wallNat 7 _)

/-- This checking derivation uses the cap and one independently checked
whole wall. The full lexical replay preserves the literal decorated
composition and its formation. -/
theorem one_wall_composition_replays_exactly :
    synthesizeWithDeclarations host scope declarations written = some reading ∧
    ∃ moved : RecheckedSynthesis host ctx written reading,
      moved.reading = reading ∧ HEq moved.reading.formation reading.formation ∧
      moved.reading.term.ruleTree = .node .kan [.node .leaf [], .node .leaf []] := by
  refine ⟨(synthesize_iff host scope declarations written reading).mpr accepts, ?_⟩
  obtain ⟨moved, same⟩ := synthesis_exact host ctx (identity_admissible scope declarations) accepts
  have literal : moved.reading = reading := eq_of_heq same
  refine ⟨moved, literal, ?_⟩
  rw [literal]
  exact ⟨HEq.rfl, rfl⟩

private def ambientComparison : Comparison family family ctx.dimensionBinder.geometry.map :=
  ⟨FamilyMap.identityFamily family.family.projection, FamilyMap.identityLift family.family.projection,
    FamilyMap.identity_preserves family.kan⟩

private theorem alignedAmbient : OrdinaryReplayIdentity.Aligned ctx.dimensionBinder ⟨family, form⟩ ⟨family, form⟩ ambientComparison :=
  .same (.dimension scope) declarations.dimensionExtension
    ctx.written.dimensionBinder ctx.dimensionBinder.geometry ⟨family, form⟩ ambientComparison rfl (fun _ => rfl)

/-- The independent one-wall traversal retains the actual ordered
whole-wall certificate, including its guard and decorated section. -/
theorem one_wall_table_replays_exactly :
    (table 7).arity = 1 ∧ (table 7).guards ⟨0, by decide⟩ = guard ∧
    ∃ moved : RecheckedKanWalls host ctx form ambientComparison (oneWall 7) (table 7),
      HEq moved.reading (table 7) :=
  ⟨rfl, rfl, walls_exact host ctx (identity_admissible scope declarations) form form ambientComparison
    alignedAmbient (wallChecks 7 (.inl rfl))⟩

/-- Changing only the independently checked wall numeral to three
violates the lower-face boundary. The offered exact test rejects it. -/
theorem changed_wall_rejected :
    ChecksWalls host scope declarations form (oneWall 3) (table 3) ∧
    (exactBoundary (wallExteriors (table 3)) family).test cap.member (wallSections (table 3)) = false := by
  refine ⟨wallChecks 3 (.inr rfl), ?_⟩
  have mismatch (valid : Valid (wallExteriors (table 3)) cap.member (wallSections (table 3))) : False := by
    let index : Fin (table 3).arity := ⟨0, by decide⟩
    let origin : (wallExteriors (table 3) index).face.context.At 0 := ⟨(), by cbv⟩
    have lower := congrArg (fun (value : family.family.total.At 0) => value.2) (valid.lower index origin)
    change ((wall 3).member.member.apply (genericSite guard.interpret.face.context origin)).2 =
      (cap.member.member.apply (d := 0) ()).2 at lower
    have impossible := (wallNat 3 (genericSite guard.interpret.face.context origin)).symm.trans
      (lower.trans (capNat (d := 0) ()))
    exact (by decide : (3 : Nat) ≠ 7) impossible
  cases outcome : (exactBoundary (wallExteriors (table 3)) family).test cap.member (wallSections (table 3))
  · rfl
  · exact (mismatch (((exactBoundary (wallExteriors (table 3)) family).exact _ _).mp outcome)).elim

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.CubicalReplayIdentity.Example
