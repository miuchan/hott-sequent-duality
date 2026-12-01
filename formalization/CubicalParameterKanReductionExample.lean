import CubicalParameterUnifiedReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterKanExample

open BoundSides (CubeSub)
open DependentPaths (endpointSite generic_endpoint)
open FormationCompiler (Derivation)
open PresheafNat (terminal naturals fibrantNat discreteMotive)
open Russell.UATransport (intervalProduct)
open ScheduledRussellProducts (Small)

private abbrev scope := Telescope.empty terminal

private def terminalMap (context : Presheaf.{0}) : Map context terminal :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private def numeral : Map fibrantNat.family.total naturals :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

private def indexed : Small fibrantNat.family.total :=
  (discreteMotive fun n => Fin (n+1)).reindex numeral

private abbrev pairType := fibrantNat.sigma indexed
private abbrev PairValue := Sigma fun n : Nat => Fin (n+1)

private abbrev line (context : Presheaf.{0}) : DependentPaths.Ambient context :=
  pairType.reindex (terminalMap (intervalProduct context))

private def formed (context : Presheaf.{0}) : Derivation _ (line context) :=
  .pull (.sigma (.given fibrantNat) (.given indexed)) (terminalMap (intervalProduct context))

private def pairData {context : Presheaf.{0}} {d : Nat}
    (point : (line context).family.total.At d) : PairValue := point.2

private def guards (_ : Fin 1) : WrittenFace scope := .ofScoped scope .top
private abbrev faces (index : Fin 1) := (guards index).interpret

private theorem faceFull (index : Fin 1) {d : Nat} (site : terminal.At d) : (faces index).face.holds site := by
  change ((WrittenFace.ofScoped scope .top).interpret).face.holds site
  rw [WrittenFace.interpret_scoped]
  change (scope.quoteExpression site .top).val.erase.holds [] = true
  change (NeutralSpines.DimensionCode.ofExpression BoundSides.Dimension.top).val.erase.eval
    ([].contains : CCHMGeometry.Literal → Bool) = true
  rw [NeutralSpines.DimensionCode.ofExpression_eval]
  rfl

private def capAtZero (cap : Section ((line terminal).reindex (endpointSite terminal false))) : PairValue :=
  ((DependentKan.capMember false cap).apply (d := 0) ()).2

private def wallAtZero (walls : DependentKan.Sides faces (line terminal)) : PairValue :=
  ((line terminal).family.total.restrict
    (DependentKan.sideLine (faces 0) (walls 0) (d := 0) ⟨(), faceFull 0 ()⟩) (CubeSub.close false)).2

private def comparePair (first next : PairValue) : Bool :=
  decide (first.1 = next.1) && decide (first.2.val = next.2.val)

private theorem comparePair_exact (first next : PairValue) : comparePair first next = true ↔ first = next := by
  simp only [comparePair, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨index, item⟩
    cases first with
    | mk firstName firstItem =>
      cases next with
      | mk nextName nextItem =>
        change firstName = nextName at index
        cases index
        exact congrArg (Sigma.mk firstName) (Fin.ext item)
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- In this terminal-base example the constant dependent pair family
reduces boundary agreement to a comparison of the two finite data
fields at the lower vertex. -/
private def boundary : DependentKan.BoundaryCheck faces (line terminal) where
  test cap walls := comparePair (capAtZero cap) (wallAtZero walls)
  exact cap walls := by
    rw [comparePair_exact]
    constructor
    · intro same
      constructor
      · intro d index site
        have atZero : index = 0 := Subsingleton.elim _ _
        subst index
        have close : CubeSub d 0 := fun _ => .bottom
        have wallSpecialized := DependentKan.sideLine_restrict (faces 0) (walls 0) site close
        have siteZero : (faces 0).face.context.restrict site close = ⟨(), faceFull 0 ()⟩ :=
          Subtype.ext (Unit.ext _ _)
        rw [siteZero] at wallSpecialized
        have wallData : (DependentKan.sideLine (faces 0) (walls 0) site).2 = wallAtZero walls :=
          congrArg (@pairData terminal 1) wallSpecialized
        have capData : ((DependentKan.capMember false cap).apply site.val).2 = capAtZero cap :=
          congrArg (@pairData terminal 0)
            ((DependentKan.capMember false cap).natural site.val close)
        apply Sigma.ext
        · exact ((line terminal).family.projection.natural _ (CubeSub.close false)).symm.trans
            ((congrArg (fun point => (intervalProduct terminal).restrict point (CubeSub.close false))
              (DependentKan.sideLine_parameter (faces 0) (walls 0) site)).trans
              (DependentKan.capMember_parameter false cap site.val).symm)
        · exact heq_of_eq (wallData.trans (same.symm.trans capData.symm))
      · intro d first next site onFirst onNext
        have indexSame : first = next := Subsingleton.elim _ _
        subst next
        rfl
    · intro accepted
      have same := accepted.lower 0 (d := 0) ⟨(), faceFull 0 ()⟩
      exact (congrArg (@pairData terminal 0) same).symm

private def written : CodedComposition scope 1 :=
  ⟨line terminal, formed terminal, guards, boundary⟩

private def sample : PairValue := ⟨6, (2 : Fin 7)⟩

private def capValue (value : PairValue) : Section written.capType :=
  ⟨⟨fun point => ⟨point, value⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def wallValue (index : Fin 1) : Section (written.sideType index) :=
  ⟨⟨fun point => ⟨point, sample⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

#guard boundary.test (capValue sample) wallValue
#guard !(boundary.test (capValue ⟨6, (3 : Fin 7)⟩) wallValue)

/-- This fixture uses an annotation registry based on classical equality
of actual type structures. Its numeric boundary test is executable. -/
private noncomputable def registry : Conversions where
  query {_ before after} _ _ := by
    classical
    exact if same : before = after then some (same ▸ FibrantIso.identity before) else none

private def identityChecked {context : Presheaf.{0}} {scope : Telescope context count}
    (inferred : Typed scope) (form : Derivation context inferred.type) : TypedAt scope inferred.type :=
  ⟨convert (FibrantIso.identity inferred.type) inferred.checked.member,
    .convert form (FibrantIso.identity inferred.type) inferred.checked.derivation⟩

private theorem identityFits {context : Presheaf.{0}} {scope : Telescope context count}
    (inferred : Typed scope) (form : Derivation context inferred.type) :
    inferred.coerceTo registry form = some (identityChecked inferred form) := by
  classical
  unfold Typed.coerceTo
  change ((if same : inferred.type = inferred.type then some (same ▸ FibrantIso.identity inferred.type)
      else none).map _) = _
  rw [dite_eq_left rfl]
  rfl

private theorem identityMember {context : Presheaf.{0}} {scope : Telescope context count}
    (inferred : Typed scope) (form : Derivation context inferred.type) :
    (identityChecked inferred form).member = inferred.checked.member := by
  apply section_eq_of_member
  exact Map.equal_of_apply_eq fun _ => rfl

private def leafArgument {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    (form : Derivation context type) (member : Section type) :
    ParameterSelectedArgument registry form (.given (scope := scope) form member) :=
  ⟨.given form member, identityChecked (.given form member) form, .given form member, identityFits _ _⟩

private def wrap {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {form : Derivation context type} {raw : ParameterRaw scope}
    (argument : ParameterSelectedArgument registry form raw) :
    ParameterSelectedArgument registry form (.ascribe form raw) :=
  ⟨⟨type, argument.checked⟩, identityChecked ⟨type, argument.checked⟩ form,
    .ascribe form argument.read argument.chosen, identityFits _ _⟩

private theorem wrapMember {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {form : Derivation context type} {raw : ParameterRaw scope}
    (argument : ParameterSelectedArgument registry form raw) : (wrap argument).checked.member = argument.checked.member :=
  identityMember _ _

private def cap : ParameterRaw scope := .ascribe written.capFormation (.given written.capFormation (capValue sample))

private def walls (index : Fin 1) : ParameterRaw (written.sideScope index) :=
  .ascribe (written.sideFormation index)
    (.ascribe (written.sideFormation index) (.given (written.sideFormation index) (wallValue index)))

private def accepted : written.ParameterInputs registry cap walls where
  capRead := wrap (leafArgument written.capFormation (capValue sample))
  wallReads index := wrap (wrap (leafArgument (written.sideFormation index) (wallValue index)))
  checked := by
    have capSame : (wrap (leafArgument (scope := scope) written.capFormation (capValue sample))).checked.member = capValue sample :=
      (wrapMember _).trans (identityMember _ _)
    have wallsSame : (fun index : Fin 1 => (wrap (wrap
        (leafArgument (scope := written.sideScope index) (written.sideFormation index) (wallValue index)))).checked.member) =
        wallValue := by
      funext index
      exact (wrapMember _).trans ((wrapMember _).trans (identityMember _ _))
    rw [capSame, wallsSame]
    rfl

private def nextWalls (index : Fin 1) : ParameterRaw (written.sideScope index) :=
  .ascribe (written.sideFormation index)
    (.given (written.sideFormation index)
      (leafArgument (scope := written.sideScope index) (written.sideFormation index) (wallValue index)).checked.member)

private def initial : ParameterRaw scope := .compose written cap walls
private def afterWall : ParameterRaw scope := .compose written cap nextWalls

private theorem wallStep (index : Fin 1) : ParameterRaw.UnifiedStep registry (walls index) (nextWalls index) :=
  .ascribe (written.sideFormation index) (.root (.leaf (.ascribed (written.sideFormation index) (wallValue index)
    (written.sideFormation index) (leafArgument (written.sideFormation index) (wallValue index)))))

private theorem nested : ParameterRaw.UnifiedStep registry initial afterWall :=
  .composeWall written cap 0 (wallStep 0) (fun _ different => (different (Subsingleton.elim _ _)).elim)

private def kernel : KanKernel written.ambient :=
  (KanKernel.sigma fibrantNat indexed).pull (terminalMap (intervalProduct terminal))

private noncomputable def leaf : ParameterRaw scope :=
  .given accepted.result.inferredMember.formation accepted.result.inferredMember.member

/-- Both computed contractions and a nested ascription contraction
in the dependent pair wall join at the literal accepted upper leaf. -/
theorem nested_wall_joins_kernel_and_full :
    initial.infer registry = some accepted.result ∧
    written.reduceParameterKernel registry cap walls = some leaf ∧
    written.reduceParameterFull registry cap walls 0 (faceFull 0) = some leaf ∧
    ParameterRaw.UnifiedStep registry initial afterWall ∧
    ParameterRaw.UnifiedSteps registry afterWall leaf ∧
    ∃ output, leaf.infer registry = some output ∧ output.inferredMember = accepted.result.inferredMember := by
  have read : initial.infer registry = some accepted.result := (ParameterRaw.infer_iff registry _ _).mpr accepted.reads
  have contractions := written.kernel_full_same read (kernel := kernel) rfl 0 (faceFull 0)
  have exactHead : written.ParameterHeadStep registry cap walls leaf := written.reduceParameterKernel_sound contractions.1
  have joined := (ParameterRaw.kan_confluent_from exactHead read).2 (.single nested)
  obtain ⟨output, rechecked, same⟩ := exactHead.recheck read
  exact ⟨read, contractions.1, contractions.2, nested, joined, output, rechecked, same.symm⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterKanExample
