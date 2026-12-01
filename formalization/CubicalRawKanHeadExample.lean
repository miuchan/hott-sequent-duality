import CubicalRawKanHeadReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.KanHeadExample

open PresheafNat (terminal naturals fibrantNat discreteMotive)
open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open BoundSides (CubeSub)

private abbrev scope := Telescope.empty terminal

private def numeral : Map fibrantNat.family.total naturals :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

private def indexed : Small fibrantNat.family.total :=
  (discreteMotive fun n => Fin (n+1)).reindex numeral

private abbrev pairType := fibrantNat.sigma indexed
private abbrev line := pairType.reindex (forgetDimension terminal)

private def formed : Derivation _ line :=
  .pull (.sigma (.given fibrantNat) (.given indexed)) (forgetDimension terminal)

private def noGuards : Fin 0 → BoundSides.Dimension scope.dimensionCount := Fin.elim0

private def boundary : DependentKan.BoundaryCheck
    (fun i => DependentKan.Exterior.scoped scope (noGuards i)) line where
  test _ _ := true
  exact _ _ :=
    ⟨fun _ => ⟨(fun index => index.elim0), (fun first => first.elim0)⟩, fun _ => rfl⟩

private def written : WrittenComposition scope 0 :=
  ⟨line, formed, noGuards, boundary⟩

private def capMember (n : Nat) (item : Fin (n+1)) : Section written.capType :=
  ⟨⟨fun site => ⟨site, ⟨n, item⟩⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def cap (n : Nat) (item : Fin (n+1)) : Raw scope :=
  .given written.capFormation (capMember n item)

private def walls (index : Fin 0) : Raw (written.sideScope index) :=
  index.elim0

private noncomputable def identityQueries : Conversions where
  query {_ before after} _ _ := by
    classical
    exact if same : before = after then some (same ▸ FibrantIso.identity before) else none

private def checkedCap (n : Nat) (item : Fin (n+1)) : TypedAt scope written.capType :=
  ⟨capMember n item, .convert written.capFormation (FibrantIso.identity written.capType)
    (.supplied written.capFormation (capMember n item))⟩

private theorem chosen (n : Nat) (item : Fin (n+1)) :
    (Typed.given (scope := scope) written.capFormation (capMember n item)).coerceTo identityQueries written.capFormation =
      some (checkedCap n item) := by
  classical
  change (if same : written.capType = written.capType then some (same ▸ FibrantIso.identity written.capType)
      else none).map _ = _
  rw [dite_eq_left rfl]
  rfl

private def acceptedInputs (n : Nat) (item : Fin (n+1)) : written.Inputs identityQueries (cap n item) walls :=
  ⟨⟨_, checkedCap n item, .given _ _, chosen n item⟩, fun i => i.elim0, rfl⟩

private def kernel : KanKernel line := (KanKernel.sigma fibrantNat indexed).pull (forgetDimension terminal)

private theorem head_selected : selectKanKernel written.formed = some kernel := rfl

/-- Even the identity probe has no full row in this written box. -/
theorem no_active_wall (n : Nat) (item : Fin (n+1)) (d : Nat) (sub : CubeSub d e) :
    ¬ (DependentKan.box (acceptedInputs n item).valid (d := d) ()).extent.holds sub := by
  intro active
  obtain ⟨row, _⟩ := active
  exact row.elim0

private noncomputable def reduced (n : Nat) (item : Fin (n+1)) : Raw scope :=
  .given written.resultFormation ((acceptedInputs n item).value kernel)

theorem selected_dependent_pair (n : Nat) (item : Fin (n+1)) :
    ((acceptedInputs n item).value kernel).member.apply (d := 0) () = ⟨(), ⟨n, item⟩⟩ := by
  rw [(acceptedInputs n item).value_exact kernel]
  rfl

/-- Kernel dispatch crosses the written pull of the sum formation.
The computed raw term rechecks at its exact upper type and section. -/
theorem pulled_sigma_computes_and_rechecks (n : Nat) (item : Fin (n+1)) :
    Raw.computeTypeKan identityQueries written (cap n item) walls = some (reduced n item) ∧
      ∃ before after,
        (Raw.compose written (cap n item) walls).infer identityQueries = some before ∧
        (reduced n item).infer identityQueries = some after ∧
        before.inferredMember = after.inferredMember := by
  let actual := acceptedInputs n item
  let contraction := Raw.TypeKanRootStep.compute written (cap n item) walls kernel head_selected actual
  have selected := (Raw.computeTypeKan_iff identityQueries written (cap n item) (reduced n item) walls).mpr contraction
  obtain ⟨output, derivation, same⟩ := contraction.preserve actual.elaborates
  exact ⟨selected, actual.elaborate, output, (Raw.infer_iff _ _ _).mpr actual.elaborates,
    (Raw.infer_iff _ _ _).mpr derivation, same⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.KanHeadExample
