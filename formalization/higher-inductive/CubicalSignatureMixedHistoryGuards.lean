import CubicalSignatureKaposiKovacsLargeGuardedFields
import CubicalSignatureMemberChartDescent

namespace NatCubical.Glue.Sections.SignatureMixedHistoryGuards

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeAt TypeForm)
open SignatureCompleteSignature (TypeHost)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm RawSignature)
open SignatureKaposiKovacsLargeGuardedFields (Graph Boundary BoundaryPolicy AcceptedLarge Satisfies choose
  choose_iff choose_replays LargeTerminal History)
open SignatureMemberChartDescent (DegreewiseSurjective)

universe u v m w

noncomputable section

section Covers

variable {A X Y : Context.{u}} {formed : TypeForm A} {parameter : Map X A} {Index : Type v}
  (graph : Graph formed parameter) (boundaries : Index → Boundary formed parameter) (change : Map Y X)

/-- A degreewise surjective parameter change reflects every typed equality on each original
    boundary, via the actual pullback of its parameter context. -/
theorem satisfies_of_cover (cover : DegreewiseSurjective change)
    (checked : Satisfies (graph.pull change) (fun address => (boundaries address).pull change)) :
    Satisfies graph boundaries := by
  intro address
  apply Map.equal_of_apply_eq
  intro degree point
  let boundary := boundaries address
  obtain ⟨over, same⟩ := cover degree (boundary.along.apply point)
  let lifted : (boundary.along.pullback change).At degree := ⟨⟨over, point⟩, same.symm⟩
  have pulled := congrArg (fun map => map.apply lifted) (checked address)
  change graph.value.apply (change.apply over) = boundary.expected.value.apply point at pulled
  exact (congrArg graph.value.apply same.symm).trans pulled

theorem choose_presence_cover (cover : DegreewiseSurjective change) :
    (choose (graph.pull change) (fun address => (boundaries address).pull change)).isSome ↔ (choose graph boundaries).isSome := by
  rw [choose_iff, choose_iff]
  exact ⟨satisfies_of_cover graph boundaries change cover, fun allowed => allowed.pull change⟩

end Covers

section History

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {native : Host.{u}} {TermSyntax : Type w} {lexical : TypeHost.{u,w} TermSyntax} {translate : RawTerm → TermSyntax}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq
set_option hygiene false in
local notation "Mixed" => History.{u,v,m,w} native lexical translate

/-- The final native context projects to the original prefix along the actual sequence of bound fields. -/
def projection : ∀ {scope finish : Scope.{u}} {earlier terminal : Stage} {written : RawSignature},
    Mixed scope earlier written finish terminal → Map finish.total scope.total
  | _, _, _, _, _, .empty _ _ => Map.identityMap _
  | _, _, _, _, _, .ordinary _ field tail =>
    (projection tail).thenMap (TypeAt.here field.formed).atCurrent.projection
  | _, _, _, _, _, .large accepted tail =>
    (projection tail).thenMap (TypeAt.here accepted.formed).atCurrent.projection

structure LargeSite (native : Host.{u}) (finish : Scope.{u}) where
  scope : Scope.{u}
  written : RawType
  policy : BoundaryPolicy.{u,v} native scope written
  accepted : AcceptedLarge native scope written policy
  suffix : Map finish.total (scope.bind accepted.formed).total

/-- Select an original declaration ordinal. A large guard carries its actual suffix map rather
    than a map supplied independently of the checked history. -/
def largeAt : ∀ {scope finish : Scope.{u}} {earlier terminal : Stage} {written : RawSignature},
    Mixed scope earlier written finish terminal → Fin written.length → Option (LargeSite.{u,v} native finish)
  | _, _, _, _, _, .empty _ _, index => index.elim0
  | _, _, _, _, _, .ordinary _ _ tail, index => Fin.cases none (largeAt tail) index
  | _, _, _, _, _, .large (scope := prior) (first := raw) (policy := policy) accepted tail, index =>
    Fin.cases (some ⟨prior, raw, policy, accepted, projection tail⟩) (largeAt tail) index

variable {scope finish : Scope.{u}} {earlier terminal : Stage} {written : RawSignature}
  (history : Mixed scope earlier written finish terminal)

theorem largeAt_presence (index : Fin written.length) : (largeAt history index).isSome ↔ LargeTerminal written[index.val] := by
  induction history with
  | empty => exact index.elim0
  | ordinary decoded field tail ih =>
    refine Fin.cases ?_ (fun next => ?_) index
    · exact ⟨fun impossible => False.elim (by cases impossible), fun large => (decoded large).elim⟩
    · exact ih next
  | large accepted tail ih =>
    refine Fin.cases ?_ (fun next => ?_) index
    · exact ⟨fun _ => accepted.terminal, fun _ => rfl⟩
    · exact ih next

theorem largeAt_written (index : Fin written.length) {site : LargeSite.{u,v} native finish}
    (found : largeAt history index = some site) : site.written = written[index.val] := by
  induction history with
  | empty => exact index.elim0
  | ordinary decoded field tail ih =>
    revert found
    refine Fin.cases ?_ (fun next => ?_) index
    · intro impossible
      cases impossible
    · exact ih next
  | large accepted tail ih =>
    revert found
    refine Fin.cases ?_ (fun next => ?_) index
    · intro equality
      cases Option.some.inj equality
      rfl
    · exact ih next

end History

namespace LargeSite

variable {native : Host.{u}} {finish X : Scope.{u}} (site : LargeSite.{u,v} native finish)
  (change : Map X.total finish.total)

set_option hygiene false in
local notation "Along" => change.thenMap site.suffix
set_option hygiene false in
local notation "Generic" => Graph.generic site.accepted.formed
set_option hygiene false in
local notation "Boundaries" => (site.policy site.accepted.formed site.accepted.native).2

/-- All original large guards replay along the actual suffix map and any further base change.
    The admitted field's lift into its original binder is exactly this composite. -/
theorem replay :
    (choose ((Generic).pull (Along)) (fun index => ((Boundaries) index).pull (Along))).isSome ∧
      ((Generic).pull (Along)).lift = (Along) := by
  constructor
  · exact (choose_iff _ _).mpr (site.accepted.guards.pull (Along))
  · rw [Graph.lift_pull, Graph.generic_lift]
    exact Map.equal_of_apply_eq fun _ => rfl

end LargeSite

end
end NatCubical.Glue.Sections.SignatureMixedHistoryGuards
