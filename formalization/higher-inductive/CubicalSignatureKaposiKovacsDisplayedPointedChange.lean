import CubicalSignatureKaposiKovacsDisplayedIdentityChange
import CubicalSignatureKaposiKovacsDisplayedDerivedJ

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedSmallIdentity
open SignatureKaposiKovacsDisplayedDerivedJ (displayedPointed pointPredicate)
open BasedIdentity (PointedMap)

universe u

noncomputable section

variable {host : Host.{u}} {scope nextScope : Scope.{u}} {P Q : Context.{u}}
  {before : Map P scope.total} {after : Map Q nextScope.total}
  {beforeType afterType beforePoint afterPoint : RawTerm}
  (old : CheckedCode host before beforeType) (next : CheckedCode host after afterType)
  (first : LiftedMember before old.code old.witness host beforePoint)
  (later : LiftedMember after next.code next.witness host afterPoint)
  (parameter : Map Q P)
  (names : parameter.thenMap (before.thenMap old.code.name) = after.thenMap next.code.name)

abbrev ordinaryChange := relative_ambient_map before after old.code next.code parameter names

variable (predicates : PredicateAt.ofWitness old.witness parameter = PredicateAt.ofWitness next.witness (Map.identityMap Q))

include predicates

theorem pointed_predicate_change :
    (pointPredicate old).reindex (ordinaryChange old next parameter names).value = pointPredicate next :=
  relative_named_predicate before after old.code next.code parameter names old.witness next.witness predicates

abbrev displayedAmbientChange := (pointPredicate old).family.realizedMap (ordinaryChange old next parameter names).value
  (congrArg Fibrant.family (pointed_predicate_change old next parameter names predicates))

private def displayedPointed_over_change :
    FamilyMap (displayedPointed next later).over (displayedPointed old first).over parameter where
  value := (displayedAmbientChange old next parameter names predicates).value
  over entry :=
    (congrArg (relativeAmbient before old.code).family.projection.apply
      ((displayedAmbientChange old next parameter names predicates).over entry)).trans
      ((ordinaryChange old next parameter names).over ((pointPredicate next).family.projection.apply entry))

variable (ordinaryPoint : (memberInPrefix after next.code later.member).thenMap (readRelativeMember after next.code) =
    (parameter.thenMap (memberInPrefix before old.code first.member)).thenMap (readRelativeMember before old.code))
  (displayedPoint : ∀ {d : Nat} (entry : Q.At d), HEq (later.lift.apply entry).2 (first.lift.apply (parameter.apply entry)).2)

/-- The chosen Cartesian change of the displayed pointed ambient.
Both the original point and its displayed fibre are the actual
values transported by the previous declarations. -/
def displayedPointedChange : PointedMap (displayedPointed next later) (displayedPointed old first) parameter where
  values := displayedPointed_over_change old next first later parameter names predicates
  point entry := by
    let display := displayedAmbientChange old next parameter names predicates
    let actual := later.lift.apply entry
    let desired := first.lift.apply (parameter.apply entry)
    have earlier := member_in_prefix_change before after old.code next.code parameter names first.member later.member ordinaryPoint
    have transfer := congrArg (fun name => name.apply entry) earlier
    have fromLater := congrArg (fun name => name.apply entry) later.projects
    have fromFirst := congrArg (fun name => name.apply (parameter.apply entry)) first.projects
    have site : (display.value.apply actual).1 = desired.1 :=
      (display.over actual).trans ((congrArg (ordinaryChange old next parameter names).value.apply fromLater).trans
        (transfer.trans fromFirst.symm))
    have stored := (pointPredicate old).family.realizedMap_value _
      (congrArg Fibrant.family (pointed_predicate_change old next parameter names predicates)) actual
    exact Sigma.ext site (stored.trans (displayedPoint entry))

/-- The opening after a declaration still reads the entire path
at the original opened prefix, with the exact displayed projection. -/
def displayedOpeningChange : Map (displayedPointed next later).based (displayedPointed old first).based :=
  (displayedPointedChange old next first later parameter names predicates ordinaryPoint displayedPoint).basedMap

theorem displayed_opening_change_parameter {d : Nat} (entry : (displayedPointed next later).Based d) :
    ((displayedOpeningChange old next first later parameter names predicates ordinaryPoint displayedPoint).apply entry).parameter =
      parameter.apply entry.parameter := rfl

theorem displayed_opening_change_path {d : Nat} (entry : (displayedPointed next later).Based d) :
    ((displayedOpeningChange old next first later parameter names predicates ordinaryPoint displayedPoint).apply entry).path =
      (displayedAmbientChange old next parameter names predicates).value.apply entry.path := rfl

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive
