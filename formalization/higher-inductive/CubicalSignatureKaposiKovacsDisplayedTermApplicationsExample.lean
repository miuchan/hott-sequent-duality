import CubicalSignatureKaposiKovacsDisplayedTermApplicationsReplay
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTermApplications.Example

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureLargeApplication (Over externalArgument externalArgument_at)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsSyntax (ExternalTheory Host RawTerm Scope)
open SignatureKaposiKovacsDisplayedPositive (PositiveData)

noncomputable section

private abbrev Base : Context.{0} := russellUniverse.{0}

private def numerals (X : Context.{0}) : Fibrant.{1,0} X :=
  PresheafNat.fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def numeral (X : Context.{0}) (n : Nat) : Argument (numerals X) :=
  ⟨Term.named ⟨fun point => ⟨point, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private theorem numeral_pullback {X Y : Context.{0}} (map : Map Y X) :
    (numerals X).reindex map = numerals Y :=
  PresheafNat.fibrantNat.reindex_compose _ _

private def host : Host.{0} where
  external := {
    type := fun Γ _ => some (numerals Γ)
    term := fun Γ token => if token < 2 then some ⟨numerals Γ, numeral Γ (token + 7)⟩ else none }
  identity := {
    lookup := fun _ _ => none
    names := fun _ _ _ => False
    lookup_exact := by intros; simp
    converts := Eq
    decide := fun _ _ => Classical.propDecidable _
    sound := fun h => h }
  smallProduct := fun _ _ => none

private abbrev domain := numerals Base
private abbrev nextDomain := numerals domain.family.total
private abbrev inner := TypeForm.externalProduct nextDomain .universeType
private abbrev outer := TypeForm.externalProduct domain inner
private abbrev trivialBase := Map.identityMap Base
private abbrev output := Formed.universeFamily nextDomain.family.total

private def readBody : Map nextDomain.family.total output.family.total where
  apply point := ⟨point, point.1.1⟩
  natural _ _ := rfl

private def ordinaryFunction : Term Base outer.formed.total :=
  Term.named (DependentProduct.abstract (a := domain.family.projection)
    (b := (nextDomain.pi output).family.projection)
    (DependentProduct.abstract (a := nextDomain.family.projection) (b := output.family.projection)
      readBody (fun _ => rfl)) (fun _ => rfl))

private theorem ordinary_function_at : Over outer.formed.projection trivialBase ordinaryFunction :=
  fun _ => rfl

private def functionValue : Value Base :=
  .bound ⟨Base, outer, trivialBase⟩ ordinaryFunction ordinary_function_at

private def scope : Scope.{0} := ⟨Base, Base, trivialBase, [functionValue]⟩

private def firstArgument := externalArgument trivialBase domain (ExternalTheory.pullArgument trivialBase (numeral Base 7))

private theorem first_argument_at : Over domain.family.projection trivialBase firstArgument :=
  externalArgument_at trivialBase domain _

private def innerFunction : Term Base inner.formed.total :=
  SignatureLargeApplication.apply trivialBase inner.formed ordinaryFunction ordinary_function_at firstArgument first_argument_at

private theorem inner_function_at : Over inner.formed.projection firstArgument.name innerFunction :=
  SignatureLargeApplication.apply_at trivialBase inner.formed ordinaryFunction ordinary_function_at firstArgument first_argument_at

private theorem secondDomain : domain.reindex scope.parameters = nextDomain.reindex firstArgument.name :=
  (numeral_pullback scope.parameters).trans (numeral_pullback firstArgument.name).symm

private def secondChecked : Argument (nextDomain.reindex firstArgument.name) :=
  secondDomain ▸ ExternalTheory.pullArgument scope.parameters (numeral Base 8)

private def secondArgument := externalArgument firstArgument.name nextDomain secondChecked

private theorem second_argument_at : Over nextDomain.family.projection firstArgument.name secondArgument :=
  externalArgument_at firstArgument.name nextDomain _

private abbrev InnerResultSite :=
  ExternalFrame.Site (b := output.family.projection.pullbackProjection (PositiveData.ordinaryValue innerFunction))

private def markedNat (X : Context.{0}) : Fibrant.{1,1} X :=
  (PresheafNat.discreteMotive (fun _ => ULift.{1} Nat)).reindex ⟨fun _ => 0, fun _ _ => rfl⟩

private abbrev innerPredicate := markedNat InnerResultSite
private abbrev innerFrame := largeFrame innerFunction
private abbrev innerDisplay := (largeArgument innerFunction).pi (innerFrame.pulled innerPredicate)

private def markBody (n : Nat) : Map (largeArgument innerFunction).family.total (innerFrame.pulled innerPredicate).family.total :=
  ⟨fun point => ⟨point, ⟨Nat.add n point.2⟩⟩, fun _ _ => rfl⟩

private def mark (n : Nat) : Map Base innerDisplay.family.total :=
  DependentProduct.abstract (a := (largeArgument innerFunction).family.projection)
    (b := (innerFrame.pulled innerPredicate).family.projection) (markBody n) (fun _ => rfl)

private abbrev OuterResultSite :=
  ExternalFrame.Site (b := inner.formed.projection.pullbackProjection (PositiveData.ordinaryValue ordinaryFunction))

private def outerPrefix : Map OuterResultSite Base :=
  ⟨fun point => point.val.1.1, fun _ _ => rfl⟩

private def outerPredicate := innerDisplay.reindex outerPrefix

private abbrev outerFrame := largeFrame ordinaryFunction

private theorem secondHEq {X : Type 1} {Fiber : X → Type 1} {first next : Sigma Fiber} (equal : first = next) :
    HEq first.2 next.2 := by
  cases equal
  rfl

private def markedOuterBody : Map (largeArgument ordinaryFunction).family.total (outerFrame.pulled outerPredicate).family.total where
  apply point := ⟨point, (mark (Nat.mul 10 point.2) |>.apply point.1).2⟩
  natural point sub := Sigma.ext rfl (by
    let marking := (mark (Nat.mul 10 point.2) |>.apply point.1).2
    refine ((outerPredicate.family.reindex_restrict_heq outerFrame.site (parameter := point) marking sub).trans
      (innerDisplay.family.reindex_restrict_heq outerPrefix
        (parameter := outerFrame.site.apply point) marking sub)).trans ?_
    exact secondHEq ((mark (Nat.mul 10 point.2)).natural point.1 sub))

private def markedOuter :
    Witness (DependentProduct.displayed (largeArgument ordinaryFunction).family.projection
      (outerFrame.pulled outerPredicate).family.projection).projection trivialBase :=
  ⟨DependentProduct.abstract markedOuterBody (fun _ => rfl), rfl⟩

private def outerReplay :=
  Replay.external (host := host) (scope := scope) (over := trivialBase) (token := 0) (body := inner)
    ordinary_function_at outerPredicate (numeral Base 7) rfl rfl (.lookup (index := 0) rfl markedOuter)

private def selectedInner : Map (outerFrame.pulled outerPredicate).family.total innerDisplay.family.total :=
  (outerPredicate.family.reindexFamilyMap outerFrame.site).value.thenMap
    (innerDisplay.family.reindexFamilyMap outerPrefix).value

private def seeParameter : Map inner.formed.total Base :=
  inner.formed.projection.thenMap domain.family.projection

private theorem outer_selected_prefix :
    selectedInner.thenMap innerDisplay.family.projection =
      (largeResult ordinaryFunction outerPredicate).thenMap seeParameter := by
  apply Map.equal_of_apply_eq
  intro d point
  have result := congrArg (fun map => map.apply point.1) (PositiveData.underlyingApplication_at ordinaryFunction)
  exact (congrArg domain.family.projection.apply result).symm

private theorem actually_parameter :
    (trivialBase.thenMap innerFunction.name).thenMap seeParameter = trivialBase := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((congrArg domain.family.projection.apply (inner_function_at point))).trans (first_argument_at point)

private def nextReplay :=
  let observed := outerReplay.observe seeParameter actually_parameter
  observed.transport selectedInner outer_selected_prefix

def source : RawTerm := .externalApply (.externalApply (.variable 0) 0) 1

/-- The second application consumes the first application's derived
displayed function. The only source witness is the bound function. -/
def nestedReplay :=
  Replay.external (host := host) (scope := scope) (over := trivialBase) (token := 1)
    (body := TypeForm.universeType) inner_function_at innerPredicate (numeral Base 8) rfl secondDomain nextReplay

theorem nested_accepted :
    RawTerm.elaborate host scope source =
      some (Value.applyAt firstArgument.name .universeType innerFunction inner_function_at secondArgument second_argument_at) :=
  nestedReplay.accepted

theorem nested_substitution {Q : Context.{0}} (change : Map Q Base) :
    (nestedReplay.substitute change).witness.name = change.thenMap nestedReplay.witness.name :=
  nestedReplay.substitute_witness change

private theorem argument_cast_fibre {X : Context.{0}} {old next : Fibrant.{1,0} X}
    (same : old = next) (argument : Argument old) {d : Nat} (point : X.At d) :
    HEq ((((same ▸ argument) : Argument next).term.name.apply point).2) ((argument.term.name.apply point).2) := by
  cases same
  rfl

private theorem second_exact {d : Nat} (point : Base.At d) : (secondArgument.name.apply point).2 = (8 : Nat) :=
  (eq_of_heq (argument_cast_fibre secondDomain (ExternalTheory.pullArgument scope.parameters (numeral Base 8)) point)).trans rfl

theorem nested_mark {d : Nat} (point : Base.At d) :
    (nestedReplay.witness.name.apply point).2.down = 78 := by
  change Nat.add 70 (secondArgument.name.apply point).2 = 78
  exact congrArg (Nat.add 70) (second_exact point)

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTermApplications.Example
