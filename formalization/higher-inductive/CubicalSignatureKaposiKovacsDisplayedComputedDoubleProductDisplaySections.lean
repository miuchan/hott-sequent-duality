import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductDisplayGeometry

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term SectionAt MemberAt)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureKaposiKovacsDisplayedInfinitaryCodes
  (abstractWitness abstractWitness_apply bodyCode bodyPredicateCode bodyPredicate display displayedCode evaluation)
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement)

noncomputable section

/-- Instantiate the already available section of an abstract predicate
    at the actual selected original member. -/
def sectionAtAbstract {X Q : Context.{0}}
    (original : Map X russellUniverse.{0})
    (predicate : Map (Russell.decodeFibrant original).family.total russellUniverse.{0})
    (sectionValue : MemberAt predicate)
    (parameter : Map Q X) (member : Map Q Russell.decoded.{0}.total)
    (fits : member.thenMap Russell.decoded.projection = parameter.thenMap original) :
    MemberAt ((abstractWitness original predicate).apply parameter member fits) := by
  let lift := Russell.decoded.reindexLift original
  let located := liftMap lift parameter member (fun point => congrArg (fun map => map.apply point) fits)
  have selectedAt : located.thenMap (Russell.decodeFibrant original).family.projection = parameter :=
    Map.equal_of_apply_eq fun point => lift.lift_parameter (parameter.apply point) (member.apply point)
      (congrArg (fun map => map.apply point) fits)
  have reads : located.thenMap (Russell.decoded.reindexFamilyMap original).value = member :=
    Map.equal_of_apply_eq fun point => lift.lift_value (parameter.apply point) (member.apply point)
      (congrArg (fun map => map.apply point) fits)
  let witness := abstractWitness original predicate
  have chosen := abstractWitness_apply original predicate parameter located selectedAt
  have aligned := predicate_agreement witness witness parameter parameter member
    (located.thenMap (Russell.decoded.reindexFamilyMap original).value)
    rfl reads.symm fits (congrArg (fun map => map.thenMap original) selectedAt)
  let displayedSection := SignatureLexical.member located predicate (located.thenMap sectionValue.term.name)
    (fun point => sectionValue.atParameter (located.apply point))
  exact (aligned.trans chosen).symm ▸ displayedSection

private def bodySectionAtAbstract {scope : Scope.{0}} {P : Context.{0}}
    (over : Map P scope.total) (domain : Fibrant.{1,0} scope.base)
    (body : Term (scope.underExternal domain).total russellUniverse.{0})
    (predicate : Map (Russell.decodeFibrant (bodyCode over domain body)).family.total russellUniverse.{0})
    (member : MemberAt predicate) :
    SectionAt (bodyPredicate over domain body (abstractWitness (bodyCode over domain body) predicate)) :=
  sectionAtAbstract (bodyCode over domain body) predicate member _ _ _

abbrev outerDisplayBody := bodyPredicate (scope := shownScope) shownErase external checkedLeaf.code checkedLeaf.witness

def outerDisplayBodyMember : SectionAt outerDisplayBody :=
  bodySectionAtAbstract (scope := shownScope) shownErase external checkedLeaf.code innerDisplayLabel innerDisplayMember

abbrev displayFamily := display (scope := shownScope) shownErase external checkedLeaf.code checkedLeaf.witness
abbrev displayLabel := displayedCode (scope := shownScope) shownErase external checkedLeaf.code checkedLeaf.witness

def fullDisplayMember : MemberAt displayLabel :=
  showProduct (scope := shownScope) shownErase external checkedLeaf.code checkedLeaf.witness outerDisplayBodyMember
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
