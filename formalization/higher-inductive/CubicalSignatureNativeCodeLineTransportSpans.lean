import CubicalSignatureNativeLinePathSpans
import CubicalSignatureNativeCodeLinePullbacks

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineTransportSpans

open BoundSides (CubeSub Dimension)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Arrow Model Marked)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap nameLine readLine lineCode lineFamily lineFamily_endpoint)
open SignatureNativeLinePathSpans (projection trajectory atEnd_value nameMap_trajectory)
open SignatureKaposiKovacsTerminalFields (equivalence equivalence_transports)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint)

universe u

noncomputable section

variable {B : Context.{u}}

/-- The entire original signed interval over each exterior cube. -/
def clock (B : Context.{u}) : NaturalTypeLine B (Cylinder B) :=
  let names := readLine (Map.identityMap (Cylinder B))
  ⟨names.value, names.natural⟩

theorem clock_endpoint (B : Context.{u}) (side : Bool) : (clock B).endMap side = endpointMap B side :=
  Map.equal_of_apply_eq fun parameter => (readLine (Map.identityMap (Cylinder B))).end_at parameter side

variable (line : NamedLine B russellUniverse.{u})

theorem clock_code {d : Nat} (parameter : B.At d) :
    (lineCode line).apply ((clock B).line parameter) = line.value parameter := by
  change russellUniverse.restrict (line.value (B.restrict parameter CubeSub.weaken))
    (substituteNewest (.literal 0 true : Dimension (d+1))) = _
  rw [← line.natural parameter CubeSub.weaken, russellUniverse.compose,
    substituteNewest_lift_weaken, russellUniverse.identity]

abbrev span := SignatureNativeLinePathSpans.model (clock B) (lineFamily line)

theorem endpoint_family (side : Bool) :
    (clock B).endType (lineFamily line) side = Russell.decodeFibrant (line.endpoint side) :=
  (congrArg (lineFamily line).reindex (clock_endpoint B side)).trans (lineFamily_endpoint line side)

private abbrev endInclude (side : Bool) := Russell.decoded.reindexFamilyMap (line.endpoint side)

private abbrev lower := Russell.decodeFibrant (line.endpoint false)

private abbrev wholeInclude := Russell.decoded.reindexFamilyMap (lineCode line)

private theorem capAt {d : Nat} (member : (lower line).family.total.At d) :
    Russell.decoded.projection.apply ((endInclude line false).value.apply member) =
      russellUniverse.restrict (line.value member.1) (CubeSub.close false) :=
  ((endInclude line false).over member).trans (line.end_at member.1 false).symm

private theorem fill_congr {d : Nat} {sourceCode targetCode : russellUniverse.{u}.At (d+1)}
    {cap next : Russell.decoded.{u}.total.At d} (lineEq : sourceCode = targetCode) (capEq : cap = next)
    (atCap : cap.1 = russellUniverse.restrict sourceCode (CubeSub.close false))
    (atNext : next.1 = russellUniverse.restrict targetCode (CubeSub.close false)) :
    Russell.decodedKan.lineForwardFill sourceCode cap atCap = Russell.decodedKan.lineForwardFill targetCode next atNext := by
  cases lineEq
  cases capEq
  rfl

def chosenRussell : Map (lower line).family.total (paths Russell.decoded.total) where
  apply member := Russell.decodedKan.lineForwardFill (line.value member.1)
    ((endInclude line false).value.apply member) (capAt line member)
  natural member sub := by
    let cap := (endInclude line false).value.apply member
    let changed := (lower line).family.total.restrict member sub
    have nextAt : Russell.decoded.projection.apply (Russell.decoded.total.restrict cap sub) =
        russellUniverse.restrict (russellUniverse.restrict (line.value member.1) sub.lift) (CubeSub.close false) :=
      ((Russell.decoded.projection.natural cap sub).symm.trans
        (congrArg (fun point => russellUniverse.restrict point sub) (capAt line member))).trans
        (Box.end_restrict (line.value member.1) sub false)
    exact (Russell.decodedKan.lineForwardFill_natural (line.value member.1) cap (capAt line member) sub nextAt).trans
      (fill_congr (line.natural member.1 sub) ((endInclude line false).value.natural member sub)
        nextAt (capAt line changed))

private theorem chosenRussell_over {d : Nat} (member : (lower line).family.total.At d) :
    Russell.decoded.projection.apply ((chosenRussell line).apply member) =
      (lineCode line).apply ((clock B).line member.1) :=
  (Russell.decodedKan.lineForwardFill_at _ _ _).trans (clock_code line member.1).symm

def chosenWhole : Map (lower line).family.total (paths (lineFamily line).family.total) where
  apply member := (Russell.decoded.reindexLift (lineCode line)).lift ((clock B).line member.1)
    ((chosenRussell line).apply member) (chosenRussell_over line member)
  natural member sub := by
    let lift := Russell.decoded.reindexLift (lineCode line)
    let changed := (lower line).family.total.restrict member sub
    let value := lift.lift ((clock B).line member.1) ((chosenRussell line).apply member) (chosenRussell_over line member)
    apply lift.ext
    · exact (clock B).natural member.1 sub
    · exact (((wholeInclude line).value.natural value sub.lift).symm.trans
        (congrArg (fun cube => Russell.decoded.total.restrict cube sub.lift) (lift.lift_value _ _ _))).trans
        (((chosenRussell line).natural member sub).trans (lift.lift_value ((clock B).line changed.1) _ _).symm)

/-- Use the original Russell chosen forward filler as a section of the whole decoded path span. -/
def chosenSection : Arrow (lower line) (span line) :=
  ⟨(SignatureNativeLinePathSpans.nameMap (clock B) (lineFamily line) (lower line).family.projection
    (chosenWhole line) (fun _ => rfl)).value,
    fun _ => rfl⟩

theorem chosenSection_reads {d : Nat} (member : (lower line).family.total.At d) :
    (wholeInclude line).value.apply
      ((trajectory (clock B) (lineFamily line)).apply ((chosenSection line).value.apply member)) =
      (chosenRussell line).apply member :=
  (congrArg (wholeInclude line).value.apply
    (nameMap_trajectory (clock B) (lineFamily line) (lower line).family.projection (chosenWhole line) (fun _ => rfl) member)).trans
    ((Russell.decoded.reindexLift (lineCode line)).lift_value _ _ (chosenRussell_over line member))

def includeEndpoint (side : Bool) :
    Map ((clock B).endType (lineFamily line) side).family.total Russell.decoded.total :=
  ((clock B).endInclude (lineFamily line) side).value.thenMap (wholeInclude line).value

theorem section_lower {d : Nat} (member : (lower line).family.total.At d) :
    (includeEndpoint line false).apply (((chosenSection line).thenFamily
      (projection (clock B) (lineFamily line) false)).value.apply member) =
      (endInclude line false).value.apply member := by
  let point := (chosenSection line).value.apply member
  let named := (trajectory (clock B) (lineFamily line)).apply point
  refine (congrArg (wholeInclude line).value.apply (atEnd_value (clock B) (lineFamily line) false point)).trans ?_
  exact ((wholeInclude line).value.natural named (CubeSub.close false)).symm.trans
    ((congrArg (fun value => Russell.decoded.total.restrict value (CubeSub.close false))
      (chosenSection_reads line member)).trans (Russell.decodedKan.lineForwardFill_lower _ _ _))

theorem section_upper {d : Nat} (member : (lower line).family.total.At d) :
    (includeEndpoint line true).apply (((chosenSection line).thenFamily
      (projection (clock B) (lineFamily line) true)).value.apply member) =
      (endInclude line true).value.apply ((equivalence line).forward.value.apply member) := by
  let point := (chosenSection line).value.apply member
  let named := (trajectory (clock B) (lineFamily line)).apply point
  refine (congrArg (wholeInclude line).value.apply (atEnd_value (clock B) (lineFamily line) true point)).trans ?_
  exact ((wholeInclude line).value.natural named (CubeSub.close true)).symm.trans
    ((congrArg (fun value => Russell.decoded.total.restrict value (CubeSub.close true))
      (chosenSection_reads line member)).trans
      ((Russell.decodedKan.lineForwardFill_upper _ _ _).trans (equivalence_transports line member).symm))

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineTransportSpans
