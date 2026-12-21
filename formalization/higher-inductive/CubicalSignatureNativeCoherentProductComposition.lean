import CubicalSignatureNativeCoherentProduct

namespace NatCubical.Glue.Sections.SignatureNativeCoherentProductComposition

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsDecodedFields (Decoded)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureAlgebraMapCubes (At Parameters constant thenMap)
open SignatureDecodedFieldCubes (keepTime)
open SignatureNativeCoherentProduct (Total domainAt bodyAt DependentMap Preserves opened transportedArgument probe restrictBody)

universe u

noncomputable section

/-- An image at a generalized time is paired with exactly the time
which was used to produce it. -/
def carryTime {S T : Context.{u}} {rank : Nat} (value : Map (Parameters S rank) T) :
    Map (Parameters S rank) (Parameters T rank) where
  apply point := (value.apply point, point.2)
  natural point sub := Prod.ext (value.natural point sub) rfl

/-- Carry the actual intermediate dependent value and its time through
the original middle projection. -/
def carryFamily {S T A B : Context.{u}} {rank : Nat}
    {first : Map S A} {next : Map T B} {argument : Map (Parameters A rank) B}
    (body : FamilyMap (keepTime first rank) next argument) :
    FamilyMap (keepTime first rank) (keepTime next rank) (carryTime argument) :=
  ⟨carryTime body.value, fun point => Prod.ext (body.over point) rfl⟩

section Three

variable {A B C X Y Z Ω : Context.{u}} {rank : Nat}
  {firstDomain : Term A russellUniverse.{u}} {middleDomain : Term B russellUniverse.{u}} {lastDomain : Term C russellUniverse.{u}}
  {firstBody : Term (Decoded firstDomain).total russellUniverse.{u}}
  {middleBody : Term (Decoded middleDomain).total russellUniverse.{u}}
  {lastBody : Term (Decoded lastDomain).total russellUniverse.{u}}
  {p : Map X A} {q : Map Y B} {r : Map Z C} {change : Map X Y} {after : Map Y Z}

set_option hygiene false in
local notation "FirstDomain" => domainAt firstDomain p
set_option hygiene false in
local notation "MiddleDomain" => domainAt middleDomain q
set_option hygiene false in
local notation "LastDomain" => domainAt lastDomain r
set_option hygiene false in
local notation "FirstBody" => bodyAt firstDomain firstBody p
set_option hygiene false in
local notation "MiddleBody" => bodyAt middleDomain middleBody q

variable (firstArguments : At (source := FirstDomain) (target := MiddleDomain) change rank)
  (nextArguments : At (source := MiddleDomain) (target := LastDomain) after rank)
  (firstMap : DependentMap (sourceBody := firstBody) (targetBody := middleBody) firstArguments)
  (nextMap : DependentMap (sourceBody := middleBody) (targetBody := lastBody) nextArguments)

/-- The dependent comparison uses the same time for the two cut
arguments and for composition of the corresponding body fibres. -/
def thenBody : DependentMap (sourceBody := firstBody) (targetBody := lastBody) (thenMap firstArguments nextArguments) :=
  (carryFamily firstMap).thenFamily nextMap

theorem thenBody_value {degree : Nat} (point : (Parameters (Total (FirstBody)) rank).At degree) :
    (thenBody firstArguments nextArguments firstMap nextMap).value.apply point =
      nextMap.value.apply (firstMap.value.apply point, point.2) := rfl

theorem thenBody_restrict {degree : Nat} (sub : CubeSub rank degree) :
    restrictBody (thenMap firstArguments nextArguments) (thenBody firstArguments nextArguments firstMap nextMap) sub =
      thenBody (SignatureAlgebraMapCubes.restrict firstArguments sub) (SignatureAlgebraMapCubes.restrict nextArguments sub)
        (restrictBody firstArguments firstMap sub) (restrictBody nextArguments nextMap sub) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  rfl

variable (first : Graph (.inductiveProduct firstDomain (.decoded firstBody)) p)
  (middle : Graph (.inductiveProduct middleDomain (.decoded middleBody)) q)
  (last : Graph (.inductiveProduct lastDomain (.decoded lastBody)) r)

/-- Compose the pointwise preservation laws at the very same inserted
middle function, with all exterior parameters present. -/
theorem preserves_then
    (one : Preserves firstArguments firstMap first middle) (two : Preserves nextArguments nextMap middle last) :
    Preserves (thenMap firstArguments nextArguments) (thenBody firstArguments nextArguments firstMap nextMap) first last := by
  apply Map.equal_of_apply_eq
  intro degree point
  let touched : (Parameters (Total (MiddleDomain)) rank).At degree :=
    (firstArguments.value.apply point, point.2)
  have firstCompares := congrArg (fun value => value.apply point) one
  have nextCompares := congrArg (fun value => value.apply touched) two
  exact (congrArg (fun value : (Total (MiddleBody)).At degree => nextMap.value.apply (value, point.2))
    firstCompares).trans nextCompares

/-- Reuse the very same generalized exterior name when transporting
an argument across the two native functions. -/
theorem transportedArgument_then (argument : Map Ω (Total (FirstDomain))) (time : Map Ω (representable rank)) :
    transportedArgument (thenMap firstArguments nextArguments) argument time =
      transportedArgument nextArguments (transportedArgument firstArguments argument time) time :=
  Map.equal_of_apply_eq fun _ => rfl

/-- In actual successive reads the two clock maps agree after
substituting the source chart into the middle chart. -/
theorem transportedArgument_then_named
    (source : Map X (Total (FirstDomain))) (middle : Map Y (Total (MiddleDomain))) (target : Map Z (Total (LastDomain)))
    (time : Map X (representable rank)) (middleTime : Map Y (representable rank))
    (sameTime : time = change.thenMap middleTime)
    (one : transportedArgument firstArguments source time = change.thenMap middle)
    (two : transportedArgument nextArguments middle middleTime = after.thenMap target) :
    transportedArgument (thenMap firstArguments nextArguments) source time = (change.thenMap after).thenMap target := by
  calc
    _ = transportedArgument nextArguments (transportedArgument firstArguments source time) time :=
      transportedArgument_then firstArguments nextArguments source time
    _ = transportedArgument nextArguments (change.thenMap middle) (change.thenMap middleTime) := by
      rw [← sameTime, one]
    _ = change.thenMap (transportedArgument nextArguments middle middleTime) :=
      Map.equal_of_apply_eq fun _ => rfl
    _ = _ := congrArg change.thenMap two

end Three

section Identities

variable {A X : Context.{u}} {rank : Nat}
  {domain : Term A russellUniverse.{u}} {body : Term (Decoded domain).total russellUniverse.{u}}
  {parameter : Map X A}

def identityArguments (domain : Term A russellUniverse.{u}) (parameter : Map X A) (rank : Nat) :
    At (source := domainAt domain parameter) (target := domainAt domain parameter) (Map.identityMap X) rank :=
  constant (FamilyMap.identityFamily (domainAt domain parameter).over)

def identityBody (domain : Term A russellUniverse.{u}) (body : Term (Decoded domain).total russellUniverse.{u})
    (parameter : Map X A) (rank : Nat) :
    DependentMap (sourceBody := body) (targetBody := body) (identityArguments domain parameter rank) :=
  ⟨SignatureAlgebraMapCubes.forget (Total (bodyAt domain body parameter)) rank, fun _ => rfl⟩

theorem preserves_identity (function : Graph (.inductiveProduct domain (.decoded body)) parameter) :
    Preserves (identityArguments domain parameter rank) (identityBody domain body parameter rank) function function :=
  Map.equal_of_apply_eq fun _ => rfl

variable {B Y : Context.{u}} {nextDomain : Term B russellUniverse.{u}}
  {nextBody : Term (Decoded nextDomain).total russellUniverse.{u}}
  {nextParameter : Map Y B} {change : Map X Y}
  (arguments : At (source := domainAt domain parameter) (target := domainAt nextDomain nextParameter) change rank)
  (bodyMap : DependentMap (sourceBody := body) (targetBody := nextBody) arguments)

theorem thenBody_identity_left :
    (thenBody (identityArguments domain parameter rank) arguments (identityBody domain body parameter rank) bodyMap).value =
      bodyMap.value :=
  Map.equal_of_apply_eq fun _ => rfl

theorem thenBody_identity_right :
    (thenBody arguments (identityArguments nextDomain nextParameter rank) bodyMap
      (identityBody nextDomain nextBody nextParameter rank)).value = bodyMap.value :=
  Map.equal_of_apply_eq fun _ => rfl

end Identities

section NativeReads

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsTerminalSpines (Cursor PositiveInput)
open SignatureNativeCoherentProduct (originalGraph positivePair_preserves positiveCut_projection)

variable {A B C : Context.{u}} {rank : Nat} {firstHost middleHost lastHost : Host.{u}}
  {firstScope middleScope lastScope : Scope.{u}}
  {firstHead middleHead lastHead firstWord middleWord lastWord : RawTerm}
  {firstDomain : Term A russellUniverse.{u}} {middleDomain : Term B russellUniverse.{u}} {lastDomain : Term C russellUniverse.{u}}
  {firstBody : Term (Decoded firstDomain).total russellUniverse.{u}}
  {middleBody : Term (Decoded middleDomain).total russellUniverse.{u}}
  {lastBody : Term (Decoded lastDomain).total russellUniverse.{u}}
  {firstCursor : Cursor firstHost firstScope (.inductiveProduct firstDomain (.decoded firstBody)) firstHead}
  {middleCursor : Cursor middleHost middleScope (.inductiveProduct middleDomain (.decoded middleBody)) middleHead}
  {lastCursor : Cursor lastHost lastScope (.inductiveProduct lastDomain (.decoded lastBody)) lastHead}
  {change : Map firstScope.total middleScope.total} {after : Map middleScope.total lastScope.total}

variable (firstArguments : At (source := domainAt firstDomain firstCursor.sectionValue.parameter)
    (target := domainAt middleDomain middleCursor.sectionValue.parameter) change rank)
  (nextArguments : At (source := domainAt middleDomain middleCursor.sectionValue.parameter)
    (target := domainAt lastDomain lastCursor.sectionValue.parameter) after rank)
  (firstMap : DependentMap (sourceBody := firstBody) (targetBody := middleBody) firstArguments)
  (nextMap : DependentMap (sourceBody := middleBody) (targetBody := lastBody) nextArguments)
  (left : PositiveInput firstCursor firstWord) (mid : PositiveInput middleCursor middleWord)
  (right : PositiveInput lastCursor lastWord)
  (time : Map firstScope.total (representable rank)) (middleTime : Map middleScope.total (representable rank))

/-- Compare the original reductions on both legs of a composite. Each
leg uses the same independently checked middle cut, and the outer
comparison reuses its exterior time. -/
theorem positiveTriple_preserves
    (one : Preserves firstArguments firstMap (originalGraph firstCursor) (originalGraph middleCursor))
    (two : Preserves nextArguments nextMap (originalGraph middleCursor) (originalGraph lastCursor))
    (sameTime : time = change.thenMap middleTime)
    (before : transportedArgument firstArguments left.checked.term.name time = change.thenMap mid.checked.term.name)
    (next : transportedArgument nextArguments mid.checked.term.name middleTime = after.thenMap right.checked.term.name) :
    let source := left.checked.term.name.thenMap (opened (originalGraph firstCursor)).value
    let shared := mid.checked.term.name.thenMap (opened (originalGraph middleCursor)).value
    let target := right.checked.term.name.thenMap (opened (originalGraph lastCursor)).value
    (probe source time).thenMap (thenBody firstArguments nextArguments firstMap nextMap).value =
      (change.thenMap after).thenMap target ∧
    (probe source time).thenMap firstMap.value = change.thenMap shared ∧
    (probe shared middleTime).thenMap nextMap.value = after.thenMap target ∧
    shared.thenMap (SignatureLexical.decodedMap
      (SignatureNativeCoherentProduct.nativeArgument middleDomain middleCursor.sectionValue.parameter).value middleBody.name).value =
      mid.result.term.name ∧
    RawTerm.elaborate firstHost firstScope (.positiveApply firstHead firstWord) = some left.result.value ∧
    RawTerm.elaborate middleHost middleScope (.positiveApply middleHead middleWord) = some mid.result.value ∧
    RawTerm.elaborate lastHost lastScope (.positiveApply lastHead lastWord) = some right.result.value := by
  have combined := transportedArgument_then_named firstArguments nextArguments left.checked.term.name
    mid.checked.term.name right.checked.term.name time middleTime sameTime before next
  have preserves := preserves_then firstArguments nextArguments firstMap nextMap
    (originalGraph firstCursor) (originalGraph middleCursor) (originalGraph lastCursor) one two
  refine ⟨?_, ?_, ?_, positiveCut_projection mid, left.next.read, mid.next.read, right.next.read⟩
  · exact (positivePair_preserves (thenMap firstArguments nextArguments)
      (thenBody firstArguments nextArguments firstMap nextMap) left right time preserves combined).1
  · exact (positivePair_preserves firstArguments firstMap left mid time one before).1
  · exact (positivePair_preserves nextArguments nextMap mid right middleTime two next).1

end NativeReads

end
end NatCubical.Glue.Sections.SignatureNativeCoherentProductComposition
