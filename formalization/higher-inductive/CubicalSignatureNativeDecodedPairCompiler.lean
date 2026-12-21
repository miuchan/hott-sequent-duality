import CubicalSignatureNativeRawTapeCompiler

namespace NatCubical.Glue.Sections.SignatureNativeDecodedPairCompiler

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Head Represented Resolver Result Tape compile readHead)

universe u

noncomputable section
set_option maxHeartbeats 800000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {first second : RawTerm}
  (firstRead : Represented host site first)

private abbrev firstHead : Head host site (.decode first) := .represented firstRead

variable (secondRead : Represented host (firstHead firstRead).bound second)

private abbrev secondHead : Head host (firstHead firstRead).bound (.decode second) :=
  .represented secondRead

private inductive State {B : Context.{u}} {P Q : Prefix B}
    {before inside : Scope.{u}} (entry : Site P.paths before) (reached : Site Q.paths inside) :
    (R : Prefix B) → {atScope : Scope.{u}} → Site R.paths atScope → Type (u+3) where
  | initial : State entry reached P entry
  | next : State entry reached Q reached
  | terminal (R : Prefix B) {atScope : Scope.{u}} (site : Site R.paths atScope) : State entry reached R site

private def lookup {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
    {recorded : RawTerm} (read : Represented host site recorded) (source : RawTerm) :
    Option (Represented host site source) := by
  classical
  exact if exact : recorded = source then some (exact ▸ read) else none

private theorem lookup_exact {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
    {recorded : RawTerm} (read : Represented host site recorded) :
    lookup read recorded = some read := by
  simp [lookup]

private def advanceFirst {raw : RawType} (checked : Head host site raw) :
    State site (firstHead firstRead).bound checked.next checked.bound := by
  classical
  by_cases source : raw = .decode first
  · subst raw
    by_cases chosen : checked = firstHead firstRead
    · subst checked
      exact .next
    · exact .terminal checked.next checked.bound
  · exact .terminal checked.next checked.bound

private theorem advance_exact : advanceFirst firstRead (firstHead firstRead) = .next := by
  simp [advanceFirst]

/-- The ordinary tape driver recognizes two available checked
    interpreted reads. The second is visible only at the actual bound
    site obtained from the first declaration. -/
def resolver : Resolver B host where
  State {_ _} whereAt := State site (firstHead firstRead).bound _ whereAt
  queries _ := {
    positive := fun {_} _ {_ _} _ => none
    decoded := fun {_} _ {_ _} _ => none
    identity := fun {_} _ {_ _} _ => none }
  represented state name :=
    match state with
    | .initial => lookup firstRead name
    | .next => lookup secondRead name
    | .terminal _ _ => none
  codeLine _ _ _ := none
  advance state :=
    match state with
    | .initial => fun checked => advanceFirst firstRead checked
    | .next => fun checked => .terminal checked.next checked.bound
    | .terminal _ _ => fun checked => .terminal checked.next checked.bound

abbrev start : (resolver firstRead secondRead).State site := .initial

abbrev written (first second : RawTerm) : RawSignature := [.decode first, .decode second]

def tape : Tape host site (written first second) (secondHead firstRead secondRead).bound :=
  Tape.cons (firstHead firstRead) (Tape.cons (secondHead firstRead secondRead) (.nil (secondHead firstRead secondRead).bound))

/-- The one raw tape run reaches the exact continuation site, with
    both actual native declarations and the final resolver state. -/
def compiled : Result (resolver firstRead secondRead) site (written first second) where
  finalPrefix := (secondHead firstRead secondRead).next
  finalScope := _
  finalSite := (secondHead firstRead secondRead).bound
  tape := tape firstRead secondRead
  state := (tape firstRead secondRead).finalState (resolver firstRead secondRead) (start firstRead secondRead)

theorem compiles :
    compile (resolver firstRead secondRead) site (start firstRead secondRead) (written first second) =
      some (compiled firstRead secondRead) := by
  apply (tape firstRead secondRead).compile_replays
  refine ⟨?_, ?_⟩
  · simp [readHead, resolver, start, lookup_exact, firstHead]
  · change readHead (resolver firstRead secondRead) (advanceFirst firstRead (firstHead firstRead)) (.decode second) =
      some (secondHead firstRead secondRead) ∧ True
    rw [advance_exact]
    exact ⟨by simp [readHead, resolver, lookup_exact, secondHead], True.intro⟩

end
end NatCubical.Glue.Sections.SignatureNativeDecodedPairCompiler
