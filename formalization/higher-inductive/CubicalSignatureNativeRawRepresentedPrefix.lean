import CubicalSignatureNativeRawTapeAppend

namespace NatCubical.Glue.Sections.SignatureNativeRawRepresentedPrefix

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Head Represented Resolver Result readHead compile)

universe u

noncomputable section

variable {B : Context.{u}} {host : Host.{u}} (native : Resolver B host)

/-- At a reached site use either the ordinary native state or an exact
    interpreted decoded head followed by the state at its own bound site. -/
inductive State : ∀ {P : Prefix B} {scope : Scope.{u}}, Site P.paths scope → Type (u+3) where
  | regular {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} :
      native.State site → State site
  | expect {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {wanted : RawTerm}
      (state : native.State site) (read : Represented host site wanted) :
      State (Head.represented read).bound → State site

variable {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}

private def State.current : State native site → native.State site
  | .regular state => state
  | .expect state _ _ => state

private def readRepresented (state : State native site) (written : RawTerm) :
    Option (Represented host site written) := by
  classical
  cases state with
  | regular ordinary => exact native.represented ordinary written
  | @expect _ _ _ wanted ordinary read _ =>
    exact if same : wanted = written then some (same ▸ read) else native.represented ordinary written

private def advance (state : State native site) {written : RawType} (head : Head host site written) :
    State native head.bound := by
  classical
  cases state with
  | regular ordinary => exact .regular (native.advance ordinary head)
  | @expect _ _ _ wanted ordinary read continuing =>
    by_cases expected : written = .decode wanted
    · subst written
      by_cases same : head = .represented read
      · subst head
        exact continuing
      · exact .regular (native.advance ordinary head)
    · exact .regular (native.advance ordinary head)

/-- The wrapper dispatches scheduled decoded heads by their raw names
    at their reached sites. When the schedule is exhausted, every
    query and every subsequent transition uses the ordinary resolver. -/
def resolver : Resolver B host where
  State := State native
  queries state := native.queries (state.current native)
  represented := readRepresented native
  codeLine state := native.codeLine (state.current native)
  resolvedEndpoint state := native.resolvedEndpoint (state.current native)
  namedLine state := native.namedLine (state.current native)
  resolvedLine state := native.resolvedLine (state.current native)
  productFallback state := native.productFallback (state.current native)
  advance state head := advance native state head

theorem regular_reads (state : native.State site) (written : RawType) :
    readHead (resolver native) (.regular state) written = readHead native state written := by
  cases written <;> rfl

theorem expect_reads (state : native.State site) {wanted : RawTerm} (read : Represented host site wanted)
    (continuing : State native (Head.represented read).bound) :
    readHead (resolver native) (.expect state read continuing) (.decode wanted) = some (.represented read) := by
  simp [readHead, resolver, readRepresented]

theorem expect_advance (state : native.State site) {wanted : RawTerm} (read : Represented host site wanted)
    (continuing : State native (Head.represented read).bound) :
    (resolver native).advance (.expect state read continuing) (.represented read) = continuing := by
  simp [resolver, advance]

def regularResult {written : RawSignature} (result : Result native site written) :
    Result (resolver native) site written :=
  ⟨result.finalPrefix, result.finalScope, result.finalSite, result.tape, .regular result.state⟩

/-- A regular state runs any original suffix through the literal
    native compiler, with equality of its installed tape and final state. -/
theorem compile_regular (written : RawSignature) :
    ∀ {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope) (state : native.State site),
      compile (resolver native) site (.regular state) written =
        (compile native site state written).map (regularResult native) := by
  induction written with
  | nil => intros; rfl
  | cons written rest ih =>
    intro P scope site state
    simp only [compile, regular_reads]
    cases found : readHead native state written with
    | none => rfl
    | some head =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      change ((compile (resolver native) head.bound (.regular (native.advance state head)) rest).bind _) =
        ((compile native head.bound (native.advance state head) rest).bind _).map (regularResult native)
      rw [ih head.bound (native.advance state head)]
      cases compile native head.bound (native.advance state head) rest <;> rfl

def addHead {written : RawType} (head : Head host site written) {rest : RawSignature}
    (later : Result (resolver native) head.bound rest) : Result (resolver native) site (written :: rest) :=
  ⟨later.finalPrefix, later.finalScope, later.finalSite, .cons head later.tape, later.state⟩

theorem compile_expect (state : native.State site) {wanted : RawTerm} (read : Represented host site wanted)
    (continuing : State native (Head.represented read).bound) (rest : RawSignature) :
    compile (resolver native) site (.expect state read continuing) (.decode wanted :: rest) =
      (compile (resolver native) (Head.represented read).bound continuing rest).map
        (addHead native (.represented read)) := by
  simp only [compile, expect_reads, Option.bind_eq_bind, Option.bind_some, expect_advance]
  cases compile (resolver native) (Head.represented read).bound continuing rest <;> rfl

theorem compile_pair (state : native.State site) {first next : RawTerm}
    (one : Represented host site first) (two : Represented host (Head.represented one).bound next)
    (rest : RawSignature) :
    compile (resolver native) site
        (.expect state one (.expect (native.advance state (.represented one)) two
          (.regular (native.advance (native.advance state (.represented one)) (.represented two)))))
        (.decode first :: .decode next :: rest) =
      (compile native (Head.represented two).bound
        (native.advance (native.advance state (.represented one)) (.represented two)) rest).map
        (fun tail => addHead native (.represented one) (addHead native (.represented two) (regularResult native tail))) := by
  simp only [compile_expect, compile_regular, Option.map_map, Function.comp_def]

end
end NatCubical.Glue.Sections.SignatureNativeRawRepresentedPrefix
