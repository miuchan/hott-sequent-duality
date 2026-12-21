import CubicalSignatureNativeRawTapeCompiler

namespace NatCubical.Glue.Sections.SignatureNativeTapeContinuation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Tape Resolver Result compile compile_exact compile_after_head)

universe u

noncomputable section

variable {B : Context.{u}} {host : Host.{u}} {P Q : Prefix B}
  {scope endScope : Scope.{u}} {site : Site P.paths scope} {finish : Site Q.paths endScope}
  (resolver : Resolver B host)

private theorem resume {written : RawSignature} (tape : Tape host site written finish)
    (state : resolver.State site) (ready : tape.Fits resolver state) (suffix : RawSignature) :
    compile resolver site state (written ++ suffix) =
      (compile resolver finish (tape.finalState resolver state) suffix).map
        (fun tail => ⟨tail.finalPrefix, tail.finalScope, tail.finalSite, tape.append tail.tape, tail.state⟩) := by
  induction tape with
  | nil site =>
    change compile resolver site state suffix =
      (compile resolver site state suffix).map fun tail =>
        ⟨tail.finalPrefix, tail.finalScope, tail.finalSite, tail.tape, tail.state⟩
    cases compile resolver site state suffix <;> rfl
  | cons head rest ih =>
    simp only [List.cons_append]
    rw [compile_after_head resolver state ready.1,
      ih (resolver.advance state head) ready.2, Option.map_map]
    rfl

/-- Continuing at the exact prefix returned by the ordinary compiler
    recovers the entire original compilation, including rejection of the
    written suffix at that reached state. -/
theorem compile_suffix {written : RawSignature} (state : resolver.State site)
    {reached : Result resolver site written} (accepted : compile resolver site state written = some reached)
    (suffix : RawSignature) :
    compile resolver site state (written ++ suffix) =
      (compile resolver reached.finalSite reached.state suffix).map fun tail =>
        ⟨tail.finalPrefix, tail.finalScope, tail.finalSite, reached.tape.append tail.tape, tail.state⟩ := by
  obtain ⟨ready, stateAt⟩ := (compile_exact resolver state reached).mp accepted
  rw [← stateAt]
  exact resume resolver reached.tape state ready suffix

end
end NatCubical.Glue.Sections.SignatureNativeTapeContinuation
