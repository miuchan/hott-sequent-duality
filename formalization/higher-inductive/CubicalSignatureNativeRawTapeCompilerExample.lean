import CubicalSignatureNativeCodeSlotResolver

namespace NatCubical.Glue.Sections.SignatureNativeRawTapeCompilerExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawCodeFrontend (CodeSlots)
open SignatureNativeCodeSlotResolver (Choices resolver intrinsic intrinsicLine)
open SignatureNativeRawTapeCompiler (Tape Head Result compile accepted readHead)
open SignatureNativeMixedRecipeCompiler (Leaf Lowered)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativePrefixGuardedEndpointSource (Boundary)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope) (host : Host.{u})

/-- This instance selects only empty-face decoded declarations. All
    nontrivial boundary choices and unresolved endpoint leaves stay with the host. -/
def emptyFaces (B : Context.{u}) (host : Host.{u}) : Choices B host where
  binders _ := {
    positive := fun {_} _ {_ _} _ => none
    decoded := fun {_} _ {_ _} _ => none
    identity := fun {_} _ {_ _} _ => none }
  requirements read := intrinsic read.tree read.leaves
  boundary read := some (Boundary.unconstrained read.tree.evaluate (read.tree.motions read.leaves))
  line := intrinsicLine

private abbrev compiler := resolver (emptyFaces B host)
private abbrev initial : CodeSlots host site := ⟨fun _ => none⟩

def written : RawSignature := [.typeUniverse, .typeUniverse, .decode (.variable 1)]

/-- The actual raw tape entry reads the earlier of two installed
    universes by address and installs a point of that chosen family. -/
theorem raw_point_compiles : (compile (compiler host) site (initial site host) written).isSome := rfl

/-- The same raw compiler reads two distinct retained universe codes
    and installs their path without a caller-supplied Kan operation. -/
theorem raw_code_line_compiles :
    (compile (compiler host) site (initial site host)
      [.typeUniverse, .typeUniverse, .codeIdentity (.variable 0) (.variable 1)]).isSome := rfl

theorem raw_point_checks : ∃ result : Result (compiler host) site written,
    compile (compiler host) site (initial site host) written = some result ∧
    SignatureKaposiKovacsSyntax.checkSignature host scope written = some result.finalScope := by
  obtain ⟨result, read⟩ := Option.isSome_iff_exists.mp (raw_point_compiles site host)
  exact ⟨result, read, accepted (compiler host) result⟩

variable {domain : Fibrant.{u+1,u} scope.base} {token : Nat} (selected : host.external.type scope.base token = some domain)

private abbrev productSource := RawType.externalProduct token RawType.typeUniverse

private def productRecipe : Recipe host scope (productSource (token := token))
    (.externalProduct (domain.reindex scope.parameters) .universeType) :=
  .external selected (.universeType (scope.underExternal domain))

private def productHead : Head host site (productSource (token := token)) :=
  .lowered ⟨_, productRecipe host selected, Lowered.underExternal selected (.universeType (scope.underExternal domain))
    (Lowered.finish (Leaf.universe (site.externalBinder domain)))⟩

include selected in
/-- The same raw entry installs a genuine external product of universes
    over the entire external domain read by the source checker. -/
theorem raw_external_universe_compiles :
    (compile (compiler host) site (initial site host) [productSource (token := token)]).isSome := by
  let head := productHead site host selected
  let tape := Tape.cons head (.nil head.bound)
  have found : readHead (compiler host) (initial site host) (productSource (token := token)) = some head := by
    have lowered := SignatureNativeMixedRecipeCompiler.compile_replays ((compiler host).queries (initial site host))
      (productRecipe host selected) (result := Lowered.underExternal selected (.universeType (scope.underExternal domain))
        (Lowered.finish (Leaf.universe (site.externalBinder domain)))) (by rfl)
    exact SignatureNativeRawTapeCompiler.readHead_externalLowered (compiler host) (initial site host) lowered
  rw [tape.compile_replays (compiler host) (initial site host) ⟨found, True.intro⟩]
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeRawTapeCompilerExample
