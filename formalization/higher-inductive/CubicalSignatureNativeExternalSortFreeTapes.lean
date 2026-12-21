import CubicalSignatureNativeFreeFragmentCompilation
import CubicalSignatureNativeMixedTelescopeInitiality

namespace NatCubical.Glue.Sections.SignatureNativeExternalSortFreeTapes

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature RawType SignatureDerives checkSignature checkSignature_iff)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawMemberSlotIdentityCompiler (State initial)
open SignatureNativeRawTapeCompiler (compile)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeIntrinsicTapeCoverage (Indexed StateReady CertifiedTape)
open SignatureNativeFreeFragmentCompilation
  (UniverseTerminal universe_terminal external_universe_terminal compiled_model coverage_universe_tape)
open SignatureNativeRawRoofInitiality (Model)

universe u

noncomputable section

/-- A universe declaration with any finite spine of externally indexed
products. Each external arity may itself be infinitary. -/
inductive ExternalSort : RawType → Prop where
  | universe : ExternalSort .typeUniverse
  | binder (token : Nat) {body : RawType} (later : ExternalSort body) : ExternalSort (.externalProduct token body)

theorem ExternalSort.terminal {written : RawType} (sort : ExternalSort written) : UniverseTerminal written := by
  induction sort with
  | «universe» => exact universe_terminal
  | binder _ _ terminal => exact external_universe_terminal terminal

variable {B : Context.{u}} {host : Host.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}

/-- The original checker supplies every external domain encountered by
the native binder opener. No index-search certificate is needed at a
universe terminal. -/
theorem indexed_externalSort {written : RawType} (sort : ExternalSort written) :
    ∀ {scope : Scope.{u}} {site : Site P.paths scope} {formed : TypeForm scope.total}
      (recipe : Recipe host scope written formed), Indexed host P recipe site := by
  induction sort with
  | «universe» =>
    intro scope site formed recipe
    cases recipe
    exact .universe site
  | binder _ _ recurse =>
    intro scope site formed recipe
    cases recipe with
    | external selected tail => exact .external selected (recurse tail)

variable {Allowed : ∀ {next old : Context.{u}}, Map next old → Prop}
variable (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
variable (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

local notation "Driver" => native (B := B) converts external applications identity

/-- Generate the reached geometric coverage on the actual advanced
native tape from its original declarative check. -/
theorem certify (state : State host site) {written : RawSignature} {finish : Scope.{u}}
    (checked : SignatureDerives host scope written finish) (sorts : ∀ declaration ∈ written, ExternalSort declaration) :
    CertifiedTape Driver state written := by
  induction written generalizing P scope finish with
  | nil => exact CertifiedTape.empty (resolver := Driver) state
  | cons written rest recurse =>
    cases checked with
    | extend formed tail =>
      refine .extend formed (.indexed (indexed_externalSort (sorts written List.mem_cons_self) _)) ?_
      intro head _
      have formation := Option.some.inj (((RawType.elaborate_iff host).mpr formed).symm.trans
        ((RawType.elaborate_iff host).mpr head.checks))
      have restChecks : SignatureDerives host (scope.bind head.formation) rest finish := formation ▸ tail
      exact recurse ((Driver).advance state head) restChecks (fun decl found => sorts decl (List.mem_cons_of_mem _ found))

/-- Every checked external universe telescope freely extends a prior
native model with contracted outgoing roofs. The result concerns all
degrees of the actual marked roof nerves of the returned model category. -/
theorem compile_free (state : State host site) (ready : StateReady state) {written : RawSignature} {finish : Scope.{u}}
    (checked : SignatureDerives host scope written finish) (sorts : ∀ declaration ∈ written, ExternalSort declaration)
    (prior : Model P) :
    ∃ result, compile Driver site state written = some result ∧ result.finalScope = finish ∧ Nonempty (Model result.finalPrefix) := by
  obtain ⟨result, found, finalScope⟩ := SignatureNativeIntrinsicTapeCoverage.compile_complete converts external applications identity
    state ready checked (certify converts external applications identity state checked sorts)
  let covered := coverage_universe_tape Driver state written (fun decl found => (sorts decl found).terminal)
  exact ⟨result, found, finalScope, ⟨compiled_model Driver found covered prior⟩⟩

/-- Over the bare dependent-sort prefix the prior initial model is the
actual empty one. An original successful check suffices for this fragment. -/
theorem compile_free_native {A : Context.{u}} (site : Site (Prefix.native B).paths (Scope.empty A))
    {written : RawSignature} {finish : Scope.{u}} (checked : checkSignature host (Scope.empty A) written = some finish)
    (sorts : ∀ declaration ∈ written, ExternalSort declaration) :
    ∃ result, compile Driver site (initial site) written = some result ∧ result.finalScope = finish ∧
      Nonempty (Model result.finalPrefix) :=
  compile_free converts external applications identity (initial site) (StateReady.initial site)
    ((checkSignature_iff host).mp checked) sorts (Model.ofInitial (SignatureNativeMixedTelescopeInitiality.native B).initial)

end
end NatCubical.Glue.Sections.SignatureNativeExternalSortFreeTapes
