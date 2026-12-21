import CubicalSignatureNativeInstalledUniverseSpineReplay
import CubicalSignatureNativeExternalKernelExample
import CubicalSignatureNativeInstalledUniverseSpineCompile

namespace NatCubical.Glue.Sections.SignatureNativeInstalledExternalSpineExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType checkSignature)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureLargeApplication (Over externalArgument externalArgument_at)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units singleton units_reindex)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base)
open SignatureExternalProducts (Argument)
open SignatureNativeExternalKernelExample (host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativeFreshPositiveUniverseTape (Route)
open SignatureNativeMixedHeadInstallation (bind_reads_earlier)
open SignatureNativeInstalledUniverseSpines
  (Operand Program Cursor Operands Entry Functions apply reachedRestriction specializeProgram specialize readProgram
    recognize_program)
open SignatureNativeMixedRecipeCompiler (Opening)
open SignatureNativeInstalledUniverseSpineReplay
  (Replay cut ExternalFits externalCursor externalCursor_prior externalCursor_parameter externalStep_replays
    initialCursor readFreshProgram_of_cuts)
open SignatureNativeRawTapeCompiler (Tape Resolver Result compile readHead)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)

noncomputable section

private abbrev root := Prefix.native base
private abbrev initial := Scope.empty base

private def site : Site root.paths initial where
  input := external root.paths base
  generated := .fixed _
  parameter := Morphism.id _
  chart _ := Map.identityMap _
  over _ := rfl

private abbrev firstDomain := units base
private abbrev middle := initial.underExternal firstDomain
private abbrev secondDomain := units middle.base
private abbrev terminal := middle.underExternal secondDomain
private abbrev middleSite := site.externalBinder firstDomain
private abbrev terminalSite := middleSite.externalBinder secondDomain
private abbrev body : TypeForm middle.total := .externalProduct (secondDomain.reindex middle.parameters) .universeType
private abbrev formation : TypeForm initial.total :=
  .externalProduct (firstDomain.reindex initial.parameters) body

def writtenType : RawType := .externalProduct 7 (.externalProduct 8 .typeUniverse)
def writtenCall : RawTerm := .externalApply (.externalApply (.variable 0) 7) 8

private def bodyRecipe : Recipe host middle (.externalProduct 8 .typeUniverse) body :=
  .external rfl (.universeType terminal)

private def recipe : Recipe host initial writtenType formation :=
  .external rfl bodyRecipe

private def bodyOpening : Opening host root bodyRecipe middleSite (.universeType terminal) terminalSite :=
  .external middleSite rfl (.universeType terminal) (.done (.universeType terminal) terminalSite)

private def program : Program host site writtenType :=
  ⟨formation, recipe, terminal, terminalSite,
    .external site rfl bodyRecipe bodyOpening⟩

private abbrev installed := program.head.bound
private abbrev current := initial.bind formation
private abbrev route := Route.identity installed
private abbrev restriction := reachedRestriction program route

private abbrev begin := initialCursor program route (Map.identityMap initial.base)

private def operands : Operands host installed := fun _ => none
private abbrev arguments : List Operand := [.external 7, .external 8]

private def nativeUnit {A B : Context.{0}} (change : Map B A) : Argument ((units A).reindex change) :=
  (units_reindex change).symm ▸ singleton B

private theorem cast_pair {A : Context.{0}} {F G : Fibrant.{1,0} A}
    (eq : F = G) (arg : Argument G) :
    (⟨G, arg⟩ : (F : Fibrant.{1,0} A) × Argument F) = ⟨F, eq.symm ▸ arg⟩ := by
  cases eq
  rfl

private theorem nativeUnit_checked {A : Context.{0}} (baseMap : Map current.base A) (token : Nat) :
    host.external.term current.base token = some ⟨(units A).reindex baseMap, nativeUnit baseMap⟩ :=
  congrArg some (cast_pair (units_reindex baseMap) (singleton current.base))

private theorem nativeFits {earlier : Scope.{0}} {target : Site root.paths earlier}
    (cursor : Cursor restriction target installed)
    (parameters : ∀ X, (cursor.arity.map X).thenMap (target.parameter.map X.old) =
      (installed.parameter.map X).thenMap cursor.base) :
    ExternalFits restriction cursor (units earlier.base) (nativeUnit cursor.base) := by
  intro X
  change (cursor.arity.map X).thenMap (target.parameter.map X.old) =
    ((installed.parameter.map X).thenMap (externalArgument cursor.base (units earlier.base)
      (nativeUnit cursor.base)).name).thenMap (units earlier.base).family.projection
  refine (parameters X).trans ?_
  exact (Map.equal_of_apply_eq fun point =>
    externalArgument_at cursor.base (units earlier.base) (nativeUnit cursor.base)
      ((installed.parameter.map X).apply point)).symm

private theorem firstFits : ExternalFits restriction begin firstDomain (nativeUnit begin.base) :=
  nativeFits begin (fun _ => rfl)

private abbrev entered := externalCursor restriction begin firstDomain (nativeUnit begin.base) firstFits

private theorem secondFits : ExternalFits restriction entered secondDomain (nativeUnit entered.base) :=
  nativeFits entered (externalCursor_parameter restriction begin firstDomain (nativeUnit begin.base) firstFits)

private abbrev reached := externalCursor restriction entered secondDomain (nativeUnit entered.base) secondFits

private theorem specialized :
    specializeProgram program route (Map.identityMap base) operands arguments = some reached := by
  unfold specializeProgram
  change specialize restriction (program.coordinates.thenDo route.coordinates) operands program.steps begin arguments = _
  change ((begin.externalStep (host := host) restriction firstDomain 7).bind fun first =>
    (first.externalStep (host := host) restriction secondDomain 8).bind fun next => some next) = _
  rw [externalStep_replays restriction begin firstDomain (nativeUnit begin.base) firstFits 7 (nativeUnit_checked begin.base 7),
    Option.bind_some,
    externalStep_replays restriction entered secondDomain (nativeUnit entered.base) secondFits 8
      (nativeUnit_checked entered.base 8), Option.bind_some]

private theorem lexicalDomain_eq {earlier : Scope.{0}} (parameter : Map current.total earlier.total) :
    (units current.base).reindex current.parameters =
      ((units earlier.base).reindex earlier.parameters).reindex parameter :=
  (units_reindex current.parameters).trans
    (((congrArg (fun family : Fibrant.{1,0} earlier.total => family.reindex parameter)
      (units_reindex earlier.parameters)).trans (units_reindex parameter)).symm)

private def lexicalUnit {earlier : Scope.{0}} (parameter : Map current.total earlier.total) :
    Argument (((units earlier.base).reindex earlier.parameters).reindex parameter) :=
  lexicalDomain_eq parameter ▸ pullArgument current.parameters (singleton current.base)

private abbrev lexicalArg {earlier : Scope.{0}} (parameter : Map current.total earlier.total) :=
  externalArgument parameter ((units earlier.base).reindex earlier.parameters) (lexicalUnit parameter)

private theorem lexicalArg_at {earlier : Scope.{0}} (parameter : Map current.total earlier.total) :
    Over ((units earlier.base).reindex earlier.parameters).family.projection parameter (lexicalArg parameter) :=
  externalArgument_at parameter _ _

private theorem lexicalCut {earlier : Scope.{0}}
    (body : TypeForm (earlier.underExternal (units earlier.base)).total)
    (fn : Section current.total (.externalProduct ((units earlier.base).reindex earlier.parameters) body)) (token : Nat) :
    host.largeApply current fn.value token =
      some (cut body fn.parameter fn.term fn.over (lexicalArg fn.parameter) (lexicalArg_at fn.parameter)).value := by
  apply (Host.largeApply_iff host current fn.parameter ((units earlier.base).reindex earlier.parameters)
    body fn.term fn.over token _).mpr
  exact ⟨units current.base, singleton current.base, lexicalDomain_eq fn.parameter, rfl, rfl⟩

private abbrev fresh := Section.fresh (original := initial) formation
private abbrev firstResult : Section current.total body :=
  cut (domain := firstDomain.reindex initial.parameters) body fresh.parameter fresh.term fresh.over
    (lexicalArg (earlier := initial) fresh.parameter) (lexicalArg_at (earlier := initial) fresh.parameter)
private abbrev result : Section current.total (TypeForm.universeType (Γ := terminal.total)) :=
  cut (domain := secondDomain.reindex middle.parameters) .universeType firstResult.parameter firstResult.term firstResult.over
    (lexicalArg (earlier := middle) firstResult.parameter) (lexicalArg_at (earlier := middle) firstResult.parameter)

private theorem argument_chart {earlier : Scope.{0}} {target : Site root.paths earlier}
    {X : program.head.next.models.Obj} (parameter : Map current.total earlier.total)
    (enter : Map (installed.input.space X) ((target.externalBinder (units earlier.base)).input.space X.old))
    (oldChart : (installed.chart X).thenMap parameter =
      (enter.thenMap ((oldInput target.parameter (units earlier.base)).map X.old)).thenMap (target.chart X.old)) :
    (installed.chart X).thenMap (lexicalArg parameter).name =
      enter.thenMap ((target.externalBinder (units earlier.base)).chart X.old) := by
  apply Map.equal_of_apply_eq
  intro d point
  have readPrior := target.external_chart_old (units earlier.base) X.old
  apply Sigma.ext
  · exact (lexicalArg_at parameter ((installed.chart X).apply point)).trans
      ((congrArg (fun map => map.apply point) oldChart).trans
        (congrArg (fun map => map.apply (enter.apply point)) readPrior).symm)
  · exact heq_of_eq (Unit.ext _ _)

private theorem chart_first (X : program.head.next.models.Obj) :
    (installed.chart X).thenMap (lexicalArg (earlier := initial) fresh.parameter).name =
      (entered.arity.map X).thenMap (middleSite.chart X.old) := by
  apply argument_chart fresh.parameter (entered.arity.map X)
  exact (bind_reads_earlier program.lowered X).trans
    (congrArg (fun map => map.thenMap (site.chart X.old))
      (externalCursor_prior restriction begin firstDomain (nativeUnit begin.base) firstFits X)).symm

private theorem chart_second (X : program.head.next.models.Obj) :
    (installed.chart X).thenMap (lexicalArg (earlier := middle) firstResult.parameter).name =
      (reached.arity.map X).thenMap (terminalSite.chart X.old) := by
  apply argument_chart firstResult.parameter (reached.arity.map X)
  exact (chart_first X).trans
    (congrArg (fun map => map.thenMap (middleSite.chart X.old))
      (externalCursor_prior restriction entered secondDomain (nativeUnit entered.base) secondFits X)).symm

private def secondReplay (X : program.head.next.models.Obj) :
    Replay host current (installed.chart X) X.old bodyOpening (.externalApply (.variable 0) 7) [.external 8]
      (entered.arity.map X) (reached.arity.map X) firstResult result :=
  .external (lexicalArg (earlier := middle) firstResult.parameter)
    (lexicalArg_at (earlier := middle) firstResult.parameter) (lexicalCut (earlier := middle) .universeType firstResult 8)
    (externalCursor_prior restriction entered secondDomain (nativeUnit entered.base) secondFits X)
    (chart_second X) .done

private def replays (X : program.head.next.models.Obj) :
    Replay host current (installed.chart X) X.old program.steps (.variable 0) arguments
      (Map.identityMap _) (reached.arity.map X) fresh result :=
  .external (lexicalArg (earlier := initial) fresh.parameter) (lexicalArg_at (earlier := initial) fresh.parameter)
    (lexicalCut (earlier := initial) body fresh 7)
    (externalCursor_prior restriction begin firstDomain (nativeUnit begin.base) firstFits X)
    (chart_first X)
    (secondReplay X)

/-- The ordinary written declaration installs a native function of two
    external arguments, and applying it reads the actual universe result. -/
theorem applied :
    (readProgram program route (Map.identityMap initial.base) operands 0 arguments).isSome :=
  Option.isSome_iff_exists.mpr
    (readFreshProgram_of_cuts program arguments operands specialized replays)

private def resolver : Resolver base host where
  State := Functions host
  queries _ := {
    positive := fun {_} _ {_ _} _ => none
    decoded := fun {_} _ {_ _} _ => none
    identity := fun {_} _ {_ _} _ => none }
  represented _ _ := none
  codeLine _ _ _ := none
  advance state head := state.advance head

private def start := Functions.empty host site

private def tape : Tape host site [writtenType] installed := .cons program.head (.nil installed)

def compilation : Result resolver site [writtenType] :=
  ⟨program.head.next, current, installed, tape, start.advance program.head⟩

/-- The source tape reaches the exact ordinary lexical scope used for the
    two written applications. -/
theorem declaration_checked :
    checkSignature host initial [writtenType] = some compilation.finalScope :=
  tape.checks

/-- The raw declaration compiler installs this exact two-argument program
    and puts it at address zero in the installed table. -/
theorem compiles : compile resolver site start [writtenType] = some compilation := by
  refine tape.compile_replays resolver start ⟨?_, True.intro⟩
  have lowered := SignatureNativeMixedRecipeCompiler.compile_replays (resolver.queries start)
    program.recipe (result := program.lowered) (by rfl)
  exact SignatureNativeRawTapeCompiler.readHead_externalLowered resolver start lowered

/-- Lookup of the original written call in the raw compiler's final table
    produces the native universe certificate. -/
theorem compiled_call :
    (compilation.state.readWith operands writtenCall).isSome := by
  obtain ⟨accepted, read⟩ := readFreshProgram_of_cuts program arguments operands specialized replays
  apply Option.isSome_iff_exists.mpr
  change ∃ found, ((start.advance program.head).readWith operands (apply (.variable 0) arguments)) = some found
  let entry := Entry.install (installed := program.head) ⟨program, rfl⟩
  have stored : (start.advance program.head).atAddress 0 = some entry := by
    rw [Functions.advance_fresh, recognize_program, Option.map_some]
  have selected : entry.read operands 0 arguments = some accepted := read
  exact ⟨accepted, Functions.readWith_replays (start.advance program.head) operands 0 (.external 7) [.external 8]
    stored selected⟩

/-- The main resolver installs the written function and the constructor
    whose type is its literal two-argument application. -/
theorem native_compiles_call (converts : ConversionReplay host.identity host.identity)
    (applications : ApplicationReads host host (fun {_ _} _ => True)) :
    (compile (SignatureNativeAutomaticPointQueries.native converts SignatureNativeExternalKernelExample.kernel applications (fun _ => True.intro))
      site (SignatureNativeRawMemberSlotIdentityCompiler.initial site) [writtenType, .decode writtenCall]).isSome := by
  let native : Resolver base host :=
    SignatureNativeAutomaticPointQueries.native converts SignatureNativeExternalKernelExample.kernel applications (fun _ => True.intro)
  let start := SignatureNativeRawMemberSlotIdentityCompiler.initial (host := host) site
  have installedAt : readHead native start writtenType = some program.head := by
    have lowered := SignatureNativeMixedRecipeCompiler.compile_replays (native.queries start)
      program.recipe (result := program.lowered) (by rfl)
    exact SignatureNativeRawTapeCompiler.readHead_externalLowered native start lowered
  exact SignatureNativeInstalledUniverseSpineCompile.compile_from_cuts converts SignatureNativeExternalKernelExample.kernel
    applications (fun _ => True.intro) start program (.external 7) [] (.external 8) installedAt specialized replays

end
end NatCubical.Glue.Sections.SignatureNativeInstalledExternalSpineExample
