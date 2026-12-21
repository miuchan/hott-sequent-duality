import CubicalSignatureFormationRecheck
import CubicalSignatureBoundDecodedReplay
import CubicalSignatureBoundUniverseReplay

namespace NatCubical.Glue.Sections.SignatureFormedValueReplay

open SignatureIdentityCompiler (Context Binder)
open SignatureSurface
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureLargeApplication (Over)
open SignatureLexicalChartReindex (MemberChart observeMember observe_weaken)
open SignatureFormationRecheck (FormationChart DeclaredVariablesReplay GenericArgumentsReplay)
open SignatureFormationProductReplay (Cartesian)
open SignatureDeclaredVariableReplay (bindMap boundTerm_along)
open SignatureBoundUniverseReplay (namedCodeProof_reads universe_eraseCore_along codeIdentity_eraseCore_along)
open SignatureLexicalRecheckAssembly (CoreReads ReadAgrees PointChart)
open SignatureComputationScopeReindex (ScopeMap ValueRelation)
open ConstructorIdentityIntegration (NamedLine)

universe u

noncomputable section

variable {Γ Δ : Context.{u}}

/-- Compare the actual native observations, including the complete
named line of a universe-code path. -/
inductive CoreChart (change : Map Δ Γ) : Synthesized Γ → Synthesized Δ → Prop where
  | code {first : Term Γ russellUniverse.{u}} {next : Term Δ russellUniverse.{u}} :
    next.name = change.thenMap first.name → CoreChart change (.code first) (.code next)
  | member {oldCode : Map Γ russellUniverse.{u}} {newCode : Map Δ russellUniverse.{u}}
      {first : MemberAt oldCode} {next : MemberAt newCode} :
    MemberChart change first next → CoreChart change (.member oldCode first) (.member newCode next)
  | line {oldType : SignatureIdentityCompiler.CodeIdentity Γ} {newType : SignatureIdentityCompiler.CodeIdentity Δ}
      {first : LargePathAt oldType} {next : LargePathAt newType} :
    SignatureLexical.largeLine newType next = (SignatureLexical.largeLine oldType first).substitute change →
      CoreChart change (.codePath oldType first) (.codePath newType next)

/-- The specific historical formation comparison is retained with the
parameter and term equations of each bound value. -/
inductive BoundChart (change : Map Δ Γ) : Value Γ → Value Δ → Prop where
  | along {X Y : Context.{u}} {old : TypeForm X} {next : TypeForm Y}
      {prior : Map Γ X} {later : Map Δ Y} {base : Map Y X}
      {first : Term Γ old.formed.total} {shifted : Term Δ next.formed.total}
      {firstAt : Over old.formed.projection prior first} {shiftedAt : Over next.formed.projection later shifted}
      (formation : FormationChart base old next)
      (parameters : later.thenMap base = change.thenMap prior)
      (named : shifted.name.thenMap formation.cartesian.map.value = change.thenMap first.name) :
      BoundChart change (.bound ⟨X, old, prior⟩ first firstAt) (.bound ⟨Y, next, later⟩ shifted shiftedAt)

inductive ValueChart (change : Map Δ Γ) : Value Γ → Value Δ → Prop where
  | core {first : Synthesized Γ} {next : Synthesized Δ} : CoreChart change first next → ValueChart change (.core first) (.core next)
  | bound {first : Value Γ} {next : Value Δ} : BoundChart change first next → ValueChart change first next

theorem CoreChart.code_name {change : Map Δ Γ} {first : Term Γ russellUniverse.{u}} {next : Synthesized Δ}
    (chart : CoreChart change (.code first) next) :
    ∃ code : Term Δ russellUniverse.{u}, next = .code code ∧ code.name = change.thenMap first.name := by
  cases chart with
  | code names => exact ⟨_, rfl, names⟩

theorem CoreChart.point_chart {change : Map Δ Γ} {first : Synthesized Γ} {next : Synthesized Δ} {binder : Binder Γ}
    (chart : CoreChart change first next) (checked : Binding.fromPoint first = some binder) : PointChart change first next := by
  cases chart with
  | code named => exact .code named
  | member observed => exact .member observed
  | line related => cases checked

theorem BoundChart.erase {change : Map Δ Γ} {first : Value Γ} {next : Value Δ} (chart : BoundChart change first next) :
    ReadAgrees (CoreChart change) first.eraseCore next.eraseCore := by
  cases chart with
  | @along X Y old new prior later base first shifted firstAt shiftedAt formation parameters named =>
    cases formation with
    | «universe» base =>
      obtain ⟨oldRead, newRead, name⟩ := universe_eraseCore_along change base (first := prior) (later := later)
        first shifted firstAt shiftedAt named
      intro value found
      cases Option.some.inj (oldRead.symm.trans found)
      exact ⟨_, newRead, .code name⟩
    | @decoded _ _ base oldCode nextCode codes =>
      rw [FormationChart.cartesian, Cartesian.decoded_map] at named
      obtain ⟨_, oldMember, _, nextMember, oldRead, newRead, member⟩ :=
        (SignatureBoundDecodedReplay.of_decoded_square change oldCode nextCode prior later first shifted firstAt shiftedAt
          codes parameters named).members
      intro value found
      cases Option.some.inj (oldRead.symm.trans found)
      exact ⟨_, newRead, .member member⟩
    | @codeIdentity _ _ base oldFirst oldLast newFirst newLast firstName lastName =>
      obtain ⟨oldRead, newRead, observed⟩ := codeIdentity_eraseCore_along change base (first := prior) (later := later) oldFirst oldLast
        newFirst newLast firstName lastName first shifted firstAt shiftedAt parameters named
      intro value found
      cases Option.some.inj (oldRead.symm.trans found)
      exact ⟨_, newRead, .line observed⟩
    | inductiveProduct | externalProduct =>
      intro value found
      cases found

theorem coreReads : CoreReads ValueChart CoreChart := by
  constructor
  · intro Γ Δ change first next charts
    exact .core charts
  · intro Γ Δ change first next charts
    cases charts with
    | core observed =>
      intro value found
      cases Option.some.inj found
      exact ⟨_, rfl, observed⟩
    | bound historical => exact historical.erase

section Weakening

variable {A B : Context.{u}} {change : Map Δ Γ} {oldScope : Map A Γ} {newScope : Map B Δ}
  (over : FamilyMap newScope oldScope change)

private theorem line_ext (first next : NamedLine B russellUniverse.{u})
    (values : @first.value = @next.value) (ends : first.endpoint = next.endpoint) : first = next := by
  cases first
  cases next
  cases values
  cases ends
  rfl

theorem CoreChart.weaken {first : Synthesized Γ} {next : Synthesized Δ} (chart : CoreChart change first next) :
    CoreChart over.value (SignatureLexical.weaken oldScope first) (SignatureLexical.weaken newScope next) := by
  cases chart with
  | @code first next names =>
    apply CoreChart.code
    apply Map.equal_of_apply_eq
    intro degree point
    exact (congrArg (fun map => map.apply (newScope.apply point)) names).trans (congrArg first.name.apply (over.over point).symm)
  | @member oldCode newCode first next names =>
    apply CoreChart.member
    constructor
    · apply Map.equal_of_apply_eq
      intro degree point
      exact (congrArg (fun map => map.apply (newScope.apply point)) names.code_exact).trans
        (congrArg oldCode.apply (over.over point).symm)
    · rw [observe_weaken, observe_weaken]
      apply Map.equal_of_apply_eq
      intro degree point
      exact (congrArg (fun map => map.apply (newScope.apply point)) names.observed).trans
        (congrArg (observeMember first).apply (over.over point).symm)
  | @line oldType newType first next lines =>
    let old := SignatureLexical.largeLine oldType first
    let shifted := SignatureLexical.largeLine newType next
    apply CoreChart.line
    change SignatureLexical.largeLine (shifted.substitute newScope).codeIdentity
        (SignatureBoundUniverseReplay.namedCodeProof (shifted.substitute newScope)) =
      (SignatureLexical.largeLine (old.substitute oldScope).codeIdentity
        (SignatureBoundUniverseReplay.namedCodeProof (old.substitute oldScope))).substitute over.value
    rw [namedCodeProof_reads, namedCodeProof_reads]
    have same : shifted = old.substitute change := lines
    rw [same]
    apply line_ext
    · funext degree point
      exact congrArg (fun argument => old.value argument) (over.over point).symm
    · funext side
      apply Map.equal_of_apply_eq
      intro degree point
      exact congrArg (old.endpoint side).apply (over.over point).symm

theorem BoundChart.weaken {first : Value Γ} {next : Value Δ} (chart : BoundChart change first next) :
    BoundChart over.value (first.weaken oldScope) (next.weaken newScope) := by
  cases chart with
  | @along X Y old new prior later base first shifted firstAt shiftedAt formation parameters named =>
    refine .along (firstAt := fun point => firstAt (oldScope.apply point))
      (shiftedAt := fun point => shiftedAt (newScope.apply point)) formation ?_ ?_
    · apply Map.equal_of_apply_eq
      intro degree point
      exact (congrArg (fun map => map.apply (newScope.apply point)) parameters).trans (congrArg prior.apply (over.over point).symm)
    · apply Map.equal_of_apply_eq
      intro degree point
      exact (congrArg (fun map => map.apply (newScope.apply point)) named).trans (congrArg first.name.apply (over.over point).symm)

theorem respectsWeakening : ScopeMap.RespectsWeakening ValueChart := by
  intro Γ Δ A B change oldScope newScope over first next chart
  cases chart with
  | core observed => exact .core (observed.weaken over)
  | bound historical => exact .bound (historical.weaken over)

end Weakening

theorem declaredVariables : DeclaredVariablesReplay ValueChart := by
  intro Γ Δ change first next chart
  apply ValueChart.bound
  refine .along chart ?_ (boundTerm_along first next change chart.cartesian.map).symm
  apply Map.equal_of_apply_eq
  intro degree point
  exact ((bindMap first next change chart.cartesian.map).over point).symm

theorem genericArguments : GenericArgumentsReplay ValueChart :=
  SignatureFormationRecheck.genericArguments_of_member_charts ValueChart (fun chart => .core (.member chart))

end

end NatCubical.Glue.Sections.SignatureFormedValueReplay
