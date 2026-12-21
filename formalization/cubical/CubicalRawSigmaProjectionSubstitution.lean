import CubicalRawPathAbstractionSubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.SigmaProjectionSubstitution

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open MixedSubstitution (Code)
open PathAbstractionSubstitution (pullSelected)

variable {context next : Presheaf.{0}} {scope : Telescope context count}
variable {domain : Small context} {codomain : Small domain.family.total}
variable {baseRegistry registry : Conversions}

inductive Projection where
  | first
  | second

def project (which : Projection) (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (pair : Raw scope) : Raw scope :=
  match which with
  | .first => .first head tail pair
  | .second => .second head tail pair

private abbrev rebuiltDomain (head : Derivation context domain) (change : Map next context) := head.rebuild change

private abbrev rebuiltCodomain (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (change : Map next context) := tail.rebuild (rebuiltDomain head change).comparison.map.value

/-- Push the mixed cut to the actual written principal of the projection. -/
def pushed (which : Projection) (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (target : Telescope next targetCount) {change : Map next context} (written : Code next scope change)
    (pair : Raw scope) : Raw target :=
  project which (rebuiltDomain head change).tree (rebuiltCodomain head tail change).tree (.substitute target written pair)

def projectedType (which : Projection) (pair : Section (domain.sigma codomain)) : Small context :=
  match which with
  | .first => domain
  | .second => codomain.reindex (sigmaFirst pair).member

/-- In particular, the second formation retains the full codomain with the actual
first projection substituted into its parameter. -/
def projectedFormation (which : Projection) (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) (pair : Section (domain.sigma codomain)) :
    Derivation context (projectedType which pair) :=
  match which with
  | .first => head
  | .second => .pull tail (sigmaFirst pair).member

def projectedMember (which : Projection) (pair : Section (domain.sigma codomain)) : Section (projectedType which pair) :=
  match which with
  | .first => sigmaFirst pair
  | .second => sigmaSecond pair

def result (which : Projection) (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (pair : TypedAt scope (domain.sigma codomain)) : Typed scope :=
  match which with
  | .first => Typed.first head pair
  | .second => Typed.second tail pair

theorem elaborates (which : Projection) (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    {pair : Raw scope} (picked : SelectedArgument registry (.sigma head tail) pair) :
    Elaborates registry (project which head tail pair) (result which head tail picked.checked) := by
  cases which with
  | first => exact .first head tail picked.read picked.chosen
  | second => exact .second head tail picked.read picked.chosen

theorem of_elaboration (which : Projection) (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    {pair : Raw scope} {value : Typed scope} (checked : Elaborates registry (project which head tail pair) value) :
    ∃ picked : SelectedArgument registry (.sigma head tail) pair, result which head tail picked.checked = value := by
  cases which <;> cases checked <;> exact ⟨⟨_, _, ‹_›, ‹_›⟩, rfl⟩

theorem result_observation (which : Projection) (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) (pair : TypedAt scope (domain.sigma codomain)) :
    (result which head tail pair).inferredMember =
      ⟨projectedType which pair.member, projectedMember which pair.member, projectedFormation which head tail pair.member⟩ := by
  cases which <;> rfl

private abbrev movedPair (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (pair : Section (domain.sigma codomain)) (change : Map next context) := pair.rebuilt (.sigma head tail) change

abbrev localFormation (which : Projection) (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (pair : Section (domain.sigma codomain)) (change : Map next context) :=
  projectedFormation which (rebuiltDomain head change).tree (rebuiltCodomain head tail change).tree (movedPair head tail pair change)

private theorem first_compares (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (pair : Section (domain.sigma codomain)) (change : Map next context) :
    Section.Compares (rebuiltDomain head change).comparison (sigmaFirst pair) (sigmaFirst (movedPair head tail pair change)) :=
  sigma_substitute_first (rebuiltDomain head change).comparison (rebuiltCodomain head tail change).comparison
    pair (movedPair head tail pair change) (Section.recover_compares ((Derivation.sigma head tail).rebuild change).comparison pair)

def comparison (which : Projection) (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (pair : Section (domain.sigma codomain)) (change : Map next context) :
    Comparison (projectedType which (movedPair head tail pair change)) (projectedType which pair) change :=
  match which with
  | .first => (rebuiltDomain head change).comparison
  | .second => selectedBody (rebuiltDomain head change).comparison (rebuiltCodomain head tail change).comparison
      (sigmaFirst pair) (sigmaFirst (movedPair head tail pair change)) (first_compares head tail pair change)

theorem comparison_reads (which : Projection) (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    (pair : Section (domain.sigma codomain)) (change : Map next context) :
    Section.Compares (comparison which head tail pair change) (projectedMember which pair)
      (projectedMember which (movedPair head tail pair change)) := by
  cases which with
  | first => exact first_compares head tail pair change
  | second =>
    exact sigma_substitute_second (rebuiltDomain head change).comparison (rebuiltCodomain head tail change).comparison
      pair (movedPair head tail pair change) (Section.recover_compares ((Derivation.sigma head tail).rebuild change).comparison pair)

inductive QuerySlot where
  | principal
  | restore

def requests (which : Projection) (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    {pair : Raw scope} (picked : SelectedArgument baseRegistry (.sigma head tail) pair) (change : Map next context) :
    QuerySlot → ConversionRequirement
  | .principal => picked.transportRequirement change
  | .restore => ⟨⟨next, _, (projectedType which picked.checked.member).reindex change,
      localFormation which head tail picked.checked.member change,
      .pull (projectedFormation which head tail picked.checked.member) change⟩, (comparison which head tail picked.checked.member change).iso⟩

/-- Rechecking an actual pushed projection requires just the transported principal offer.
The second projection selects its result from the first projection of that checked pair. -/
theorem recheck_pushed (which : Projection) (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    {pair : Raw scope} (picked : SelectedArgument baseRegistry (.sigma head tail) pair) (target : Telescope next targetCount)
    {change : Map next context} (written : Code next scope change) (keeps : baseRegistry.Extends registry)
    (offer : registry.readKey (requests which head tail picked change .principal).key =
      some (requests which head tail picked change .principal).answer) :
    ∃ checked : TypedAt target (projectedType which (movedPair head tail picked.checked.member change)),
      Elaborates registry (pushed which head tail target written pair) ⟨_, checked⟩ ∧
      checked.derivation.formation = localFormation which head tail picked.checked.member change ∧
      checked.member = projectedMember which (movedPair head tail picked.checked.member change) := by
  let localHead := (rebuiltDomain head change).tree
  let localTail := (rebuiltCodomain head tail change).tree
  let principal := pullSelected picked target written ((Derivation.sigma head tail).rebuild change).comparison
    (.sigma localHead localTail) keeps offer
  cases which with
  | first => exact ⟨(Typed.first localHead principal.checked).checked, .first localHead localTail principal.read principal.chosen, rfl, rfl⟩
  | second => exact ⟨(Typed.second localTail principal.checked).checked, .second localHead localTail principal.read principal.chosen, rfl, rfl⟩

private def pullObservation (change : Map next context) (original : InferredMember context) : InferredMember next :=
  ⟨_, original.member.pull change, .pull original.formation change⟩

/-- Both written projection routes recheck at the same exact literal pulled formation. -/
theorem recheck_routes (which : Projection) (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    {pair : Raw scope} (picked : SelectedArgument baseRegistry (.sigma head tail) pair) (target : Telescope next targetCount)
    {change : Map next context} (written : Code next scope change) (keeps : baseRegistry.Extends registry)
    (offers : ConversionRequirement.Satisfied (requests which head tail picked change) registry) :
    ∃ outside inside, Elaborates registry (.substitute target written (project which head tail pair)) outside ∧
      Elaborates registry (.ascribe (.pull (projectedFormation which head tail picked.checked.member) change)
        (pushed which head tail target written pair)) inside ∧ outside.inferredMember = inside.inferredMember := by
  obtain ⟨checked, accepted, formed, sameMember⟩ := recheck_pushed which head tail picked target written keeps (offers .principal)
  let moved : Typed target := ⟨_, checked⟩
  let iso := (comparison which head tail picked.checked.member change).iso
  let goal := Derivation.pull (projectedFormation which head tail picked.checked.member) change
  let selected : TypedAt target ((projectedType which picked.checked.member).reindex change) :=
    ⟨convert iso checked.member, .convert goal iso checked.derivation⟩
  have found : registry.query checked.derivation.formation goal = some iso := by
    rw [formed]
    exact offers .restore
  have choice : moved.coerceTo registry goal = some selected :=
    (moved.coerceTo_exact registry goal selected).mpr ⟨iso, found, rfl⟩
  have compares : Section.Compares (comparison which head tail picked.checked.member change)
      (projectedMember which picked.checked.member) checked.member := by
    rw [sameMember]
    exact comparison_reads which head tail picked.checked.member change
  refine ⟨_, _, .substitute target written ((elaborates which head tail picked).extendConversionRegistry keeps),
    .ascribe goal accepted choice, ?_⟩
  exact (congrArg (pullObservation change) (result_observation which head tail picked.checked)).trans
    (congrArg (fun value => InferredMember.mk _ value goal) (CutFreeJudgement.convert_to_pull _ compares).symm)

private def formationIsSigma {signature : Presheaf.{0}} {type : Small signature} : Derivation signature type → Bool
  | .sigma _ _ => true
  | _ => false

/-- The principal key targets a rebuilt Σ, and the restoration key targets an explicit
result pull. The two actual requests are coherent independently of the registry. -/
theorem requests_coherent (which : Projection) (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    {pair : Raw scope} (picked : SelectedArgument baseRegistry (.sigma head tail) pair) (change : Map next context) :
    ConversionRequirement.Coherent (requests which head tail picked change) := by
  intro first last equal
  cases first <;> cases last
  · rfl
  · have different : true = false := congrArg (fun key : ConversionKey => formationIsSigma key.target) equal
    cases different
  · have different : false = true := congrArg (fun key : ConversionKey => formationIsSigma key.target) equal
    cases different
  · rfl

theorem admits_conservatively_iff (which : Projection) (head : Derivation context domain)
    (tail : Derivation domain.family.total codomain) {pair : Raw scope}
    (picked : SelectedArgument baseRegistry (.sigma head tail) pair) (change : Map next context) :
    (∃ registry, baseRegistry.Extends registry ∧ ConversionRequirement.Satisfied (requests which head tail picked change) registry ∧
      ConversionRequirement.Retains (requests which head tail picked change) baseRegistry registry) ↔
      ConversionRequirement.OldAnswersAgree (requests which head tail picked change) baseRegistry :=
  ConversionRequirement.conservative_installation_iff _ baseRegistry (requests_coherent which head tail picked change)

/-- Install the two selected offers, then run actual raw inference on the two routes. -/
theorem install_replay (which : Projection) (head : Derivation context domain) (tail : Derivation domain.family.total codomain)
    {pair : Raw scope} (picked : SelectedArgument baseRegistry (.sigma head tail) pair) (target : Telescope next targetCount)
    {change : Map next context} (written : Code next scope change)
    (prior : ConversionRequirement.OldAnswersAgree (requests which head tail picked change) baseRegistry) :
    let registry := ConversionRequirement.install (requests which head tail picked change) baseRegistry
    ∃ outside inside, (.substitute target written (project which head tail pair) : Raw target).infer registry = some outside ∧
      (Raw.ascribe (.pull (projectedFormation which head tail picked.checked.member) change)
        (pushed which head tail target written pair)).infer registry = some inside ∧ outside.inferredMember = inside.inferredMember := by
  have coherent := requests_coherent which head tail picked change
  have keeps := ConversionRequirement.install_extends_of_agree _ baseRegistry coherent prior
  have offers := ConversionRequirement.install_satisfies _ baseRegistry coherent
  obtain ⟨outside, inside, outsideRead, insideRead, same⟩ := recheck_routes which head tail picked target written keeps offers
  exact ⟨outside, inside, (Raw.infer_iff _ _ _).mpr outsideRead, (Raw.infer_iff _ _ _).mpr insideRead, same⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Raw.SigmaProjectionSubstitution
