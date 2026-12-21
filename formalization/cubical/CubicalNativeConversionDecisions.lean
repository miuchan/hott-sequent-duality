import CubicalNativeIntegratedNormalization
import CubicalGeneratedFormationDescriptors

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.Integrated.ConversionDecision

open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Payload Certificate Located certify)
open NativeJudgement.StepSearch (Inspection)
open RecursiveSystemTerms (pack)
open RecursiveSystemTerms.DependentNat.Unified.PathGlueRetag (CancelRoundtrip inverse roundtrip_member roundtripProof)
open ScheduledRussellProducts (Small)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A B C : Small c}

/-- On an actual displayed isomorphism the inverse is determined by
    its forward map on the whole total family. -/
theorem iso_eq_of_forward {first next : FibrantIso A B}
    (same : first.forward.value = next.forward.value) : first = next := by
  have forwards : first.forward = next.forward := FamilyMap.equal_of_value_eq
    (fun member => congrArg (fun map : Map A.family.total B.family.total => map.apply member) same)
  have backwards : first.backward = next.backward := FamilyMap.equal_of_value_eq (fun member => by
    calc
      first.backward.value.apply member =
          first.backward.value.apply (next.forward.value.apply (next.backward.value.apply member)) :=
        congrArg first.backward.value.apply (next.forward_backward member).symm
      _ = first.backward.value.apply (first.forward.value.apply (next.backward.value.apply member)) :=
        congrArg first.backward.value.apply (congrArg (fun map : Map A.family.total B.family.total =>
          map.apply (next.backward.value.apply member)) same.symm)
      _ = next.backward.value.apply member := first.backward_forward _)
  cases first
  cases next
  cases forwards
  cases backwards
  rfl

structure Probes (source target : Presheaf.{0}) where
  generators : FiniteGenerators source
  decides : ∀ d, DecidableEq (target.At d)

abbrev ProbeLookup := ∀ source target : Presheaf.{0}, Option (Probes source target)

def Probes.test {source target : Presheaf.{0}} (probes : Probes source target)
    (first next : Map source target) : Bool :=
  probes.generators.sites.all fun ⟨d, site⟩ => @decide _ (probes.decides d (first.apply site) (next.apply site))

/-- A finite test on generalized probes detects equality of the entire
    map, because every site is the restriction of one of the probes. -/
theorem Probes.test_exact {source target : Presheaf.{0}} (probes : Probes source target)
    (first next : Map source target) : probes.test first next = true ↔ first = next := by
  constructor
  · intro accepted
    apply Map.equal_of_apply_eq
    intro d site
    obtain ⟨generator, listed, restriction, reads⟩ := probes.generators.covers site
    have equality : first.apply generator.2 = next.apply generator.2 := by
      letI := probes.decides generator.1
      exact of_decide_eq_true (List.all_eq_true.mp accepted generator listed)
    calc
      first.apply site = first.apply (source.restrict generator.2 restriction) := congrArg first.apply reads.symm
      _ = target.restrict (first.apply generator.2) restriction := (first.natural generator.2 restriction).symm
      _ = target.restrict (next.apply generator.2) restriction := congrArg (fun point => target.restrict point restriction) equality
      _ = next.apply (source.restrict generator.2 restriction) := next.natural generator.2 restriction
      _ = next.apply site := congrArg next.apply reads
  · rintro rfl
    apply List.all_eq_true.mpr
    intro generator listed
    exact @decide_eq_true _ (probes.decides generator.1 _ _) rfl

def Probes.decideMaps {source target : Presheaf.{0}} (probes : Probes source target)
    (first next : Map source target) : Decidable (first = next) :=
  decidable_of_iff (probes.test first next = true) (probes.test_exact first next)

structure Restoration (c : Presheaf.{0}) where
  input : ExpectedType c
  output : ExpectedType c
  actual : Payload
  required : Payload

def Restoration.exact (key : Restoration c) : Prop :=
  key.input = key.output ∧ key.actual = key.required

private theorem pull_payload_eq {source target : Presheaf.{0}} {first next : Map source target} :
    Payload.pull first = Payload.pull next ↔ first = next := by
  constructor
  · intro same
    cases same
    rfl
  · exact congrArg Payload.pull

private def registeredMaps {names : Names} (resolve : Resolver names) (first next : Payload) :
    Option (Decidable (first = next)) := do
  let left ← resolve first
  let right ← resolve next
  return decidable_of_iff (left.name = right.name) ⟨left.payload_eq right, left.name_eq right⟩

private def probedMaps (lookup : ProbeLookup) {source target : Presheaf.{0}} (first next : Map source target) :
    Option (Decidable (Payload.pull first = Payload.pull next)) :=
  (lookup source target).map fun probes => by
    letI := probes.decideMaps first next
    exact decidable_of_iff (first = next) pull_payload_eq.symm

/-- Formations are compared before maps. A mismatched formation can
    certify absence even when the displayed maps have no names. -/
private def decideRestoration {names : Names} (resolve : Resolver names) (key : Restoration c)
    (testMaps : key.input = key.output → Option (Decidable (key.actual = key.required))) :
    Option (ULift.{1} (Decidable key.exact)) := do
  let input ← certify resolve key.input.form
  let output ← certify resolve key.output.form
  match input.decideExpected output with
  | isFalse no => return ⟨isFalse fun exact => no exact.1⟩
  | isTrue same =>
    let result ← ((registeredMaps resolve key.actual key.required).orElse fun _ => testMaps same).map ULift.up
    match result.down with
    | isFalse no => return ⟨isFalse fun exact => no exact.2⟩
    | isTrue maps => return ⟨isTrue ⟨same, maps⟩⟩

private theorem decideRestoration_available {names : Names} (resolve : Resolver names) (complete : resolve.Complete)
    (key : Restoration c) (source : Certificate names key.input.form) (target : Certificate names key.output.form)
    (testMaps : key.input = key.output → Option (Decidable (key.actual = key.required)))
    (maps : ∀ same, (Nonempty (Located names key.actual) ∧ Nonempty (Located names key.required)) ∨
      (testMaps same).isSome = true) : (decideRestoration resolve key testMaps).isSome = true := by
  obtain ⟨left, leftFound⟩ := Option.isSome_iff_exists.mp (GeneratedFormation.certify_complete resolve complete source)
  obtain ⟨right, rightFound⟩ := Option.isSome_iff_exists.mp (GeneratedFormation.certify_complete resolve complete target)
  simp only [decideRestoration, leftFound, rightFound, Option.bind_eq_bind, Option.bind_some]
  split
  · rfl
  · rename_i same checked
    have available : ((registeredMaps resolve key.actual key.required).orElse fun _ => testMaps same).isSome = true := by
      rcases maps same with ⟨first, second⟩ | finite
      · obtain ⟨a, foundA⟩ := Option.isSome_iff_exists.mp (complete _ first)
        obtain ⟨b, foundB⟩ := Option.isSome_iff_exists.mp (complete _ second)
        simp only [registeredMaps, foundA, foundB, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.orElse_some, Option.isSome_some]
      · cases registeredMaps resolve key.actual key.required
        · exact finite
        · rfl
    obtain ⟨answer, picked⟩ := Option.isSome_iff_exists.mp available
    rw [picked, Option.map_some, Option.bind_some]
    cases answer <;> rfl

private def identityKey (form : Derivation c A) (iso : FibrantIso B A) {member : Section B}
    (body : NativeJudgement true s member) : Restoration c :=
  ⟨⟨B, body.formation⟩, ⟨A, form⟩, .pull iso.forward.value, .pull (Map.identityMap B.family.total)⟩

private def identityRootKey {member : Section A} : NativeJudgement true s member → Option (Restoration c)
  | .convert form iso body => some (identityKey form iso body)
  | _ => none

private theorem identity_root_matches {first next : NativeCutProof s}
    (edge : IdentityErasure first next) {key : Restoration c} (identified : identityRootKey first.proof = some key) :
    key.exact := by
  cases edge with
  | erase body =>
    cases Option.some.inj identified
    exact ⟨rfl, rfl⟩

private def identityMapped (lookup : ProbeLookup) (form : Derivation c A) (iso : FibrantIso B A)
    {member : Section B} (body : NativeJudgement true s member)
    (same : (identityKey form iso body).input = (identityKey form iso body).output) :
    Option (Decidable ((identityKey form iso body).actual = (identityKey form iso body).required)) := by
  have types : B = A := congrArg ExpectedType.type same
  subst A
  exact probedMaps lookup iso.forward.value (Map.identityMap B.family.total)

private def identityResult (form : Derivation c A) (iso : FibrantIso B A) {member : Section B}
    (body : NativeJudgement true s member) :
    Decidable (identityKey form iso body).exact → Inspection identityRoots.moves (.convert form iso body)
  | isTrue exact => by
    obtain ⟨formation, map⟩ := exact
    have types : B = A := congrArg ExpectedType.type formation
    subst A
    have formSame : body.formation = form := eq_of_heq (ExpectedType.mk.inj formation).2
    have isoSame : iso = FibrantIso.identity B := iso_eq_of_forward (pull_payload_eq.mp map)
    subst form
    subst iso
    exact .found ⟨body, .erase body⟩
  | isFalse no => .absent fun _ edge => no (identity_root_matches edge rfl)

/-- Decide literal identity erasure using generated formation
    descriptions and either registered maps or finite generator tests. -/
def identity {names : Names} (resolve : Resolver names) (lookup : ProbeLookup) :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {member : Section A} →
    (before : NativeJudgement true s member) → Option (Inspection identityRoots.moves before)
  | _, _, _, _, _, .convert form iso body =>
    (decideRestoration resolve (identityKey form iso body) (identityMapped lookup form iso body)).map
      (fun decided => identityResult form iso body decided.down)
  | _, _, _, _, _, _ => none

theorem identity_available {names : Names} (resolve : Resolver names) (complete : resolve.Complete) (lookup : ProbeLookup)
    (form : Derivation c A) (iso : FibrantIso B A) {member : Section B} (body : NativeJudgement true s member)
    (source : Certificate names body.formation) (target : Certificate names form)
    (maps : (⟨B, body.formation⟩ : ExpectedType c) = ⟨A, form⟩ →
      (Nonempty (Located names (.pull iso.forward.value)) ∧ Nonempty (Located names (.pull (Map.identityMap B.family.total)))) ∨
        (lookup B.family.total B.family.total).isSome = true) :
    (identity resolve lookup (.convert form iso body)).isSome = true := by
  simp only [identity, Option.isSome_map]
  apply decideRestoration_available resolve complete _ source target _
  intro same
  rcases maps same with registered | finite
  · exact .inl registered
  · refine .inr ?_
    have types : B = A := congrArg ExpectedType.type same
    subst A
    change (probedMaps lookup iso.forward.value (Map.identityMap B.family.total)).isSome = true
    exact Option.isSome_map.trans finite

private def inverseKey (outer : Derivation c C) (back : FibrantIso B C) (go : FibrantIso A B)
    {member : Section A} (body : NativeJudgement true s member) : Restoration c :=
  ⟨⟨A, body.formation⟩, ⟨C, outer⟩, .pull back.forward.value, .pull go.backward.value⟩

private def inverseRootKey {member : Section C} : NativeJudgement true s member → Option (Restoration c)
  | .convert outer back (.convert _ go body) => some (inverseKey outer back go body)
  | _ => none

private theorem inverse_root_matches {first next : NativeCutProof s}
    (edge : CancelRoundtrip first next) {key : Restoration c} (identified : inverseRootKey first.proof = some key) :
    key.exact := by
  cases edge with
  | cancel iso middle outer body restores =>
    cases Option.some.inj identified
    exact ⟨congrArg (ExpectedType.mk _) restores.symm, rfl⟩

private def inverseMapped (lookup : ProbeLookup) (outer : Derivation c C) (back : FibrantIso B C) (go : FibrantIso A B)
    {member : Section A} (body : NativeJudgement true s member)
    (same : (inverseKey outer back go body).input = (inverseKey outer back go body).output) :
    Option (Decidable ((inverseKey outer back go body).actual = (inverseKey outer back go body).required)) := by
  have types : A = C := congrArg ExpectedType.type same
  subst C
  exact probedMaps lookup back.forward.value go.backward.value

private theorem pack_member_cast {first next : Section A} (same : first = next)
    (proof : NativeJudgement true s first) : pack (same ▸ proof : NativeJudgement true s next) = pack proof := by
  cases same
  rfl

private def inverseResult (outer : Derivation c C) (back : FibrantIso B C) (middle : Derivation c B) (go : FibrantIso A B)
    {member : Section A} (body : NativeJudgement true s member) :
    Decidable (inverseKey outer back go body).exact → Inspection conversions.moves (.convert outer back (.convert middle go body))
  | isTrue exact => by
    obtain ⟨formation, map⟩ := exact
    have types : A = C := congrArg ExpectedType.type formation
    subst C
    have formSame : body.formation = outer := eq_of_heq (ExpectedType.mk.inj formation).2
    have isoSame : back = inverse go := iso_eq_of_forward (pull_payload_eq.mp map)
    subst back
    refine .found ⟨(roundtrip_member go member).symm ▸ body, ?_⟩
    change CancelRoundtrip (pack (roundtripProof go middle outer body)) (pack ((roundtrip_member go member).symm ▸ body))
    rw [pack_member_cast]
    exact .cancel go middle outer body formSame.symm
  | isFalse no => .absent fun _ edge => no (inverse_root_matches edge rfl)

/-- Decide exact restoration at a two-conversion native head. The
    original member is retained in its dependent type by the certified
    round-trip equation. -/
def inversePair {names : Names} (resolve : Resolver names) (lookup : ProbeLookup) :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {member : Section A} →
    (before : NativeJudgement true s member) → Option (Inspection conversions.moves before)
  | _, _, _, _, _, .convert outer back (.convert middle go body) =>
    (decideRestoration resolve (inverseKey outer back go body) (inverseMapped lookup outer back go body)).map
      (fun decided => inverseResult outer back middle go body decided.down)
  | _, _, _, _, _, _ => none

theorem inversePair_available {names : Names} (resolve : Resolver names) (complete : resolve.Complete) (lookup : ProbeLookup)
    (outer : Derivation c C) (back : FibrantIso B C) (middle : Derivation c B) (go : FibrantIso A B)
    {member : Section A} (body : NativeJudgement true s member)
    (source : Certificate names body.formation) (target : Certificate names outer)
    (maps : (⟨A, body.formation⟩ : ExpectedType c) = ⟨C, outer⟩ →
      (Nonempty (Located names (.pull back.forward.value)) ∧ Nonempty (Located names (.pull go.backward.value))) ∨
        (lookup B.family.total A.family.total).isSome = true) :
    (inversePair resolve lookup (.convert outer back (.convert middle go body))).isSome = true := by
  change ((decideRestoration resolve (inverseKey outer back go body) (inverseMapped lookup outer back go body)).map
    (fun decided => inverseResult outer back middle go body decided.down)).isSome = true
  rw [Option.isSome_map]
  apply decideRestoration_available resolve complete _ source target _
  intro same
  rcases maps same with registered | finite
  · exact .inl registered
  · refine .inr ?_
    have types : A = C := congrArg ExpectedType.type same
    subst C
    change (probedMaps lookup back.forward.value go.backward.value).isSome = true
    exact Option.isSome_map.trans finite

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.Integrated.ConversionDecision
