import CubicalSignatureNativeSuccessiveIndexedExtensions

namespace NatCubical.Glue.Sections.SignatureNativeIndexedBlockTape

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Preserves)
open SignatureNativeIndexedGuardedOperations (signature FamilyAlgebra read preserves_iff)
open SignatureNativeIndexedAlgebraExtension (labels joint olderPart)
open SignatureNativeSuccessiveIndexedExtensions (Installation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} {I J : Type (u+1)} {operations : I → Signature A}

/-- The original named operations and guard equations at one fixed
    carrier. Restriction of names keeps that carrier definitionally. -/
structure RulesAt (operations : I → Signature A) (carrier : Object A) where
  operation : ∀ i, Move ((operations i).input.obj carrier) carrier
  agrees : ∀ i, ((operations i).includeGuard carrier).val.thenMap (operation i).val = ((operations i).boundary carrier).val

def readRules (model : FamilyAlgebra operations) : RulesAt operations model.carrier :=
  ⟨model.operation, model.agrees⟩

namespace RulesAt

variable {X Y Z : Object A}

def model (named : RulesAt operations X) : FamilyAlgebra operations :=
  ⟨X, named.operation, named.agrees⟩

def earlier {added : J → Signature A} (named : RulesAt (labels operations added) X) : RulesAt operations X :=
  ⟨fun i => named.operation (.inl i), fun i => named.agrees (.inl i)⟩

def Keeps (source : RulesAt operations X) (target : RulesAt operations Y) (move : Move X Y) : Prop :=
  ∀ i, (source.operation i).val.thenMap move.val =
    ((operations i).input.map move).val.thenMap (target.operation i).val

theorem Keeps.earlier {added : J → Signature A}
    {source : RulesAt (labels operations added) X} {target : RulesAt (labels operations added) Y}
    {move : Move X Y} (strict : Keeps source target move) : Keeps source.earlier target.earlier move :=
  fun i => strict (.inl i)

theorem Keeps.identity (named : RulesAt operations X) : Keeps named named (Move.id X) :=
  (preserves_iff operations (named.model.name operations) (named.model.name operations) (Move.id X)).mp
    (Preserves.identity (named.model.name operations))

theorem Keeps.thenDo {source : RulesAt operations X} {middle : RulesAt operations Y}
    {target : RulesAt operations Z} {first : Move X Y} {next : Move Y Z}
    (firstKeeps : Keeps source middle first) (nextKeeps : Keeps middle target next) :
    Keeps source target (first.thenDo next) := fun i =>
  (congrArg (fun map => map.thenMap next.val) (firstKeeps i)).trans
    ((congrArg ((operations i).input.map first).val.thenMap (nextKeeps i)).trans
      (congrArg (fun map => map.thenMap (target.operation i).val) ((operations i).input.map_comp_val first next).symm))

end RulesAt


section Labels

variable {M : Type (u+1)} {target : J → Signature A} {later : M → Signature A}

/-- A label translation names the very same input, guard and boundary
    rule at the destination label. -/
structure LabelMap (source : I → Signature A) (target : J → Signature A) where
  label : I → J
  rule : ∀ i, source i = target (label i)

namespace LabelMap

def identity (source : I → Signature A) : LabelMap source source := ⟨id, fun _ => rfl⟩

def thenMap (first : LabelMap operations target) (next : LabelMap target later) : LabelMap operations later :=
  ⟨fun i => next.label (first.label i), fun i => (first.rule i).trans (next.rule (first.label i))⟩

def earlier (source : I → Signature A) (added : J → Signature A) : LabelMap source (labels source added) :=
  ⟨Sum.inl, fun _ => rfl⟩

theorem ext {first next : LabelMap operations target} (same : first.label = next.label) : first = next := by
  cases first
  cases next
  cases same
  rfl

variable {X Y : Object A}

private def castOperation {before after : Signature A} (agrees : before = after)
    (op : Move (after.input.obj X) X) : Move (before.input.obj X) X :=
  agrees.symm ▸ op

private theorem castGuard {before after : Signature A} (agrees : before = after)
    (op : Move (after.input.obj X) X)
    (guard : (after.includeGuard X).val.thenMap op.val = (after.boundary X).val) :
    (before.includeGuard X).val.thenMap (castOperation agrees op).val = (before.boundary X).val := by
  cases agrees
  exact guard

private theorem castOperation_comp {before middle after : Signature A} (first : before = middle) (next : middle = after)
    (op : Move (after.input.obj X) X) :
    castOperation (first.trans next) op = castOperation first (castOperation next op) := by
  cases first
  cases next
  rfl

def pull (map : LabelMap operations target) (named : RulesAt target X) : RulesAt operations X :=
  ⟨fun i => castOperation (map.rule i) (named.operation (map.label i)),
    fun i => castGuard (map.rule i) _ (named.agrees (map.label i))⟩

theorem pull_identity (named : RulesAt operations X) : (identity operations).pull named = named := by
  cases named
  rfl

theorem pull_comp (first : LabelMap operations target) (next : LabelMap target later) (named : RulesAt later X) :
    (first.thenMap next).pull named = first.pull (next.pull named) := by
  have operations : ((first.thenMap next).pull named).operation = (first.pull (next.pull named)).operation :=
    funext fun i => castOperation_comp (first.rule i) (next.rule (first.label i)) (named.operation (next.label (first.label i)))
  generalize (first.thenMap next).pull named = left at operations ⊢
  generalize first.pull (next.pull named) = right at operations ⊢
  cases left
  cases right
  cases operations
  rfl

theorem pull_earlier (named : RulesAt (labels operations target) X) : (earlier operations target).pull named = named.earlier :=
  rfl

private theorem castStrict {before after : Signature A} (same : before = after)
    (source : Move (after.input.obj X) X) (targetOp : Move (after.input.obj Y) Y) (move : Move X Y)
    (strict : source.val.thenMap move.val = (after.input.map move).val.thenMap targetOp.val) :
    (castOperation same source).val.thenMap move.val = (before.input.map move).val.thenMap (castOperation same targetOp).val := by
  cases same
  exact strict

theorem pull_preserves (map : LabelMap operations target)
    {source : RulesAt target X} {destination : RulesAt target Y} {move : Move X Y}
    (keeps : RulesAt.Keeps source destination move) :
    RulesAt.Keeps (map.pull source) (map.pull destination) move := fun i =>
  castStrict (map.rule i) (source.operation (map.label i)) (destination.operation (map.label i))
    move (keeps (map.label i))

end LabelMap
end Labels


variable (initial : FamilyAlgebra operations)

/-- A finite tape of actual completed block installations. Its next
    source is the preceding ordinal completion with its original names. -/
inductive Tape (initial : FamilyAlgebra operations) :
    {L : Type (u+1)} → {current : L → Signature A} → FamilyAlgebra current → Type (u+2) where
  | start : Tape initial initial
  | append {L M : Type (u+1)} {current : L → Signature A} {old : FamilyAlgebra current}
      (past : Tape initial old) (added : M → Signature A) (installed : Installation current added old) :
      Tape initial (read (labels current added) installed.algebra)

namespace Tape

variable {initial}

/-- Read the exact labelled subfamily present in the original seed. -/
def retain {X : Object A} {L : Type (u+1)} {current : L → Signature A} {result : FamilyAlgebra current}
    (tape : Tape initial result) (target : RulesAt current X) : RulesAt operations X :=
  match tape with
  | .start => target
  | .append past _ _ => past.retain target.earlier

def seed {L : Type (u+1)} {current : L → Signature A} {result : FamilyAlgebra current}
    (tape : Tape initial result) : Move initial.carrier result.carrier :=
  match tape with
  | .start => Move.id _
  | .append past _ installed => past.seed.thenDo installed.seedMove

variable {L : Type (u+1)} {current : L → Signature A} {result : FamilyAlgebra current}

theorem retain_preserves {X Y : Object A} (tape : Tape initial result)
    {source : RulesAt current X} {target : RulesAt current Y} {move : Move X Y}
    (keeps : RulesAt.Keeps source target move) :
    RulesAt.Keeps (tape.retain source) (tape.retain target) move := by
  induction tape with
  | start => exact keeps
  | append past _ _ step => exact step keeps.earlier

theorem seed_preserves (tape : Tape initial result) :
    RulesAt.Keeps (readRules initial) (tape.retain (readRules result)) tape.seed := by
  induction tape with
  | start => exact RulesAt.Keeps.identity _
  | @append L M current old past added installed prior =>
    have someKept : RulesAt.Keeps (readRules old) ((readRules (read (labels current added) installed.algebra)).earlier) installed.seedMove :=
      (preserves_iff current (old.name current) ((olderPart current added installed.algebra).name current)
        installed.seedMove).mp installed.keeps_seed
    exact prior.thenDo (past.retain_preserves someKept)



/-- The original labels are literal successive left summand inclusions. -/
def labelMap {L : Type (u+1)} {current : L → Signature A} {result : FamilyAlgebra current}
    (tape : Tape initial result) : LabelMap operations current :=
  match tape with
  | .start => LabelMap.identity _
  | .append past added _ => past.labelMap.thenMap (LabelMap.earlier _ added)

theorem retain_pull {X : Object A} (tape : Tape initial result) (target : RulesAt current X) :
    tape.retain target = tape.labelMap.pull target := by
  induction tape with
  | start => exact (LabelMap.pull_identity target).symm
  | append past added _ prior =>
    exact (prior target.earlier).trans (LabelMap.pull_comp past.labelMap (LabelMap.earlier _ added) target).symm

/-- Extend a strict map from the original seed, successively using
    the universal evaluation of each installed ordinal block. -/
theorem universal (tape : Tape initial result) {Y : Object A}
    (target : RulesAt current Y) (incoming : Move initial.carrier Y)
    (kept : RulesAt.Keeps (readRules initial) (tape.retain target) incoming) :
    ∃ extension : Move result.carrier Y, RulesAt.Keeps (readRules result) target extension ∧
      tape.seed.thenDo extension = incoming ∧
      ∀ candidate : Move result.carrier Y,
        RulesAt.Keeps (readRules result) target candidate → tape.seed.thenDo candidate = incoming →
          candidate = extension := by
  induction tape with
  | start => exact ⟨incoming, kept, rfl, fun _ _ reads => reads⟩
  | @append L M current old past added installed prior =>
    obtain ⟨middle, middleKeeps, middleSeed, middleUnique⟩ := prior target.earlier kept
    let chosenTarget := target.model.name (labels current added)
    have middleRetains :
        Preserves (signature current) (old.name current) ((olderPart current added chosenTarget).name current) middle :=
      (preserves_iff current (old.name current) ((olderPart current added chosenTarget).name current) middle).mpr middleKeeps
    let extension := installed.lift (target := chosenTarget) middle middleRetains
    have strict : RulesAt.Keeps (readRules (read (labels current added) installed.algebra)) target extension :=
      (preserves_iff (labels current added) installed.algebra chosenTarget extension).mp
        (installed.lift_preserves (target := chosenTarget) middle middleRetains)
    have reads : past.seed.thenDo (installed.seedMove.thenDo extension) = incoming :=
      (congrArg past.seed.thenDo (installed.lift_seed (target := chosenTarget) middle middleRetains)).trans middleSeed
    refine ⟨extension, strict, reads, ?_⟩
    intro candidate keeps onSeed
    have candidateKeeps : Preserves (joint current added) installed.algebra chosenTarget candidate :=
      (preserves_iff (labels current added) installed.algebra chosenTarget candidate).mpr keeps
    have oldKeeps :
        RulesAt.Keeps (readRules old) (readRules (read (labels current added) installed.algebra)).earlier installed.seedMove :=
      (preserves_iff current (old.name current) ((olderPart current added installed.algebra).name current)
        installed.seedMove).mp installed.keeps_seed
    have selectedMiddle := middleUnique (installed.seedMove.thenDo candidate) (oldKeeps.thenDo keeps.earlier) onSeed
    exact installed.lift_unique (target := chosenTarget) middle middleRetains candidate candidateKeeps selectedMiddle

variable (tape : Tape initial result) {Y : Object A}
  (target : RulesAt current Y) (incoming : Move initial.carrier Y)
  (kept : RulesAt.Keeps (readRules initial) (tape.retain target) incoming)

def lift : Move result.carrier Y := Classical.choose (tape.universal target incoming kept)

theorem lift_preserves : RulesAt.Keeps (readRules result) target (tape.lift target incoming kept) :=
  (Classical.choose_spec (tape.universal target incoming kept)).1

theorem lift_seed : tape.seed.thenDo (tape.lift target incoming kept) = incoming :=
  (Classical.choose_spec (tape.universal target incoming kept)).2.1

theorem lift_unique (candidate : Move result.carrier Y) (strict : RulesAt.Keeps (readRules result) target candidate)
    (reads : tape.seed.thenDo candidate = incoming) : candidate = tape.lift target incoming kept :=
  (Classical.choose_spec (tape.universal target incoming kept)).2.2 candidate strict reads


/-- At the input of the newest actual ordinal block, the final lift
    restricts to the canonical lift from the preceding tape. -/
theorem lift_append_seed {M : Type (u+1)} (added : M → Signature A)
    (installed : Installation current added result)
    (target : RulesAt (labels current added) Y) (incoming : Move initial.carrier Y)
    (kept : RulesAt.Keeps (readRules initial) (tape.retain target.earlier) incoming) :
    installed.seedMove.thenDo ((tape.append added installed).lift target incoming kept) =
      tape.lift target.earlier incoming kept := by
  let extended := tape.append added installed
  have exactNew := extended.lift_preserves target incoming kept
  have exactOld :
      RulesAt.Keeps (readRules result) (readRules (read (labels current added) installed.algebra)).earlier installed.seedMove :=
    (preserves_iff current (result.name current) ((olderPart current added installed.algebra).name current)
      installed.seedMove).mp installed.keeps_seed
  exact tape.lift_unique target.earlier incoming kept (installed.seedMove.thenDo (extended.lift target incoming kept))
    (exactOld.thenDo exactNew.earlier) (extended.lift_seed target incoming kept)

end Tape

section Reindex

variable {L M : Type (u+1)} {current : L → Signature A} {renamed : M → Signature A}

/-- A reversible renumbering of original constructor names, retaining
    their literal input, result parameter and guard rules. -/
structure LabelIso (current : L → Signature A) (renamed : M → Signature A) where
  into : LabelMap current renamed
  back : LabelMap renamed current
  back_into : ∀ i, back.label (into.label i) = i
  into_back : ∀ j, into.label (back.label j) = j

namespace LabelIso

variable (chart : LabelIso current renamed) {X : Object A}

theorem pull_into_back (named : RulesAt current X) :
    chart.into.pull (chart.back.pull named) = named := by
  have labels : chart.into.thenMap chart.back = LabelMap.identity current :=
    LabelMap.ext (funext chart.back_into)
  exact (LabelMap.pull_comp chart.into chart.back named).symm.trans
    ((congrArg (fun map => map.pull named) labels).trans (LabelMap.pull_identity named))

theorem pull_back_into (named : RulesAt renamed X) :
    chart.back.pull (chart.into.pull named) = named := by
  have labels : chart.back.thenMap chart.into = LabelMap.identity renamed :=
    LabelMap.ext (funext chart.into_back)
  exact (LabelMap.pull_comp chart.back chart.into named).symm.trans
    ((congrArg (fun map => map.pull named) labels).trans (LabelMap.pull_identity named))

abbrev model (result : FamilyAlgebra current) := (chart.back.pull (readRules result)).model


def thenIso {N : Type (u+1)} {last : N → Signature A} (next : LabelIso renamed last) :
    LabelIso current last where
  into := chart.into.thenMap next.into
  back := next.back.thenMap chart.back
  back_into i := (congrArg chart.back.label (next.back_into (chart.into.label i))).trans (chart.back_into i)
  into_back i := (congrArg next.into.label (chart.into_back (next.back.label i))).trans (next.into_back i)

def appendLabels {N : Type (u+1)} (added : N → Signature A) :
    LabelIso (labels current added) (labels renamed added) where
  into := ⟨Sum.map chart.into.label id, fun
    | .inl i => chart.into.rule i
    | .inr _ => rfl⟩
  back := ⟨Sum.map chart.back.label id, fun
    | .inl i => chart.back.rule i
    | .inr _ => rfl⟩
  back_into
    | .inl i => congrArg Sum.inl (chart.back_into i)
    | .inr _ => rfl
  into_back
    | .inl i => congrArg Sum.inl (chart.into_back i)
    | .inr _ => rfl

def associate {N : Type (u+1)} (early : I → Signature A) (middle : L → Signature A) (late : N → Signature A) :
    LabelIso (labels (labels early middle) late) (labels early (labels middle late)) where
  into := ⟨fun
    | .inl (.inl i) => .inl i
    | .inl (.inr j) => .inr (.inl j)
    | .inr k => .inr (.inr k), fun i => by rcases i with (i | j) | k <;> rfl⟩
  back := ⟨fun
    | .inl i => .inl (.inl i)
    | .inr (.inl j) => .inl (.inr j)
    | .inr (.inr k) => .inr k, fun i => by rcases i with i | (j | k) <;> rfl⟩
  back_into i := by rcases i with (i | j) | k <;> rfl
  into_back i := by rcases i with i | (j | k) <;> rfl

end LabelIso

variable (initial : FamilyAlgebra operations) (key : LabelMap operations current) (result : FamilyAlgebra current)

/-- A presentation by named guarded operations, free under the given
    restriction of the original constructor names. -/
structure FreeOver where
  seed : Move initial.carrier result.carrier
  keeps : RulesAt.Keeps (readRules initial) (key.pull (readRules result)) seed
  universal : ∀ {Y : Object A} (target : RulesAt current Y) (incoming : Move initial.carrier Y),
    RulesAt.Keeps (readRules initial) (key.pull target) incoming →
    ∃ extension : Move result.carrier Y, RulesAt.Keeps (readRules result) target extension ∧
      seed.thenDo extension = incoming ∧
      ∀ candidate : Move result.carrier Y, RulesAt.Keeps (readRules result) target candidate →
        seed.thenDo candidate = incoming → candidate = extension

def Tape.presentation (tape : Tape initial result) : FreeOver initial tape.labelMap result where
  seed := tape.seed
  keeps := by
    rw [← tape.retain_pull]
    exact tape.seed_preserves
  universal target incoming kept := tape.universal target incoming (by rwa [tape.retain_pull])

namespace FreeOver

variable {initial key result} (free : FreeOver initial key result)

theorem retag_seed {next : LabelMap operations current} (same : key = next) :
    (same ▸ free : FreeOver initial next result).seed = free.seed := by
  cases same
  rfl

/-- Rename the whole presentation, preserving its carrier and its
    original seed. The checked rule equality travels with each label. -/
def rename (chart : LabelIso current renamed) :
    FreeOver initial (key.thenMap chart.into) (chart.model result) where
  seed := free.seed
  keeps := by
    change RulesAt.Keeps (readRules initial) ((key.thenMap chart.into).pull (chart.back.pull (readRules result))) free.seed
    rw [LabelMap.pull_comp, chart.pull_into_back]
    exact free.keeps
  universal target incoming kept := by
    have earlier : RulesAt.Keeps (readRules initial) (key.pull (chart.into.pull target)) incoming := by
      rwa [← LabelMap.pull_comp]
    obtain ⟨extension, strict, reads, unique⟩ := free.universal (chart.into.pull target) incoming earlier
    have moved := chart.back.pull_preserves strict
    rw [chart.pull_back_into] at moved
    refine ⟨extension, moved, reads, ?_⟩
    intro candidate keeps exactSeed
    have restored := chart.into.pull_preserves keeps
    change RulesAt.Keeps (chart.into.pull (chart.back.pull (readRules result))) (chart.into.pull target) candidate at restored
    rw [chart.pull_into_back] at restored
    exact unique candidate restored exactSeed

variable {Y : Object A} (target : RulesAt current Y) (incoming : Move initial.carrier Y)
  (kept : RulesAt.Keeps (readRules initial) (key.pull target) incoming)

def lift : Move result.carrier Y := Classical.choose (free.universal target incoming kept)

theorem lift_preserves : RulesAt.Keeps (readRules result) target (free.lift target incoming kept) :=
  (Classical.choose_spec (free.universal target incoming kept)).1

theorem lift_seed : free.seed.thenDo (free.lift target incoming kept) = incoming :=
  (Classical.choose_spec (free.universal target incoming kept)).2.1

theorem lift_unique (candidate : Move result.carrier Y) (strict : RulesAt.Keeps (readRules result) target candidate)
    (reads : free.seed.thenDo candidate = incoming) : candidate = free.lift target incoming kept :=
  (Classical.choose_spec (free.universal target incoming kept)).2.2 candidate strict reads

section Comparison

variable {next last : FamilyAlgebra current} (other : FreeOver initial key next) (final : FreeOver initial key last)

def compare : Move result.carrier next.carrier := free.lift (readRules next) other.seed other.keeps

theorem compare_preserves : RulesAt.Keeps (readRules result) (readRules next) (free.compare other) :=
  free.lift_preserves (readRules next) other.seed other.keeps

theorem compare_seed : free.seed.thenDo (free.compare other) = other.seed :=
  free.lift_seed (readRules next) other.seed other.keeps

theorem compare_identity : free.compare free = Move.id result.carrier :=
  (free.lift_unique (readRules result) free.seed free.keeps (Move.id result.carrier) (RulesAt.Keeps.identity _) rfl).symm

/-- Canonical comparisons along successive changes of grouping compose
    strictly, since they preserve the entire original seed map. -/
theorem compare_comp : (free.compare other).thenDo (other.compare final) = free.compare final :=
  free.lift_unique (readRules last) final.seed final.keeps _
    ((free.compare_preserves other).thenDo (other.compare_preserves final))
    ((congrArg (fun move => move.thenDo (other.compare final)) (free.compare_seed other)).trans (other.compare_seed final))

/-- Free presentations with the same literal retention of original
    names have inverse strict comparison maps. -/
def iso : Iso result.carrier.total next.carrier.total where
  forward := (free.compare other).val
  backward := (other.compare free).val
  backward_forward point :=
    congrArg (fun move => move.val.apply point) ((free.compare_comp other free).trans free.compare_identity)
  forward_backward point :=
    congrArg (fun move => move.val.apply point) ((other.compare_comp free other).trans other.compare_identity)

theorem compare_reads (i : L) {degree : Nat} (point : ((current i).input.obj result.carrier).total.At degree) :
    (free.compare other).val.apply ((result.operation i).val.apply point) =
      (next.operation i).val.apply (((current i).input.map (free.compare other)).val.apply point) :=
  congrArg (fun map => map.apply point) (free.compare_preserves other i)

theorem compare_guard (i : L) {degree : Nat} (point : ((current i).guard.obj result.carrier).total.At degree) :
    (free.compare other).val.apply (((current i).boundary result.carrier).val.apply point) =
      ((current i).boundary next.carrier).val.apply (((current i).guard.map (free.compare other)).val.apply point) :=
  congrArg (fun map => map.apply point) ((current i).boundary_natural (free.compare other)).symm

end Comparison

end FreeOver

section Grouped

variable {initial result} (tape : Tape initial result) (added : M → Signature A)
  (installed : Installation operations added initial)
  (chart : LabelIso current (labels operations added))
  (retains : ∀ i, chart.into.label (tape.labelMap.label i) = Sum.inl i)

private abbrev groupedTape : Tape initial (read (labels operations added) installed.algebra) :=
  (Tape.start : Tape initial initial).append added installed

/-- Retag an arbitrary finite sequence by the names of a single
    grouped block, with the original seed labels exactly retained. -/
def groupedSource : FreeOver initial (LabelMap.earlier operations added) (chart.model result) := by
  have retained : tape.labelMap.thenMap chart.into = LabelMap.earlier operations added :=
    LabelMap.ext (funext retains)
  exact retained ▸ (tape.presentation initial).rename chart

abbrev groupedTarget :
    FreeOver initial (LabelMap.earlier operations added) (read (labels operations added) installed.algebra) :=
  (groupedTape added installed).presentation initial

/-- The original finite tape and the actual one-block completion
    agree by a unique strict isomorphism after reading the same names. -/
def groupedIso : Iso result.carrier.total installed.algebra.carrier.total :=
  (groupedSource tape added chart retains).iso (groupedTarget added installed)

theorem groupedIso_seed :
    tape.seed.val.thenMap (groupedIso tape added installed chart retains).forward = installed.seedMove.val := by
  have same := (groupedSource tape added chart retains).compare_seed (groupedTarget added installed)
  have retained : tape.labelMap.thenMap chart.into = LabelMap.earlier operations added :=
    LabelMap.ext (funext retains)
  have original : (groupedSource tape added chart retains).seed = tape.seed :=
    ((tape.presentation initial).rename chart).retag_seed retained
  exact (congrArg (fun move => move.val.thenMap (groupedIso tape added installed chart retains).forward) original).symm.trans
    (congrArg Subtype.val same)

theorem groupedIso_reads (i : Sum I M) {degree : Nat}
    (point : ((labels operations added i).input.obj result.carrier).total.At degree) :
    (groupedIso tape added installed chart retains).forward.apply (((chart.model result).operation i).val.apply point) =
      ((read (labels operations added) installed.algebra).operation i).val.apply
        (((labels operations added i).input.map
          ((groupedSource tape added chart retains).compare (groupedTarget added installed))).val.apply point) :=
  (groupedSource tape added chart retains).compare_reads (groupedTarget added installed) i point


end Grouped
end Reindex

namespace Tape

variable {initial}

private abbrev NoLabel := ULift.{u+1} Empty

private def noRules : NoLabel → Signature A := fun label => label.down.elim

private def includeEmpty (operations : I → Signature A) : LabelIso operations (labels operations noRules) where
  into := LabelMap.earlier operations noRules
  back := ⟨Sum.elim id (fun label => label.down.elim), fun
    | .inl _ => rfl
    | .inr label => label.down.elim⟩
  back_into _ := rfl
  into_back
    | .inl _ => rfl
    | .inr label => label.down.elim

/-- The new labels are the disjoint sum of exactly the appended
    constructor blocks in the actual finite tape. -/
def AddedLabels {L : Type (u+1)} {current : L → Signature A} {result : FamilyAlgebra current}
    (tape : Tape initial result) : Type (u+1) :=
  match tape with
  | .start => NoLabel
  | @Tape.append _ _ _ _ _ M _ _ past _ _ => Sum past.AddedLabels M

def addedRules {L : Type (u+1)} {current : L → Signature A} {result : FamilyAlgebra current}
    (tape : Tape initial result) : tape.AddedLabels → Signature A :=
  match tape with
  | .start => noRules
  | .append past added _ => labels past.addedRules added

def grouping {L : Type (u+1)} {current : L → Signature A} {result : FamilyAlgebra current}
    (tape : Tape initial result) : LabelIso current (labels operations tape.addedRules) :=
  match tape with
  | .start => includeEmpty operations
  | .append past added _ => (past.grouping.appendLabels added).thenIso
      (LabelIso.associate operations past.addedRules added)

variable {L : Type (u+1)} {current : L → Signature A} {result : FamilyAlgebra current} (tape : Tape initial result)

theorem grouping_seed (i : I) : tape.grouping.into.label (tape.labelMap.label i) = Sum.inl i := by
  induction tape with
  | start => rfl
  | append past added _ earlier =>
    change (LabelIso.associate operations past.addedRules added).into.label
      (Sum.inl (past.grouping.into.label (past.labelMap.label i))) = Sum.inl i
    rw [earlier]
    rfl

variable (installed : Installation operations tape.addedRules initial)

/-- Compare the actual finite tape with one ordinal completion of its
    literal combined new block. The matching names are generated by
    the tape itself. -/
def combinedIso : Iso result.carrier.total installed.algebra.carrier.total :=
  groupedIso tape tape.addedRules installed tape.grouping tape.grouping_seed

theorem combinedIso_seed :
    tape.seed.val.thenMap (tape.combinedIso installed).forward = installed.seedMove.val :=
  groupedIso_seed tape tape.addedRules installed tape.grouping tape.grouping_seed


theorem combinedIso_reads (i : Sum I tape.AddedLabels) {degree : Nat}
    (point : ((labels operations tape.addedRules i).input.obj result.carrier).total.At degree) :
    (tape.combinedIso installed).forward.apply (((tape.grouping.model result).operation i).val.apply point) =
      ((read (labels operations tape.addedRules) installed.algebra).operation i).val.apply
        (((labels operations tape.addedRules i).input.map
          ((groupedSource tape tape.addedRules tape.grouping tape.grouping_seed).compare
            (groupedTarget tape.addedRules installed))).val.apply point) :=
  groupedIso_reads tape tape.addedRules installed tape.grouping tape.grouping_seed i point

theorem combinedIso_guard (i : Sum I tape.AddedLabels) {degree : Nat}
    (point : ((labels operations tape.addedRules i).guard.obj result.carrier).total.At degree) :
    (tape.combinedIso installed).forward.apply (((labels operations tape.addedRules i).boundary result.carrier).val.apply point) =
      ((labels operations tape.addedRules i).boundary installed.algebra.carrier).val.apply
        (((labels operations tape.addedRules i).guard.map
          ((groupedSource tape tape.addedRules tape.grouping tape.grouping_seed).compare
            (groupedTarget tape.addedRules installed))).val.apply point) :=
  (groupedSource tape tape.addedRules tape.grouping tape.grouping_seed).compare_guard
    (groupedTarget tape.addedRules installed) i point

/-- Comparison through any other actual completion of the combined
    block gives the same canonical map from the successive tape. -/
theorem combinedIso_through (next : Installation operations tape.addedRules initial) :
    (tape.combinedIso installed).forward.thenMap
        ((groupedTarget tape.addedRules installed).iso (groupedTarget tape.addedRules next)).forward =
      (tape.combinedIso next).forward :=
  congrArg Subtype.val ((groupedSource tape tape.addedRules tape.grouping tape.grouping_seed).compare_comp
    (groupedTarget tape.addedRules installed) (groupedTarget tape.addedRules next))

end Tape
end
end NatCubical.Glue.Sections.SignatureNativeIndexedBlockTape
