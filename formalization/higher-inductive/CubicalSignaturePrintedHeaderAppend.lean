import CubicalSignatureSparseWrittenDomains

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedHeaderAppend

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open OrdinalRawCompiler (Position)
open LedgerIteration
open AppendConstruction

universe m

variable {Label Var Token Left Right : Type m} {n k : Nat}
  [DecidableEq Var] [DecidableEq Token] [DecidableEq Left] [DecidableEq Right]

def oldPosition (count : Nat) (position : Position.{m} n) : Position.{m} (n + count) :=
  ULift.up (position.down.castAdd count)

def newPosition (count : Nat) (position : Position.{m} k) : Position.{m} (count + k) :=
  ULift.up (position.down.natAdd count)

/-- Independent printed namespaces remain disjoint, with old and
    fresh constructor roots embedded in one executable ordinal table. -/
def append (first : Header Label Var Token Left n) (next : Header Label Var Token Right k) :
    Header Label Var Token (Left ⊕ Right) (n + k) where
  labels position := Fin.addCases (fun i => Sum.inl (first.labels (ULift.up i)))
    (fun i => Sum.inr (next.labels (ULift.up i))) position.down
  declarations position := Fin.addCases (fun i => first.declarations (ULift.up i))
    (fun i => next.declarations (ULift.up i)) position.down

variable (first : Header Label Var Token Left n) (next : Header Label Var Token Right k)

omit [DecidableEq Var] [DecidableEq Token] [DecidableEq Left] [DecidableEq Right] in
theorem old_label (root : Position.{m} n) :
    (append first next).labels (oldPosition k root) = Sum.inl (first.labels root) :=
  by simp [append, oldPosition, Fin.addCases_left]

omit [DecidableEq Var] [DecidableEq Token] [DecidableEq Left] [DecidableEq Right] in
theorem new_label (root : Position.{m} k) :
    (append first next).labels (newPosition n root) = Sum.inr (next.labels root) :=
  by simp [append, newPosition, Fin.addCases_right]

omit [DecidableEq Var] [DecidableEq Token] [DecidableEq Left] [DecidableEq Right] in
theorem old_profile (root : Position.{m} n) :
    (append first next).declarations (oldPosition k root) = first.declarations root :=
  by simp [append, oldPosition, Fin.addCases_left]

omit [DecidableEq Var] [DecidableEq Token] [DecidableEq Left] [DecidableEq Right] in
theorem new_profile (root : Position.{m} k) :
    (append first next).declarations (newPosition n root) = next.declarations root :=
  by simp [append, newPosition, Fin.addCases_right]

private theorem lookup_append {Symbol Address : Type m} [DecidableEq Symbol] (symbol : Symbol)
    (front back : Bindings Symbol Address) :
    Bindings.lookup symbol (front ++ back) =
      (Bindings.lookup symbol front).or (Bindings.lookup symbol back) := by
  induction front with
  | nil => rfl
  | cons first tail ih =>
    rcases first with ⟨name, address⟩
    by_cases matchName : symbol = name <;> simp [Bindings.lookup, matchName, ih]

private theorem lookup_left {A B : Type m} (embed : A → B) (name : Left) (bindings : Bindings Left A) :
    Bindings.lookup (Sum.inl name : Left ⊕ Right)
      (bindings.map fun entry => (Sum.inl entry.1, embed entry.2)) =
      (Bindings.lookup name bindings).map embed := by
  induction bindings with
  | nil => rfl
  | cons entry remaining ih =>
    rcases entry with ⟨key, value⟩
    by_cases matchName : name = key <;> simp [Bindings.lookup, matchName, ih]

private theorem lookup_left_away {A B : Type m} (embed : A → B) (name : Left) (bindings : Bindings Right A) :
    Bindings.lookup (Sum.inl name : Left ⊕ Right)
      (bindings.map fun entry => (Sum.inr entry.1, embed entry.2)) = none := by
  induction bindings with
  | nil => rfl
  | cons entry remaining ih =>
    rcases entry with ⟨key, value⟩
    simp [Bindings.lookup, ih]

private theorem lookup_right {A B : Type m} (embed : A → B) (name : Right) (bindings : Bindings Right A) :
    Bindings.lookup (Sum.inr name : Left ⊕ Right)
      (bindings.map fun entry => (Sum.inr entry.1, embed entry.2)) =
      (Bindings.lookup name bindings).map embed := by
  induction bindings with
  | nil => rfl
  | cons entry remaining ih =>
    rcases entry with ⟨key, value⟩
    by_cases matchName : name = key <;> simp [Bindings.lookup, matchName, ih]

private theorem lookup_right_away {A B : Type m} (embed : A → B) (name : Right) (bindings : Bindings Left A) :
    Bindings.lookup (Sum.inr name : Left ⊕ Right)
      (bindings.map fun entry => (Sum.inl entry.1, embed entry.2)) = none := by
  induction bindings with
  | nil => rfl
  | cons entry remaining ih =>
    rcases entry with ⟨key, value⟩
    simp [Bindings.lookup, ih]

omit [DecidableEq Var] [DecidableEq Token] [DecidableEq Left] [DecidableEq Right] in
private theorem bindings_append :
    Bindings.numbered (append first next).labels id =
      ((Bindings.numbered first.labels id).map fun entry => (Sum.inl entry.1, oldPosition k entry.2)) ++
      ((Bindings.numbered next.labels id).map fun entry => (Sum.inr entry.1, newPosition n entry.2)) := by
  simp only [Bindings.numbered, List.map_ofFn]
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext index
    exact Prod.ext (old_label first next (ULift.up index)) rfl
  · apply congrArg List.ofFn
    funext index
    exact Prod.ext (new_label first next (ULift.up index)) rfl

/-- Exact qualified name resolution, including unresolved old names. -/
theorem old_lookup (name : Left) :
    (append first next).lower.table.names.lookup (.inl name) =
      (first.lower.table.names.lookup name).map (oldPosition k) := by
  change Bindings.lookup (.inl name) (Bindings.numbered (append first next).labels id) =
    (Bindings.lookup name (Bindings.numbered first.labels id)).map (oldPosition k)
  rw [bindings_append, lookup_append, lookup_left, lookup_left_away]
  cases Bindings.lookup name (Bindings.numbered first.labels id) <;> rfl

theorem new_lookup (name : Right) :
    (append first next).lower.table.names.lookup (.inr name) =
      (next.lower.table.names.lookup name).map (newPosition n) := by
  change Bindings.lookup (.inr name) (Bindings.numbered (append first next).labels id) =
    (Bindings.lookup name (Bindings.numbered next.labels id)).map (newPosition n)
  rw [bindings_append, lookup_append, lookup_right_away, lookup_right]
  rfl

set_option hygiene false in
local notation "Joined" => (append first next).lower.table

theorem old_table :
    first.lower.table = HeaderInclusion.table (target := Joined) first.lower.table.names (oldPosition k) := by
  change ProfileCompiler.Table.mk first.lower.table.names _ = ProfileCompiler.Table.mk first.lower.table.names _
  apply congrArg (ProfileCompiler.Table.mk first.lower.table.names)
  funext root
  exact congrArg (fun profile => (profile.lower ([] : Bindings Var PEmpty)).written)
    (old_profile first next root).symm

theorem new_table :
    next.lower.table = HeaderInclusion.table (target := Joined) next.lower.table.names (newPosition n) := by
  change ProfileCompiler.Table.mk next.lower.table.names _ = ProfileCompiler.Table.mk next.lower.table.names _
  apply congrArg (ProfileCompiler.Table.mk next.lower.table.names)
  funext root
  exact congrArg (fun profile => (profile.lower ([] : Bindings Var PEmpty)).written)
    (new_profile first next root).symm

/-- The original whole partially defined lookup is certified into
    the actual joined printed table, with unchanged external tapes. -/
def oldInclusion : RawInclusion first.lower.table Joined :=
  RawInclusion.retagSource (old_table first next).symm
    (HeaderInclusion.rawInclusion first.lower.table.names (oldPosition k) Sum.inl (old_lookup first next))

def newInclusion : RawInclusion next.lower.table Joined :=
  RawInclusion.retagSource (new_table first next).symm
    (HeaderInclusion.rawInclusion next.lower.table.names (newPosition n) Sum.inr (new_lookup first next))

/-- Raw lookup retains the original selected operation including
    its dependent external choice and every operand slot. -/
theorem old_raw_lookup (label : Left) (tape : List Token) :
    (Joined).rawLookup (Sum.inl label, tape) =
      (first.lower.table.rawLookup (label, tape)).map (oldInclusion first next).apply := by
  have spell := RawInclusion.retag_name (old_table first next).symm
    (HeaderInclusion.rawInclusion (target := Joined) first.lower.table.names (oldPosition k) Sum.inl (old_lookup first next))
  have found := (oldInclusion first next).lookup (label, tape)
  change (Joined).rawLookup ((oldInclusion first next).name (label, tape)) = _ at found
  exact (congrArg (Joined).rawLookup (congrFun spell (label, tape))).symm.trans found

theorem new_raw_lookup (label : Right) (tape : List Token) :
    (Joined).rawLookup (Sum.inr label, tape) =
      (next.lower.table.rawLookup (label, tape)).map (newInclusion first next).apply := by
  have spell := RawInclusion.retag_name (new_table first next).symm
    (HeaderInclusion.rawInclusion (target := Joined) next.lower.table.names (newPosition n) Sum.inr (new_lookup first next))
  have found := (newInclusion first next).lookup (label, tape)
  change (Joined).rawLookup ((newInclusion first next).name (label, tape)) = _ at found
  exact (congrArg (Joined).rawLookup (congrFun spell (label, tape))).symm.trans found

section Checked

variable {J : SortCategory.{m,m}} (sorts : Names Label J.Obj)
  (old : ProfileCompiler.Table.Checked sorts first.lower.table)
  (fresh : ProfileCompiler.Table.Checked sorts next.lower.table)

private theorem oldDeclaration (root : Position.{m} n) :
    (Joined).declare (oldPosition k root) = first.lower.table.declare root :=
  congrArg (fun profile => (profile.lower ([] : Bindings Var PEmpty)).written) (old_profile first next root)

private theorem newDeclaration (root : Position.{m} k) :
    (Joined).declare (newPosition n root) = next.lower.table.declare root :=
  congrArg (fun profile => (profile.lower ([] : Bindings Var PEmpty)).written) (new_profile first next root)

/-- Combine checked headers from the two original source runs. -/
def checked : ProfileCompiler.Table.Checked sorts Joined where
  declarations position := Fin.addCases (motive := fun i =>
    Written.Checked sorts ((Joined).declare (ULift.up i)) (Prefix.empty J))
    (fun i => (oldDeclaration first next (ULift.up i)).symm ▸ old.declarations (ULift.up i))
    (fun i => (newDeclaration first next (ULift.up i)).symm ▸ fresh.declarations (ULift.up i))
    position.down

theorem checked_exact :
    ProfileCompiler.Table.check sorts Joined Assembly.classical = some (checked first next sorts old fresh) :=
  ProfileCompiler.Table.check_replay sorts Joined Assembly.classical Assembly.classical_complete
    (checked first next sorts old fresh)

/-- Run the finite header reader on the concatenated ordinal roots
    and the actual branch layouts generated from their written syntax. -/
def readHeader : Option (FiniteRawScope.ReadHeader sorts Joined) :=
  let header := (append first next).lower
  FiniteRawScope.readHeader sorts (AdaptiveGuards.ArityLayout.cover (ConstructorOperands.Layout.ordinal (n+k)))
    (fun root => (header.declarations root).layouts.covers)

theorem readHeader_exact :
    (readHeader first next sorts).map FiniteRawScope.ReadHeader.checked =
      some (checked first next sorts old fresh) :=
  (FiniteRawScope.readHeader_exact sorts _ _).trans (checked_exact first next sorts old fresh)

omit [DecidableEq Var] [DecidableEq Token] [DecidableEq Left] [DecidableEq Right] in
private theorem checked_unique {A B : Type m} {table : ProfileCompiler.Table Label Var Token A B}
    (before after : ProfileCompiler.Table.Checked sorts table) : before = after :=
  Option.some.inj ((ProfileCompiler.Table.check_replay sorts table Assembly.classical Assembly.classical_complete before).symm.trans
    (ProfileCompiler.Table.check_replay sorts table Assembly.classical Assembly.classical_complete after))

omit [DecidableEq Var] [DecidableEq Token] [DecidableEq Left] [DecidableEq Right] in
private theorem retag_cancel {A B H K : Type m}
    {before after : ProfileCompiler.Table Label Var Token A B} {target : ProfileCompiler.Table Label Var Token H K}
    (same : before = after) (inclusion : RawInclusion after target) :
    (inclusion.retagSource same.symm).retagSource same = inclusion := by
  cases same
  rfl

/-- This certificate is derived from the actual printed append. It
    licenses existing exact context and signed-law reindexing. -/
theorem oldAgreement :
    HeaderInclusion.Agreement old (checked first next sorts old fresh) (oldPosition k) Sum.inl
      first.lower.table.names (old_lookup first next) (oldInclusion first next) where
  tableEq := old_table first next
  headerEq := checked_unique sorts _ _
  rawEq := retag_cancel (old_table first next) _

theorem newAgreement :
    HeaderInclusion.Agreement fresh (checked first next sorts old fresh) (newPosition n) Sum.inr
      next.lower.table.names (new_lookup first next) (newInclusion first next) where
  tableEq := new_table first next
  headerEq := checked_unique sorts _ _
  rawEq := retag_cancel (new_table first next) _

end Checked

section Sparse

open NumericWrittenBody.SparseWrittenDomains (TextModule)

variable [DecidableEq Label] {S : DirectedStages.{m}}
  (raw : NumericSortCompiler.Table Label)
  (chain : ∀ bounded laws, DiagramChain.{m,m,m,m} S ((raw.restore bounded).category laws))
  {oldText : TextModule (Label := Label) (Var := Var) (Token := Token) (Root := Left)}
  {newText : TextModule (Label := Label) (Var := Var) (Token := Token) (Root := Right)}

/-- Independently accepted sparse numeric compilations produce a
    successful actual finite joined header read and both semantic
    inclusions. No comparisons of independently supplied profiles
    or old constructor bodies are premises. -/
theorem sparse_header_append
    (oldRun : raw.Resolved (oldText.resolve first raw) chain)
    (newRun : raw.Resolved (newText.resolve next raw) chain) :
    ∃ joined : FiniteRawScope.ReadHeader (J := (raw.restore oldRun.bounded).category oldRun.law)
        (raw.restore oldRun.bounded).sortReader Joined,
      readHeader (J := (raw.restore oldRun.bounded).category oldRun.law) first next (raw.restore oldRun.bounded).sortReader = some joined ∧
      HeaderInclusion.Agreement oldRun.compiled.headers joined.checked (oldPosition k) Sum.inl
        first.lower.table.names (old_lookup first next) (oldInclusion first next) ∧
      HeaderInclusion.Agreement
        (show ProfileCompiler.Table.Checked (J := (raw.restore oldRun.bounded).category oldRun.law)
          (raw.restore oldRun.bounded).sortReader next.lower.table from newRun.compiled.headers)
        joined.checked (newPosition n) Sum.inr next.lower.table.names (new_lookup first next) (newInclusion first next) := by
  let sorts := (raw.restore oldRun.bounded).sortReader
  let fresh : ProfileCompiler.Table.Checked (J := (raw.restore oldRun.bounded).category oldRun.law) sorts next.lower.table :=
    newRun.compiled.headers
  have found := readHeader_exact (J := (raw.restore oldRun.bounded).category oldRun.law) first next sorts oldRun.compiled.headers fresh
  obtain ⟨actual, run, same⟩ := Option.map_eq_some_iff.mp found
  exact ⟨actual, run,
    same.symm ▸ oldAgreement (J := (raw.restore oldRun.bounded).category oldRun.law) first next sorts oldRun.compiled.headers fresh,
    same.symm ▸ newAgreement (J := (raw.restore oldRun.bounded).category oldRun.law) first next sorts oldRun.compiled.headers fresh⟩

end Sparse

section Unqualified

variable (extra : Header Label Var Token Left k)

/-- The same printed namespace may be reused with earlier entries
    taking precedence. This applies to bodies that use unqualified
    labels and still preserves all original successful root reads. -/
def unqualified : Header Label Var Token Left (n+k) where
  labels root := Sum.elim id id ((append first extra).labels root)
  declarations := (append first extra).declarations

omit [DecidableEq Var] [DecidableEq Token] [DecidableEq Left] [DecidableEq Right] in
private theorem unqualified_bindings :
    Bindings.numbered (unqualified first extra).labels id =
      ((Bindings.numbered first.labels id).map fun entry => (entry.1, oldPosition k entry.2)) ++
      ((Bindings.numbered extra.labels id).map fun entry => (entry.1, newPosition n entry.2)) := by
  simp only [Bindings.numbered, List.map_ofFn]
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    exact Prod.ext (congrArg (Sum.elim id id) (old_label first extra (ULift.up i))) rfl
  · apply congrArg List.ofFn
    funext i
    exact Prod.ext (congrArg (Sum.elim id id) (new_label first extra (ULift.up i))) rfl

private theorem lookup_address_map {A B : Type m} (embed : A → B) (name : Left) (bindings : Bindings Left A) :
    Bindings.lookup name (bindings.map fun entry => (entry.1, embed entry.2)) =
      (Bindings.lookup name bindings).map embed := by
  induction bindings with
  | nil => rfl
  | cons entry remaining ih =>
    rcases entry with ⟨key, value⟩
    by_cases chosen : name = key <;> simp [Bindings.lookup, chosen, ih]

theorem unqualified_lookup (name : Left) :
    (unqualified first extra).lower.table.names.lookup name =
      ((first.lower.table.names.lookup name).map (oldPosition k)).or
        ((extra.lower.table.names.lookup name).map (newPosition n)) := by
  change Bindings.lookup name (Bindings.numbered (unqualified first extra).labels id) =
    ((Bindings.lookup name (Bindings.numbered first.labels id)).map (oldPosition k)).or
      ((Bindings.lookup name (Bindings.numbered extra.labels id)).map (newPosition n))
  rw [unqualified_bindings, lookup_append, lookup_address_map, lookup_address_map]

theorem unqualified_old_stable {name : Left} {root} (found : first.lower.table.names.lookup name = some root) :
    (unqualified first extra).lower.table.names.lookup name = some (oldPosition k root) := by
  rw [unqualified_lookup, found]
  rfl

private theorem lookup_present {A : Type m} (name : Left) (bindings : Bindings Left A) :
    (Bindings.lookup name bindings).isSome ↔ name ∈ bindings.map Prod.fst := by
  induction bindings with
  | nil => simp [Bindings.lookup]
  | cons entry remaining ih =>
    rcases entry with ⟨key, value⟩
    by_cases chosen : name = key <;> simp [Bindings.lookup, chosen, ih]

/-- Check the actual finite name lists for cross-block collisions. -/
def freshNames : Bool :=
  (List.ofFn fun i => first.labels (ULift.up i)).all fun name =>
    (extra.lower.table.names.lookup name).isNone

private theorem oldPresent (name : Left) :
    (first.lower.table.names.lookup name).isSome ↔ name ∈ List.ofFn (fun i => first.labels (ULift.up i)) := by
  change (Bindings.lookup name (Bindings.numbered first.labels id)).isSome ↔ _
  rw [lookup_present]
  simp only [Bindings.numbered, List.map_ofFn]
  rfl

private theorem roots_disjoint (before : Position.{m} n) (after : Position.{m} k) :
    oldPosition k before ≠ newPosition n after := by
  intro equal
  have same := congrArg (fun position : Position.{m} (n+k) => position.down.val) equal
  change before.down.val = n + after.down.val at same
  have valid := before.down.isLt
  omega

/-- For unqualified names the decidable collision test holds exactly
    when every actual fresh successful lookup keeps its fresh root. -/
theorem freshNames_iff :
    freshNames first extra ↔ ∀ name root, extra.lower.table.names.lookup name = some root →
      (unqualified first extra).lower.table.names.lookup name = some (newPosition n root) := by
  unfold freshNames
  rw [List.all_eq_true]
  constructor
  · intro disjoint name root found
    rw [unqualified_lookup, found]
    cases oldRead : first.lower.table.names.lookup name with
    | none => rfl
    | some before =>
      have old : (first.lower.table.names.lookup name).isSome := by rw [oldRead]; exact rfl
      have blocked := disjoint name ((oldPresent first name).mp old)
      rw [found] at blocked
      cases blocked
  · intro guarantee name member
    cases found : extra.lower.table.names.lookup name with
    | none => rfl
    | some fresh =>
      have old := (oldPresent first name).mpr member
      let before := (first.lower.table.names.lookup name).get old
      have prior := (Option.some_get old).symm
      have consistent := (unqualified_old_stable first extra prior).symm.trans (guarantee name fresh found)
      exact (roots_disjoint before fresh (Option.some.inj consistent)).elim

end Unqualified

namespace Example

open ConstructorCharts

private def sorts : Names Unit UnboundedProfile.sorts.Obj where
  lookup _ := some ()
  denotes _ i := () = i
  exact _ _ := ⟨Option.some.inj, congrArg some⟩

private def sample (isNew : Bool) : Header Unit Unit Bool String 1 where
  labels _ := "cell"
  declarations _ :=
    .external 1 (fun _ => isNew) fun _ =>
      .product 1 (fun _ => ()) (fun _ => .literal () (if isNew then 1 else 0))
        (.result (.fromArgument () 1))

set_option maxRecDepth 4096 in
/-- The same written name at different roots has distinct external
    tapes and computed profiles after qualification. Each missing
    tape still fails in its own original namespace. -/
theorem qualified_profiles :
    (readHeader (J := UnboundedProfile.sorts) (sample false) (sample true) sorts).map
      (fun result => [(Sum.inl "cell", [false]), (Sum.inl "cell", [true]),
          (Sum.inr "cell", [true]), (Sum.inr "cell", [false])].map fun text =>
        (result.checked.names.lookup text).map fun op => (result.checked.signature.head op).cube) =
      some [some 1, none, some 2, none] := by rfl

/-- Choosing the same unqualified spelling would keep the old root
    and is detected as a collision for fresh imports. -/
theorem detects_unqualified_collision :
    freshNames (sample false) (sample true) = false ∧
      (unqualified (sample false) (sample true)).lower.table.names.lookup "cell" = some (ULift.up 0) :=
  ⟨rfl, rfl⟩

end Example

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrintedRawCompiler.PrintedHeaderAppend
