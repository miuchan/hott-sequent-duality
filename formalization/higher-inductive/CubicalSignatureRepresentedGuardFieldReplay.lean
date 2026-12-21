import CubicalSignatureOutputDomainLicensing
import CubicalSignatureInferredDomainPlanReindex

namespace NatCubical.Glue.Sections.SignatureRepresentedGuardFieldReplay

open BoundSides (CubeSub)
open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureInferredParameters (Labels PrefixState Trace Classifies)
open SignatureInferredDomainGuards (Field Reifies Selection Plan prefixNames select select_replay)
open SignatureInferredDomainPlanReindex (NamedTable carryField carryReifies carryPlan Fields fields_of_iff)

universe m u

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root RootLabel : Type m}
  {profile : J.Obj × Nat}

/-- A field instruction writes a variable name and its required
observation grade, leaving resolution to the reached parameter prefix. -/
inductive FieldSource (J : SortCategory.{m,m}) (VarLabel : Type m) (profile : J.Obj × Nat) where
  | free
  | earlier (token : VarLabel) (grade : J.Obj × Nat)
      (project : J.Hom profile.1 grade.1) (restriction : CubeSub profile.2 grade.2)

abbrev Policy (J : SortCategory.{m,m}) (VarLabel : Type m) :=
  PrefixState J VarLabel → Nat → (profile : J.Obj × Nat) → Option (FieldSource J VarLabel profile)

variable (table : Table SortLabel VarLabel Token Root RootLabel)
  (scope : PrefixState J VarLabel)

abbrev CheckedField := {field : Field table profile // field.IsFreeOrEarlier scope}

abbrev slotGrade (slot : scope.prior.arity.scope.Variable) : J.Obj × Nat :=
  (scope.prior.arity.scope.sort slot, scope.prior.arity.scope.cube slot)

variable {scope}

def earlierField (token : VarLabel) {grade : J.Obj × Nat} (project : J.Hom profile.1 grade.1)
    (restriction : CubeSub profile.2 grade.2) (slot : scope.prior.arity.scope.Variable)
    (reached : (prefixNames scope).lookup token = some slot) (same : slotGrade scope slot = grade) :
    CheckedField (profile := profile) table scope :=
  let arrow : J.Hom profile.1 (scope.prior.arity.scope.sort slot) := cast (congrArg (J.Hom profile.1) (congrArg Prod.fst same).symm) project
  let face : CubeSub profile.2 (scope.prior.arity.scope.cube slot) := cast (congrArg (CubeSub profile.2) (congrArg Prod.snd same).symm) restriction
  ⟨Field.fromEarlier scope slot token arrow face,
    .earlier slot token ((prefixNames scope).exact token slot |>.mp reached) arrow face⟩

/-- Deterministic lookup checks the actual typed name and grade. A
wrong or forward reference fails when the retained field is visited. -/
def read (sortEq : DecidableEq J.Obj) (scope : PrefixState J VarLabel) :
    FieldSource J VarLabel profile → Option (CheckedField (profile := profile) table scope)
  | .free => some ⟨.free, .free⟩
  | .earlier token grade project restriction =>
    letI := sortEq
    ((prefixNames scope).lookup token).attach.bind fun selected =>
      if same : slotGrade scope selected.val = grade then
        some (earlierField table token project restriction selected.val selected.property same)
      else none

theorem read_earlier (sortEq : DecidableEq J.Obj)
    (token : VarLabel) {grade : J.Obj × Nat} (project : J.Hom profile.1 grade.1)
    (restriction : CubeSub profile.2 grade.2) (slot : scope.prior.arity.scope.Variable)
    (reached : (prefixNames scope).lookup token = some slot) (same : slotGrade scope slot = grade) :
    read table sortEq scope (.earlier token grade project restriction) =
      some (earlierField table token project restriction slot reached same) := by
  unfold read
  dsimp only
  rw [Option.attach_eq_some _ ⟨slot, reached⟩, Option.bind_some, dite_eq_left same]

theorem read_unknown (sortEq : DecidableEq J.Obj)
    (token : VarLabel) {grade : J.Obj × Nat} (project : J.Hom profile.1 grade.1)
    (restriction : CubeSub profile.2 grade.2)
    (missing : (prefixNames scope).lookup token = none) :
    read table sortEq scope (.earlier token grade project restriction) = none := by
  simp [read, missing]

theorem read_wrong_grade (sortEq : DecidableEq J.Obj)
    (token : VarLabel) {grade : J.Obj × Nat} (project : J.Hom profile.1 grade.1)
    (restriction : CubeSub profile.2 grade.2) (slot : scope.prior.arity.scope.Variable)
    (reached : (prefixNames scope).lookup token = some slot) (different : slotGrade scope slot ≠ grade) :
    read table sortEq scope (.earlier token grade project restriction) = none := by
  unfold read
  dsimp only
  rw [Option.attach_eq_some _ ⟨slot, reached⟩, Option.bind_some, dite_eq_right different]

variable (sortEq : DecidableEq J.Obj) (policy : Policy J VarLabel) {Γ : Context.{u}}

def writtenField (scope : PrefixState J VarLabel) (index : Nat) (profile : J.Obj × Nat) :
    Option (CheckedField (profile := profile) table scope) :=
  (policy scope index profile).bind (read table sortEq scope)

/-- The reifier is the graph of the local written selector. Actual
lexical erasure and retention are checked by the parameter trace. -/
def reifies : Reifies (J := J) table Γ :=
  fun scope index _ _ profile field => (writtenField table sortEq policy scope index profile).map Subtype.val = some field

theorem supported (scope : PrefixState J VarLabel) (index : Nat) (value : Value Γ) (core : Synthesized Γ)
    {profile : J.Obj × Nat} {field : Field table profile}
    (selected : reifies table sortEq policy scope index value core profile field) :
    field.IsFreeOrEarlier scope := by
  obtain ⟨packet, _, same⟩ := Option.map_eq_some_iff.mp selected
  exact same ▸ packet.property

/-- The actual domain selector and the deterministic written reader
have exactly the same field output, including rejection. -/
theorem selected_exact (scope : PrefixState J VarLabel) (index : Nat) (value : Value Γ)
    (core : Synthesized Γ) (profile : J.Obj × Nat) :
    (select (reifies table sortEq policy) scope index value core profile).map Subtype.val =
      (writtenField table sortEq policy scope index profile).map Subtype.val := by
  cases found : writtenField table sortEq policy scope index profile with
  | none =>
    have missing : ¬ Nonempty (Selection (reifies table sortEq policy) scope index value core profile) := by
      rintro ⟨field⟩
      have got := field.property.1
      change (writtenField table sortEq policy scope index profile).map Subtype.val = some field.val at got
      rw [found] at got
      cases got
    unfold select
    rw [dite_eq_right missing]
    rfl
  | some field =>
    let chosen : Selection (reifies table sortEq policy) scope index value core profile :=
      ⟨field.val, congrArg (Option.map Subtype.val) found, fun other observed =>
        (Option.some.inj ((show _ = some other from observed).symm.trans
          (congrArg (Option.map Subtype.val) found)))⟩
    rw [select_replay (reifies table sortEq policy) chosen]
    rfl

section AcrossTable

variable {oldTable : NamedTable SortLabel VarLabel Token} (same : oldTable = ⟨Root, RootLabel, table⟩)
  {Δ : Context.{u}}

theorem reifies_across_iff (reached : PrefixState J VarLabel) (index : Nat)
    (oldValue : Value Γ) (nextValue : Value Δ) (oldCore : Synthesized Γ) (nextCore : Synthesized Δ)
    (grade : J.Obj × Nat) (field : Field table grade) :
    carryReifies same (reifies oldTable.2.2 sortEq policy) reached index oldValue oldCore grade field ↔
      reifies table sortEq policy reached index nextValue nextCore grade field := by
  cases same
  rfl

/-- The actual selected field commutes with the equality of written
tables, including selections referring to earlier named slots. -/
theorem selected_across (reached : PrefixState J VarLabel) (index : Nat)
    (oldValue : Value Γ) (nextValue : Value Δ) (oldCore : Synthesized Γ) (nextCore : Synthesized Δ)
    (grade : J.Obj × Nat) :
    ((select (reifies oldTable.2.2 sortEq policy) reached index oldValue oldCore grade).map Subtype.val).map
      (carryField same) =
      (select (reifies table sortEq policy) reached index nextValue nextCore grade).map Subtype.val := by
  rw [selected_exact, selected_exact]
  cases same
  cases writtenField table sortEq policy reached index grade <;> rfl

variable {sorts : Names SortLabel J.Obj} {labels : Labels VarLabel}
  {before : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) Γ}
  {after : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) Δ}
  {oldKeep : Nat → Synthesized Γ → Bool} {nextKeep : Nat → Synthesized Δ → Bool}
  {oldLocals : List (Value Γ)} {nextLocals : List (Value Δ)}
  {reached : PrefixState J VarLabel} {indices : List Nat}
  {accepted : Trace labels sorts before oldKeep oldLocals reached indices}

/-- All actual retained fields replay for this policy, with the same
constraints on the earlier prefix and no premise about omitted locals. -/
theorem fields_across
    (replayed : SignatureInferredParameters.Reindex.Replay after nextKeep nextLocals accepted)
    (original : Plan (reifies oldTable.2.2 sortEq policy) accepted) :
    Fields (newReifies := reifies table sortEq policy) replayed (carryPlan same original) := by
  apply fields_of_iff
  intro scope index oldValue nextValue oldCore nextCore _ _ _ _ _ _ grade field
  exact reifies_across_iff table sortEq policy same scope index oldValue nextValue oldCore nextCore grade field

end AcrossTable

namespace EarlierExample

variable {J : SortCategory.{0,0}} (table : Table Nat Nat Nat Nat Nat)
  (sortEq : DecidableEq J.Obj) (sort : J.Obj)

def examplePolicy : Policy J Nat := fun _ index grade =>
  if index = 0 then some .free
  else if index = 1 then
    letI := sortEq
    if same : grade = (sort, 0) then
      some (same.symm ▸ .earlier 0 (sort, 0) (J.id sort) CubeSub.identity)
    else none
  else none

private abbrev reached : PrefixState J Nat := PrefixState.empty.extend Labels.numeric 0 (sort, 0)

/-- The second field preserves a written constraint referencing the
actual first slot, while that name is rejected before it is bound. -/
theorem takes_earlier {Γ : Context.{u}} (value : Value Γ) (core : Synthesized Γ) :
    (select (reifies table sortEq (examplePolicy sortEq sort)) (reached sort) 1 value core (sort, 0)).map Subtype.val =
      some (.index sort 0 (J.id sort) CubeSub.identity (.var 0)) := by
  rw [selected_exact]
  have query : examplePolicy sortEq sort (reached sort) 1 (sort, 0) =
      some (.earlier 0 (sort, 0) (J.id sort) CubeSub.identity) := by
    simp [examplePolicy]
  unfold writtenField
  rw [query, Option.bind_some]
  have lookup : (prefixNames (reached sort)).lookup 0 = some (.inr PUnit.unit) := rfl
  rw [read_earlier (scope := reached sort) (profile := (sort, 0)) table sortEq 0 (grade := (sort, 0))
    (J.id sort) CubeSub.identity (Sum.inr PUnit.unit) lookup rfl]
  rfl

theorem rejects_before_binding {Γ : Context.{u}} (value : Value Γ) (core : Synthesized Γ) :
    (select (reifies table sortEq (examplePolicy sortEq sort)) PrefixState.empty 1 value core (sort, 0)).map Subtype.val =
      none := by
  rw [selected_exact]
  have query : examplePolicy sortEq sort PrefixState.empty 1 (sort, 0) =
      some (.earlier 0 (sort, 0) (J.id sort) CubeSub.identity) := by
    simp [examplePolicy]
  unfold writtenField
  rw [query, Option.bind_some, read_unknown (scope := PrefixState.empty) (profile := (sort, 0))
    table sortEq 0 (grade := (sort, 0)) (J.id sort) CubeSub.identity rfl]
  rfl

end EarlierExample

end NatCubical.Glue.Sections.SignatureRepresentedGuardFieldReplay
