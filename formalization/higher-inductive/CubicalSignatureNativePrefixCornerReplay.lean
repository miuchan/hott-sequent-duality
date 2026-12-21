import CubicalSignatureNativePrefixCheckedBoundaries
import CubicalSignatureKaposiKovacsDisplayedReflexiveMethodSource
import CubicalSignatureNativePrefixSignedClockSystems

namespace NatCubical.Glue.Sections.SignatureNativePrefixCornerReplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixCheckedBoundaries (Clause LexicalAgree)
open SignatureLexicalTypeClosure (Value)
open SignatureSurface (MemberAt)
open SignatureLexicalChartReindex (observeMember MemberChart)
open SignatureNativeMixedRecipeCompiler (Decoded)
open SignatureNativePrefixSignedClockSystems (ClockCube face faces_disjoint)
open SignatureNativeGuardedCellFilling (pullFace)
open SignatureKaposiKovacsDisplayedReflexiveMethodSource.MethodSource (instDecidableEqRawTerm)

universe u v w z

noncomputable section

attribute [local instance] instDecidableEqRawTerm

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {declared : RawTerm} {read : CodeRead host site declared}

private theorem same_observation {scope : Scope.{u}} {first next : RawTerm}
    {lhs rhs : Value scope.total} (same : first = next)
    (oldCheck : RawTerm.elaborate host scope first = some lhs) (newCheck : RawTerm.elaborate host scope next = some rhs)
    {oldCode newCode : Map scope.total russellUniverse.{u}} {old : MemberAt oldCode} {new : MemberAt newCode}
    (oldRead : lhs.eraseCore = some (.member oldCode old)) (newRead : rhs.eraseCore = some (.member newCode new)) :
    observeMember old = observeMember new := by
  cases same
  have lexical := Option.some.inj (oldCheck.symm.trans newCheck)
  cases lexical
  have members := Option.some.inj (oldRead.symm.trans newRead)
  cases members
  rfl

variable (first next : Clause read)

/-- One written term checked at the same lexical scope has one complete
    decoded observation, regardless of which original face requests it. -/
theorem same_source (same : first.written = next.written) : LexicalAgree first next := by
  intro d name _ _
  exact congrArg (fun map => map.apply name)
    (same_observation same first.term.checked next.term.checked first.term.erased next.term.erased)

def Disjoint : Prop :=
  ∀ {d : Nat} (point : scope.base.At d), first.face.Holds point → next.face.Holds point → False

theorem of_disjoint (empty : Disjoint first next) : LexicalAgree first next :=
  fun name left right => (empty (scope.parameters.apply name) left right).elim

/-- Opposite signs of one coordinate are already disjoint over the
    original lexical external profile. -/
theorem opposite {n : Nat} (axis : Fin n) (clock : Map scope.base (ClockCube.{u} n))
    (left : first.face = pullFace (face axis false) clock) (right : next.face = pullFace (face axis true) clock) :
    Disjoint first next := by
  intro d point lower upper
  rw [left] at lower
  rw [right] at upper
  exact faces_disjoint axis (clock.apply point) lower upper

/-- The exact recheck of an original member on a chosen corner chart. -/
structure Replay {corner : Scope.{u}} (change : Map corner.total scope.total) (written : RawTerm)
    {code : Map scope.total russellUniverse.{u}} (original : MemberAt code) where
  value : Value corner.total
  checked : RawTerm.elaborate host corner written = some value
  code : Map corner.total russellUniverse.{u}
  member : MemberAt code
  erased : value.eraseCore = some (.member code member)
  chart : MemberChart change original member

/-- The original lexical overlap is covered by an actual common check.
    Both faces recheck the same term there and retain their original reads. -/
structure CommonCorner where
  corner : Scope.{u}
  change : Map corner.total scope.total
  covers : ∀ {d : Nat} (name : scope.total.At d), first.face.Holds (scope.parameters.apply name) →
    next.face.Holds (scope.parameters.apply name) → ∃ point : corner.total.At d, change.apply point = name
  source : RawTerm
  left : Replay (host := host) change source first.term.member
  right : Replay (host := host) change source next.term.member

variable {first next}

theorem CommonCorner.agreement (shared : CommonCorner first next) : LexicalAgree first next := by
  intro d name lower upper
  obtain ⟨point, found⟩ := shared.covers name lower upper
  have actual := same_observation rfl shared.left.checked shared.right.checked shared.left.erased shared.right.erased
  have reads : shared.change.thenMap (observeMember first.term.member) =
      shared.change.thenMap (observeMember next.term.member) :=
    shared.left.chart.observed.symm.trans (actual.trans shared.right.chart.observed)
  exact (congrArg (observeMember first.term.member).apply found.symm).trans
    ((congrArg (fun map => map.apply point) reads).trans (congrArg (observeMember next.term.member).apply found))

inductive Evidence (first next : Clause read) where
  | disjoint : Disjoint first next → Evidence first next
  | replayed : CommonCorner first next → Evidence first next

theorem Evidence.agreement {first next : Clause read} : Evidence first next → LexicalAgree first next
  | .disjoint known => of_disjoint first next known
  | .replayed known => known.agreement

variable (select : ∀ first next : Clause read, Option (Evidence first next))

/-- Identical terms in the original scope are resolved by the actual
    check. Other corners use a covered recheck or a disjointness proof. -/
def checkPair (first next : Clause read) : Option (PLift (LexicalAgree first next)) :=
  if same : first.written = next.written then some ⟨same_source first next same⟩
  else (select first next).map fun evidence => ⟨evidence.agreement⟩

abbrev Available (first next : Clause read) := first.written = next.written ∨ (select first next).isSome

theorem pair_exact (first next : Clause read) : (checkPair select first next).isSome ↔ Available select first next := by
  by_cases same : first.written = next.written
  · simp [checkPair, Available, same]
  · cases chosen : select first next <;> simp [checkPair, Available, same, chosen]

def against (first : Clause read) : (rest : List (Clause read)) →
    Option (PLift (∀ next ∈ rest, LexicalAgree first next))
  | [] => some ⟨fun _ none => (List.not_mem_nil none).elim⟩
  | head :: rest => do
      let corner ← checkPair select first head
      let tail ← against first rest
      let agrees : ∀ next ∈ head :: rest, LexicalAgree first next := by
        intro next found
        rcases List.mem_cons.mp found with rfl | inRest
        · exact corner.down
        · exact tail.down next inRest
      return ⟨agrees⟩

/-- Check every pair of the actual written clauses. The result supplies
    the lexical compatibility proof consumed by the guard compiler. -/
def check : (clauses : List (Clause read)) → Option (PLift (clauses.Pairwise LexicalAgree))
  | [] => some ⟨.nil⟩
  | first :: rest => do
    let head ← against select first rest
    let tail ← check rest
    return ⟨.cons head.down tail.down⟩

private theorem both_present {X : Type v} {Y : Type w} {Z : Type z}
    (first : Option X) (next : Option Y) (join : X → Y → Z) :
    (first.bind fun a => next.bind fun b => some (join a b)).isSome ↔ first.isSome ∧ next.isSome := by
  cases first <;> cases next <;> simp

theorem against_exact (first : Clause read) (rest : List (Clause read)) :
    (against select first rest).isSome ↔ ∀ next ∈ rest, Available select first next := by
  induction rest with
  | nil => simp [against]
  | cons head rest ih =>
    have parts : (∀ next ∈ head :: rest, Available select first next) ↔
        Available select first head ∧ ∀ next ∈ rest, Available select first next := by
      constructor
      · intro every
        exact ⟨every head List.mem_cons_self, fun next inside => every next (List.mem_cons_of_mem head inside)⟩
      · intro both next inside
        rcases List.mem_cons.mp inside with rfl | inRest
        · exact both.1
        · exact both.2 next inRest
    have calculated : (against select first (head :: rest)).isSome ↔
        (checkPair select first head).isSome ∧ (against select first rest).isSome :=
      both_present (checkPair select first head) (against select first rest) _
    exact calculated.trans ((and_congr (pair_exact select first head) ih).trans parts.symm)

theorem check_exact (clauses : List (Clause read)) : (check select clauses).isSome ↔ clauses.Pairwise (Available select) := by
  induction clauses with
  | nil => simp [check]
  | cons head rest ih =>
    have calculated : (check select (head :: rest)).isSome ↔
        (against select head rest).isSome ∧ (check select rest).isSome :=
      both_present (against select head rest) (check select rest) _
    exact calculated.trans ((and_congr (against_exact select head rest) ih).trans List.pairwise_cons.symm)

def decoded (clauses : List (Clause read)) : Option (Decoded read) :=
  (check select clauses).map fun proof => SignatureNativePrefixCheckedBoundaries.decoded read clauses proof.down

end
end NatCubical.Glue.Sections.SignatureNativePrefixCornerReplay
