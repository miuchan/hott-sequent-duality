import CubicalSignatureNativeInstalledUniverseSpines
import CubicalSignatureNativePrefixCodeJSource

namespace NatCubical.Glue.Sections.SignatureNativeCodeJArgumentSpine

open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureNativeInstalledUniverseSpines (Operand apply parse parse_apply)
open SignatureNativePrefixCodeJSource (Elimination)

universe u

noncomputable section

/-- One literal code elimination in the positive argument position of
    a written application spine, with its later cuts in source order. -/
structure Occurrence (source : RawTerm) where
  «prefix» : RawTerm
  start : RawTerm
  motive : RawTerm
  method : RawTerm
  endpoint : RawTerm
  proof : RawTerm
  suffix : List Operand
  reconstruct : source = apply (.positiveApply «prefix» (.codeJ start motive method endpoint proof)) suffix

namespace Occurrence

variable {source : RawTerm} (found : Occurrence source)

abbrev argument := RawTerm.codeJ found.start found.motive found.method found.endpoint found.proof

abbrev cut := RawTerm.positiveApply found.prefix found.argument

theorem parse_exact {slot : Nat} {before : List Operand} (parsed : parse found.prefix = some (slot, before)) :
    parse source = some (slot, before ++ .positive found.argument :: found.suffix) := by
  have prefixExact := SignatureNativeInstalledUniverseSpines.parse_exact parsed
  calc
    parse source = parse (apply found.cut found.suffix) := congrArg parse found.reconstruct
    _ = parse (apply (.variable slot) (before ++ .positive found.argument :: found.suffix)) := by
      unfold apply
      rw [List.foldl_append]
      rw [show List.foldl Operand.apply (.variable slot) before = found.prefix from prefixExact]
      rfl
    _ = some (slot, before ++ .positive found.argument :: found.suffix) := parse_apply slot _

end Occurrence

private def mark (source function : RawTerm) (suffix : List Operand) :
    (argument : RawTerm) → source = apply (.positiveApply function argument) suffix → Option (Occurrence source)
  | .codeJ start motive method endpoint proof, reads =>
      some ⟨function, start, motive, method, endpoint, proof, suffix, reads⟩
  | _, _ => none

private def remember (source function : RawTerm) (suffix : List Operand) : (operand : Operand) →
    source = apply (operand.apply function) suffix → List (Occurrence source) → List (Occurrence source)
  | .positive argument, reads, later =>
      match mark source function suffix argument reads with
      | none => later
      | some selected => selected :: later
  | .external _, _, later => later

private def scan (source : RawTerm) : (head : RawTerm) → (suffix : List Operand) →
    source = apply head suffix → List (Occurrence source) → List (Occurrence source)
  | .positiveApply function argument, suffix, reads, later =>
      scan source function (.positive argument :: suffix) reads (remember source function suffix (.positive argument) reads later)
  | .externalApply function token, suffix, reads, later =>
      scan source function (.external token :: suffix) reads later
  | _, _, _, later => later

/-- Visit every literal code-J operand on the function spine in the
    order its positive cuts are applied. -/
def occurrences (source : RawTerm) : List (Occurrence source) := scan source source [] rfl []

private theorem scan_step (source head : RawTerm) (operand : Operand) (suffix : List Operand)
    (reads : source = apply (operand.apply head) suffix) (later : List (Occurrence source)) :
    scan source (operand.apply head) suffix reads later =
      scan source head (operand :: suffix) reads (remember source head suffix operand reads later) := by
  cases operand <;> rfl

private theorem remember_keeps {source head : RawTerm} {operand : Operand} {suffix : List Operand}
    {reads : source = apply (operand.apply head) suffix} {later : List (Occurrence source)} {selected : Occurrence source}
    (seen : selected ∈ later) : selected ∈ remember source head suffix operand reads later := by
  cases operand with
  | external _ => exact seen
  | positive argument =>
    cases found : mark source head suffix argument reads with
    | none => simpa only [remember, found] using seen
    | some other => simpa only [remember, found] using List.mem_cons_of_mem other seen

private theorem scan_keeps (source head : RawTerm) (suffix : List Operand) (reads : source = apply head suffix)
    {later : List (Occurrence source)} {selected : Occurrence source} (seen : selected ∈ later) :
    selected ∈ scan source head suffix reads later := by
  induction head generalizing suffix later with
  | positiveApply function argument recurse _ =>
    exact recurse (.positive argument :: suffix) reads (remember_keeps seen)
  | externalApply function token recurse => exact recurse (.external token :: suffix) reads seen
  | _ => exact seen

private theorem induction_append {A : Type} {property : List A → Prop}
    (empty : property []) (snoc : ∀ items next, property items → property (items ++ [next])) (items : List A) :
    property items := by
  have reversed : ∀ reverse : List A, property reverse.reverse := by
    intro reverse
    induction reverse with
    | nil => exact empty
    | cons next rest ih => simpa only [List.reverse_cons] using snoc rest.reverse next ih
  simpa only [List.reverse_reverse] using reversed items.reverse

private theorem scan_suffix (source head : RawTerm) (middle : List Operand) :
    ∀ (suffix : List Operand) (reads : source = apply (apply head middle) suffix)
      (picked : Occurrence source),
      (∀ (exactHead : source = apply head (middle ++ suffix)) (later : List (Occurrence source)),
        picked ∈ scan source head (middle ++ suffix) exactHead later) →
      ∀ later, picked ∈ scan source (apply head middle) suffix reads later := by
  induction middle using induction_append with
  | empty => intro suffix reads picked start later; exact start reads later
  | snoc middle next ih =>
    intro suffix reads picked start later
    generalize named : apply head (middle ++ [next]) = current at reads ⊢
    unfold apply at named
    rw [List.foldl_append] at named
    change next.apply (apply head middle) = current at named
    subst current
    rw [scan_step]
    apply ih (next :: suffix) reads picked
    intro exactHead previous
    have aligned : (middle ++ [next]) ++ suffix = middle ++ next :: suffix := List.append_assoc _ _ _
    exact (by simpa only [aligned] using start (by simpa only [aligned] using exactHead) previous)

/-- Every exact decomposition at a literal positive code J is retained by the scanner. -/
theorem mem_occurrences {source : RawTerm} (selected : Occurrence source) : selected ∈ occurrences source := by
  rcases selected with ⟨function, start, motive, method, endpoint, proof, suffix, reads⟩
  subst source
  let written := apply (.positiveApply function (.codeJ start motive method endpoint proof)) suffix
  let selected : Occurrence written := ⟨function, start, motive, method, endpoint, proof, suffix, rfl⟩
  change selected ∈ scan written (apply selected.cut suffix) [] rfl []
  apply scan_suffix written selected.cut suffix [] rfl selected
  intro exactHead later
  simp only [List.append_nil] at exactHead ⊢
  change selected ∈ scan written function (.positive selected.argument :: suffix) exactHead (selected :: later)
  exact scan_keeps written function _ _ List.mem_cons_self

private theorem mark_suffix {source function argument : RawTerm} {suffix : List Operand}
    {reads : source = apply (.positiveApply function argument) suffix} {selected : Occurrence source}
    (found : mark source function suffix argument reads = some selected) : selected.suffix = suffix := by
  cases argument <;> cases found <;> rfl

private abbrev precedes {source : RawTerm} (earlier later : Occurrence source) : Prop :=
  later.suffix.length < earlier.suffix.length

private theorem remember_order {source head : RawTerm} {operand : Operand} {suffix : List Operand}
    {reads : source = apply (operand.apply head) suffix} {later : List (Occurrence source)}
    (ordered : later.Pairwise precedes) (after : ∀ picked ∈ later, picked.suffix.length < suffix.length) :
    (remember source head suffix operand reads later).Pairwise precedes ∧
      ∀ picked ∈ remember source head suffix operand reads later, picked.suffix.length < suffix.length + 1 := by
  cases operand with
  | external _ => exact ⟨ordered, fun picked found => Nat.lt_succ_of_lt (after picked found)⟩
  | positive argument =>
    cases read : mark source head suffix argument reads with
    | none =>
      simp only [remember, read]
      exact ⟨ordered, fun picked found => Nat.lt_succ_of_lt (after picked found)⟩
    | some selected =>
      have count := mark_suffix read
      simp only [remember, read, List.pairwise_cons]
      refine ⟨⟨?_, ordered⟩, ?_⟩
      · intro picked found
        change picked.suffix.length < selected.suffix.length
        rw [count]
        exact after picked found
      · intro picked found
        rcases List.mem_cons.mp found with rfl | stays
        · rw [count]
          exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (after picked stays)

private theorem scan_order (source head : RawTerm) (suffix : List Operand) (reads : source = apply head suffix)
    (later : List (Occurrence source)) (ordered : later.Pairwise precedes)
    (after : ∀ picked ∈ later, picked.suffix.length < suffix.length) :
    (scan source head suffix reads later).Pairwise precedes := by
  induction head generalizing suffix later with
  | positiveApply function argument recurse _ =>
    have orderedLater := remember_order (operand := .positive argument) (reads := reads) ordered after
    exact recurse (.positive argument :: suffix) reads _ orderedLater.1 orderedLater.2
  | externalApply function token recurse =>
    exact recurse (.external token :: suffix) reads later ordered (fun picked found => Nat.lt_succ_of_lt (after picked found))
  | _ => exact ordered

/-- Earlier selections have strictly more remaining cuts than later ones. -/
theorem written_order (source : RawTerm) :
    (occurrences source).Pairwise (fun earlier later => later.suffix.length < earlier.suffix.length) :=
  scan_order source source [] rfl [] .nil (by simp)

section Elaboration

variable (host : Host.{u}) (scope : Scope.{u})

private def evaluateOperand (before : Option (Value scope.total)) : Operand → Option (Value scope.total)
  | .positive written => do
      let function ← before
      let argument ← RawTerm.elaborate host scope written
      Value.positiveApply host.identity function argument
  | .external token => before.bind fun function => host.largeApply scope function token

/-- Continue the original elaborator from the already checked cut. -/
def evaluateSuffix (before : Option (Value scope.total)) (suffix : List Operand) : Option (Value scope.total) :=
  suffix.foldl (evaluateOperand host scope) before

theorem elaborate_apply (function : RawTerm) (suffix : List Operand) :
    RawTerm.elaborate host scope (apply function suffix) =
      evaluateSuffix host scope (RawTerm.elaborate host scope function) suffix := by
  induction suffix generalizing function with
  | nil => rfl
  | cons next later recurse =>
    change RawTerm.elaborate host scope (apply (next.apply function) later) =
      evaluateSuffix host scope (evaluateOperand host scope (RawTerm.elaborate host scope function) next) later
    rw [recurse]
    cases next <;> rfl

variable {source : RawTerm} (located : Occurrence source)
  (found : Elimination host scope located.start located.motive located.method located.endpoint located.proof)

theorem elaborate_cut {function result : Value scope.total}
    (atFunction : RawTerm.elaborate host scope located.prefix = some function)
    (cut : Value.positiveApply host.identity function found.output = some result) :
    RawTerm.elaborate host scope located.cut = some result :=
  (RawTerm.positive_apply_iff host scope located.prefix located.argument result).mpr
    ⟨function, found.output, atFunction, found.checks, cut⟩

/-- Supply the actual kernel result at this occurrence and run the same suffix as the raw checker. -/
theorem elaborate_selected {function result : Value scope.total}
    (atFunction : RawTerm.elaborate host scope located.prefix = some function)
    (cut : Value.positiveApply host.identity function found.output = some result) :
    RawTerm.elaborate host scope source = evaluateSuffix host scope (some result) located.suffix := by
  calc
    RawTerm.elaborate host scope source = RawTerm.elaborate host scope (apply located.cut located.suffix) :=
      congrArg (RawTerm.elaborate host scope) located.reconstruct
    _ = evaluateSuffix host scope (some result) located.suffix := by
      rw [elaborate_apply, elaborate_cut host scope located found atFunction cut]

theorem decode_selected_exact {function result : Value scope.total}
    (atFunction : RawTerm.elaborate host scope located.prefix = some function)
    (cut : Value.positiveApply host.identity function found.output = some result) :
    RawType.elaborate host scope (.decode source) =
      ((evaluateSuffix host scope (some result) located.suffix).bind Host.asCode).map TypeForm.decoded := by
  change ((RawTerm.elaborate host scope source).bind Host.asCode).map TypeForm.decoded = _
  rw [elaborate_selected host scope located found atFunction cut]

theorem decode_selected {function result : Value scope.total} {code : Term scope.total russellUniverse.{u}}
    (atFunction : RawTerm.elaborate host scope located.prefix = some function)
    (cut : Value.positiveApply host.identity function found.output = some result)
    (suffix : (evaluateSuffix host scope (some result) located.suffix).bind Host.asCode = some code) :
    RawType.elaborate host scope (.decode source) = some (.decoded code) := by
  rw [decode_selected_exact host scope located found atFunction cut, suffix]
  rfl

end Elaboration
end
end NatCubical.Glue.Sections.SignatureNativeCodeJArgumentSpine
