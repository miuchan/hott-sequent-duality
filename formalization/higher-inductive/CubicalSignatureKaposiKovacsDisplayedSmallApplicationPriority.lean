import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation
import CubicalSignatureKaposiKovacsDisplayedInfinitaryCompatibility

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedSmallApplicationPriority

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDeclarativeProvenance (Derives elaborate_iff)
open SignatureKaposiKovacsDeclarativeInfinitaryCuts (option_none_iff_no_result)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedRecursiveArgument (parse)
open SignatureKaposiKovacsDisplayedExternal (retain smallProduct)
open SignatureKaposiKovacsDisplayedInfinitaryCodes
  (ProductOrigin ProductSource HistoricalBodyReader sourceCode functionDisplayMatches applyCanonical
    readCanonicalInfinitaryApplyFrom readCanonicalInfinitaryApplyFrom_eq_some_iff)
open SignatureKaposiKovacsDisplayedScopedEvaluation
  (Reader ComputedProduct ScopeReader evaluateRecovered readHistoricalProductBody revealProductCode)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {source : RawTerm}

/-- The independently derived native cut and both exact displayed
    alignments reconstruct the whole original selected result. -/
def RetainedCut {origin : ProductOrigin host} (input : ProductOrigin.Selection origin over source) (token : Nat)
    (result : Reading host over (.infinitaryApply source token)) : Prop :=
  ∃ (argument : Argument origin.domain)
    (native : Map scope.total russellUniverse.{u}) (member : MemberAt native)
    (typed : Derives host scope (.infinitaryApply source token) (.core (.member native member)))
    (aligned : input.resultName argument = over.thenMap native)
    (agrees : input.bodyValue argument = (input.resultDomain argument member aligned).universal),
    host.external.term origin.scope.base token = some ⟨origin.domain, argument⟩ ∧
      result = input.result argument member aligned (elaborate_iff.mpr typed) agrees

theorem retained_exact {origin : ProductOrigin host} (input : ProductOrigin.Selection origin over source) (token : Nat)
    (result : Reading host over (.infinitaryApply source token)) :
    RetainedCut input token result ↔ input.readApplication token = some result :=
  (input.readApplication_eq_some_iff (token := token) (selected := result)).symm

/-- Current-head acceptance retains the checked formation, exact registry
    head, original host argument and selected displayed function. -/
def CanonicalCut (readBody : HistoricalBodyReader host over) (function : Reading host over source)
    (product : ProductSource) (token : Nat) (result : Reading host over (.infinitaryApply source token)) : Prop :=
  ∃ (domain : Fibrant.{u+1,u} scope.base)
    (body : CheckedCode host (scope := scope.underExternal domain) (retain scope domain over).value product.body)
    (formed : (sourceCode (scope := scope) domain body.code).name = function.ordinaryCode)
    (head : host.smallProduct scope.total function.ordinaryCode = some ⟨smallProduct (scope := scope) (domain := domain) body.code, formed⟩)
    (argument : Argument domain) (argumentRead : host.external.term scope.base token = some ⟨domain, argument⟩)
    (shown : functionDisplayMatches function domain body.code body.witness formed),
    host.external.type scope.base product.domainToken = some domain ∧ readBody domain product.body = some body ∧
      result = applyCanonical function domain body.code body.witness formed argument argumentRead head shown

theorem canonical_exact (readBody : HistoricalBodyReader host over) (function : Reading host over source)
    (product : ProductSource) (token : Nat) (result : Reading host over (.infinitaryApply source token)) :
    CanonicalCut readBody function product token result ↔
      readCanonicalInfinitaryApplyFrom readBody function product token = some result :=
  (readCanonicalInfinitaryApplyFrom_eq_some_iff readBody function product token).symm

private theorem orElse_exact {A : Type _} (first : Option A) (later : Unit → Option A) (result : A) :
    first.orElse later = some result ↔ first = some result ∨ (first = none ∧ later () = some result) := by
  cases first <;> simp

variable (reader : Reader host over)

abbrev historicalBody : HistoricalBodyReader host over :=
  fun domain body => readHistoricalProductBody (reader.openExternal domain) body

def CurrentCut (slot : Nat) (function : Reading host over (.variable slot)) (token : Nat)
    (result : Reading host over (.infinitaryApply (.variable slot) token)) : Prop :=
  ∃ product, reader.productSources slot = some product ∧ CanonicalCut (historicalBody reader) function product token result

private theorem current_exact (slot : Nat) (function : Reading host over (.variable slot)) (token : Nat)
    (result : Reading host over (.infinitaryApply (.variable slot) token)) :
    CurrentCut reader slot function token result ↔
      ((reader.productSources slot).bind fun product =>
        readCanonicalInfinitaryApplyFrom (historicalBody reader) function product token) = some result := by
  rw [Option.bind_eq_some_iff]
  exact exists_congr (fun product => and_congr Iff.rfl (canonical_exact _ _ _ _ _))

def DeclaredCut (slot : Nat) (function : Reading host over (.variable slot)) (token : Nat)
    (result : Reading host over (.infinitaryApply (.variable slot) token)) : Prop :=
  ∃ (origin : ProductOrigin host) (input : ProductOrigin.Input origin over (.variable slot)),
    reader.productOrigins slot = some origin ∧ ProductOrigin.readInput origin function = some input ∧
      RetainedCut input.selection token result

private theorem declared_exact (slot : Nat) (function : Reading host over (.variable slot)) (token : Nat)
    (result : Reading host over (.infinitaryApply (.variable slot) token)) :
    DeclaredCut reader slot function token result ↔
      ((reader.productOrigins slot).bind fun origin => origin.readApplication function token) = some result := by
  unfold DeclaredCut ProductOrigin.readApplication
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨origin, input, found, checked, applied⟩
    exact ⟨origin, found, input, checked, (retained_exact _ _ _).mp applied⟩
  · rintro ⟨origin, found, input, checked, applied⟩
    exact ⟨origin, input, found, checked, (retained_exact _ _ _).mpr applied⟩

def CompoundCut (function : Reading host over source) (token : Nat)
    (result : Reading host over (.infinitaryApply source token)) : Prop :=
  ∃ (slot : Nat) (steps : List SignatureKaposiKovacsDisplayedRecursiveArgument.Argument) (origin : ProductOrigin host)
    (input : ProductOrigin.Input origin over source),
      parse source = some (slot, steps) ∧ reader.productOrigins slot = some origin ∧
        ProductOrigin.readInput origin function = some input ∧ RetainedCut input.selection token result

private theorem compound_exact (function : Reading host over source) (token : Nat)
    (result : Reading host over (.infinitaryApply source token)) :
    CompoundCut reader function token result ↔
      ProductOrigin.readCompoundApplication reader.productOrigins function token = some result := by
  rw [ProductOrigin.readCompoundApplication_iff]
  unfold CompoundCut
  exact exists_congr (fun _ => exists_congr (fun _ => exists_congr (fun _ => exists_congr
    (fun input => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (retained_exact input.selection token result)))))))

/-- A variable uses its canonical current head before its declared
    original product. A compound uses its actual parsed declaration. -/
def OrdinaryCut : {source : RawTerm} → Reading host over source →
    (token : Nat) → Reading host over (.infinitaryApply source token) → Prop
  | .variable slot, function, token, result =>
    CurrentCut reader slot function token result ∨
      (∀ previous, ¬ CurrentCut reader slot function token previous) ∧ DeclaredCut reader slot function token result
  | _, function, token, result => CompoundCut reader function token result

theorem ordinary_exact (function : Reading host over source) (token : Nat)
    (result : Reading host over (.infinitaryApply source token)) :
    OrdinaryCut reader function token result ↔ reader.readInfinitaryApplication function token = some result := by
  cases source with
  | «variable» slot =>
    unfold OrdinaryCut Reader.readInfinitaryApplication
    rw [orElse_exact]
    exact or_congr (current_exact reader slot function token result)
      (and_congr (option_none_iff_no_result _ _ (current_exact reader slot function token)).symm
        (declared_exact reader slot function token result))
  | _ => exact compound_exact reader function token result

abbrev readProperChildren (source : RawTerm) : ScopeReader host :=
  fun opened written => evaluateRecovered (sizeOf source) opened written

/-- The literal recovery uses the actual selected product of the
    written function, with the native and displayed cut at that origin. -/
def LiteralCut (function : Reading host over source) (token : Nat)
    (result : Reading host over (.infinitaryApply source token)) : Prop :=
  ∃ retained : ComputedProduct function,
    reader.readComputedProduct (readProperChildren source) source function = some retained ∧
      RetainedCut retained.residual.selection token result

theorem literal_exact (function : Reading host over source) (token : Nat)
    (result : Reading host over (.infinitaryApply source token)) :
    LiteralCut reader function token result ↔
      reader.readComputedApplication (readProperChildren source) function token = some result := by
  unfold LiteralCut Reader.readComputedApplication
  rw [Option.bind_eq_some_iff]
  exact exists_congr (fun retained => and_congr Iff.rfl (retained_exact retained.residual.selection token result))

/-- The reveal reader searches the checked source with its actual size
    budget. Its selected original product must pass the same typed cut. -/
def RevealedCut (function : Reading host over source) (token : Nat)
    (result : Reading host over (.infinitaryApply source token)) : Prop :=
  ∃ retained : ComputedProduct function,
    reader.readComputedThrough (readProperChildren source) (revealProductCode (readProperChildren source) (sizeOf source))
      source function = some retained ∧ RetainedCut retained.residual.selection token result

theorem revealed_exact (function : Reading host over source) (token : Nat)
    (result : Reading host over (.infinitaryApply source token)) :
    RevealedCut reader function token result ↔
      reader.readRevealedApplication (readProperChildren source) function token = some result := by
  unfold RevealedCut Reader.readRevealedApplication
  rw [Option.bind_eq_some_iff]
  exact exists_congr (fun retained => and_congr Iff.rfl (retained_exact retained.residual.selection token result))

/-- Saved readings prevent the computed branches of the application
    reader. They are selected by the surrounding evaluator. -/
def NoSaved (written : RawTerm) : Prop := reader.codes written = none ∧ reader.members written = none

private theorem noSaved_exact (written : RawTerm) :
    NoSaved reader written ↔ ((reader.codes written).isSome || (reader.members written).isSome) = false := by
  unfold NoSaved
  cases reader.codes written <;> cases reader.members written <;> simp

/-- Exact branch choice for the default small application reader. -/
inductive Selected (function : Reading host over source) (token : Nat)
    (result : Reading host over (.infinitaryApply source token)) : Prop where
  | ordinary : OrdinaryCut reader function token result → Selected function token result
  | literal : (∀ previous, ¬ OrdinaryCut reader function token previous) →
      NoSaved reader (.infinitaryApply source token) →
      LiteralCut reader function token result → Selected function token result
  | revealed : (∀ previous, ¬ OrdinaryCut reader function token previous) →
      NoSaved reader (.infinitaryApply source token) →
      (∀ previous, ¬ LiteralCut reader function token previous) →
      RevealedCut reader function token result → Selected function token result

/-- The public reader and the independent local branch view return
    exactly the same entire displayed application record. -/
theorem selected_exact (function : Reading host over source) (token : Nat)
    (result : Reading host over (.infinitaryApply source token)) :
    Selected reader function token result ↔ reader.readSmallApplication function token = some result := by
  change _ ↔ ((reader.readInfinitaryApplication function token).orElse fun _ =>
    if (reader.codes (.infinitaryApply source token)).isSome || (reader.members (.infinitaryApply source token)).isSome then none
    else (reader.readComputedApplication (readProperChildren source) function token).orElse fun _ =>
      reader.readRevealedApplication (readProperChildren source) function token) = some result
  rw [orElse_exact]
  constructor
  · intro checked
    cases checked with
    | ordinary typed => exact Or.inl ((ordinary_exact reader function token result).mp typed)
    | literal earlier unsaved typed =>
      right
      refine ⟨(option_none_iff_no_result _ _ (ordinary_exact reader function token)).mpr earlier, ?_⟩
      rw [ite_eq_right (Bool.eq_false_iff.mp ((noSaved_exact reader _).mp unsaved)), orElse_exact]
      exact Or.inl ((literal_exact reader function token result).mp typed)
    | revealed earlier unsaved noLiteral typed =>
      right
      refine ⟨(option_none_iff_no_result _ _ (ordinary_exact reader function token)).mpr earlier, ?_⟩
      rw [ite_eq_right (Bool.eq_false_iff.mp ((noSaved_exact reader _).mp unsaved)), orElse_exact]
      exact Or.inr ⟨(option_none_iff_no_result _ _ (literal_exact reader function token)).mpr noLiteral,
        (revealed_exact reader function token result).mp typed⟩
  · rintro (ordinary | ⟨earlier, computed⟩)
    · exact .ordinary ((ordinary_exact reader function token result).mpr ordinary)
    · have noOrdinary := (option_none_iff_no_result _ _ (ordinary_exact reader function token)).mp earlier
      split at computed
      · cases computed
      · rename_i missed
        have unsaved : NoSaved reader (.infinitaryApply source token) :=
          (noSaved_exact reader _).mpr (Bool.eq_false_iff.mpr missed)
        rcases (orElse_exact _ _ _).mp computed with literal | ⟨noLiteral, revealed⟩
        · exact .literal noOrdinary unsaved ((literal_exact reader function token result).mpr literal)
        · exact .revealed noOrdinary unsaved ((option_none_iff_no_result _ _ (literal_exact reader function token)).mp noLiteral)
            ((revealed_exact reader function token result).mpr revealed)

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedSmallApplicationPriority
