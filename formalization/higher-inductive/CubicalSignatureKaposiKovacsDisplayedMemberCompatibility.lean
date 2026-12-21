import CubicalSignatureKaposiKovacsDisplayedRecursiveIdentity

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedSmallIdentity (memberInPrefix)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {type written : RawTerm} (domain : CheckedCode host over type) (reading : Reading host over written)

private theorem cast_member {first next : Map P russellUniverse.{u}} (same : first = next) (member : MemberAt first) :
    (show MemberAt next from same ▸ member) = cast (congrArg MemberAt same) member := by
  cases same
  rfl

/-- The selected displayed member is completely determined by its actual
    converted ordinary member and equality of the instantiated displayed codes. -/
theorem tryLiftAt_eq_byCode : tryLiftAt domain reading = tryLiftAtByCode domain reading := by
  classical
  unfold tryLiftAt tryLiftAtByCode
  cases sourceRead : Source.check reading domain.code (Map.identityMap scope.total) with
  | none => rfl
  | some selected =>
    dsimp only
    by_cases same : reading.displayedCode = expectedDisplayedCode selected
    · rw [dite_eq_left same, run_lift_code_exact _ selected _ (identity_site_reads selected) same.symm]
      unfold liftByCode liftAtByCode
      simp only [cast_member]
      rfl
    · rw [dite_eq_right same]
      have distinct : expectedDisplayedCode selected ≠ reading.displayedCode := fun code => same code.symm
      have different : ¬ Matches (reading := reading) (identityDomain domain)
          (memberInPrefix over domain.code selected.member) :=
        fun matched => distinct (code_matches _ selected _ (identity_site_reads selected) matched)
      unfold runLift
      rw [dite_eq_right different, dite_eq_right distinct]

theorem tryLiftAtCompatible_eq_byCode : tryLiftAtCompatible domain reading = tryLiftAtByCode domain reading := by
  unfold tryLiftAtCompatible
  rw [tryLiftAt_eq_byCode]
  cases tryLiftAtByCode domain reading <;> rfl

/-- Atomic native and displayed compatibility suffice for acceptance,
    and determine the whole retained lifted argument. -/
theorem tryLiftAtCompatible_exact (selected : Source reading domain.code (Map.identityMap scope.total))
    (same : reading.displayedCode = expectedDisplayedCode selected) :
    tryLiftAtCompatible domain reading = some (liftAtByCode selected same) :=
  (tryLiftAtCompatible_eq_byCode domain reading).trans (try_lift_at_by_code_exact selected same)

theorem tryLiftAtCompatible_iff :
    (tryLiftAtCompatible domain reading).isSome ↔
      ∃ selected : Source reading domain.code (Map.identityMap scope.total),
        reading.displayedCode = expectedDisplayedCode selected := by
  constructor
  · intro accepted
    rw [tryLiftAtCompatible_eq_byCode] at accepted
    unfold tryLiftAtByCode at accepted
    split at accepted
    · simp at accepted
    · rename_i selected _
      split at accepted
      · rename_i same
        exact ⟨selected, same⟩
      · simp at accepted
  · rintro ⟨selected, same⟩
    rw [tryLiftAtCompatible_exact domain reading selected same]
    rfl

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument
