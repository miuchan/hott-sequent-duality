import CubicalSignatureKaposiKovacsDisplayedRecursiveIdentity

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember memberInPrefix)

universe u v w x

noncomputable section

private theorem decoded_payload {A B : Context.{u}} (change : Map B A) (code : Map A russellUniverse.{u})
    {d : Nat} (value : (Russell.decodeFibrant (change.thenMap code)).family.total.At d) :
    HEq ((SignatureLexical.decodedMap change code).value.apply value).2 value.2 := by
  let universal : Fibrant.{u+1,u} russellUniverse.{u} := ⟨Russell.decoded, Russell.decodedKan⟩
  exact (Russell.decodeFibrant code).family.realizedMap_value change
    (congrArg Fibrant.family (universal.reindex_compose code change)) value

private theorem cast_payload {A : Context.{u}} {first next : Map A russellUniverse.{u}} (same : first = next)
    (member : MemberAt first) {d : Nat} (entry : A.At d) :
    HEq ((show MemberAt next from same ▸ member).term.name.apply entry).2 (member.term.name.apply entry).2 := by
  cases same
  rfl

variable {host : Host.{u}} {scope : Scope.{u}} {P A : Context.{u}} {over : Map P scope.total}
  {written : RawTerm} (reading : Reading host over written)

theorem displayed_member_payload {d : Nat} (entry : P.At d) :
    HEq (reading.displayedMember.term.name.apply entry).2 (reading.displayed.apply entry).2 :=
  (decoded_payload reading.parameter reading.domain.codeAt (reading.displayedMember.term.name.apply entry)).symm.trans
    (Sigma.mk.inj (SignatureLexical.member_reads reading.parameter reading.domain.codeAt reading.displayed (fun _ => rfl) entry)).2

variable {X D : Context.{u}} {code : Term A russellUniverse.{u}} {base : Map X A}
  (domain : Domain (D := D) code base) (site : Map P D)

theorem lift_by_code_payload (equal : site.thenMap domain.codeAt = reading.displayedCode) {d : Nat} (entry : P.At d) :
    HEq (((liftByCode domain site equal).name).apply entry).2 (reading.displayed.apply entry).2 := by
  let member : MemberAt (site.thenMap domain.codeAt) := equal.symm ▸ reading.displayedMember
  exact (decoded_payload site domain.codeAt (member.term.name.apply entry)).trans
    ((cast_payload equal.symm reading.displayedMember entry).trans (displayed_member_payload reading entry))

theorem matched_lift_payload {change : Map scope.total A} (source : Source reading code change)
    (read : site.thenMap domain.ordinary = over.thenMap source.argument.name)
    (retained : Matches (reading := reading) domain site) {d : Nat} (entry : P.At d) :
    HEq ((lift domain source site read retained).name.apply entry).2 (reading.displayed.apply entry).2 :=
  lift_by_code_payload reading domain site (code_matches domain source site read retained) entry

theorem run_lift_payload {change : Map scope.total A} (source : Source reading code change)
    (read : site.thenMap domain.ordinary = over.thenMap source.argument.name)
    {selected : domain.Lift site} (found : runLift domain source site read = some selected) {d : Nat} (entry : P.At d) :
    HEq (selected.name.apply entry).2 (reading.displayed.apply entry).2 := by
  unfold runLift at found
  split at found
  · rename_i retained
    cases Option.some.inj found
    exact lift_by_code_payload reading domain site (code_matches domain source site read retained) entry
  · split at found
    · rename_i equal
      cases Option.some.inj found
      exact lift_by_code_payload reading domain site equal entry
    · cases found

/-- The actual decoded member introduced by the dependent cut keeps
its selected displayed fibre. Neither kind of accepted comparison
can replace the witness with an independently chosen member. -/
theorem try_lift_payload {type : RawTerm} (code : CheckedCode host over type)
    {selected : LiftedMember over code.code code.witness host written}
    (found : tryLiftAt code reading = some selected) {d : Nat} (entry : P.At d) :
    HEq (selected.lift.apply entry).2 (reading.displayed.apply entry).2 := by
  unfold tryLiftAt at found
  split at found
  · cases found
  · rename_i source available
    dsimp only at found
    split at found
    · cases found
    · rename_i displayed compared
      cases Option.some.inj found
      exact run_lift_payload reading (identityDomain code) (memberInPrefix over code.code source.member)
        source (identity_site_reads source) compared entry

/-- Chosen endpoint witnesses with the same retained fibre value
give the same Russell element at two named pullbacks of the common
display. -/
theorem compare_displayed_payload {Old : Presheaf.{v}} {Next : Presheaf.{w}} {Shared : Presheaf.{x}}
    (old : Fibrant.{v,u} Old) (next : Fibrant.{w,u} Next) (shared : Fibrant.{x,u} Shared)
    (toOld : Map Shared Old) (toNext : Map Shared Next)
    (oldChoice : old.reindex toOld = shared) (newChoice : next.reindex toNext = shared)
    {d : Nat} (parameter : Shared.At d) (before : old.family.total.At d) (after : next.family.total.At d)
    (beforeAt : before.1 = toOld.apply parameter) (afterAt : after.1 = toNext.apply parameter)
    (values : HEq before.2 after.2) :
    (Russell.classifyTotal old).value.apply before = (Russell.classifyTotal next).value.apply after := by
  have namedOld : toOld.thenMap old.classify = shared.classify :=
    (StrictSmallDisplayedPaths.classify_change old toOld).symm.trans (congrArg Fibrant.classify oldChoice)
  have namedNext : toNext.thenMap next.classify = shared.classify :=
    (StrictSmallDisplayedPaths.classify_change next toNext).symm.trans (congrArg Fibrant.classify newChoice)
  have code := (congrArg old.classify.apply beforeAt).trans
    ((congrArg (fun name => name.apply parameter) (namedOld.trans namedNext.symm)).trans
      (congrArg next.classify.apply afterAt).symm)
  exact Sigma.ext (((Russell.classifyTotal old).over before).trans (code.trans ((Russell.classifyTotal next).over after).symm))
    ((Russell.classifyTotal_value old before).trans
    (values.trans (Russell.classifyTotal_value next after).symm))

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveArgument
