import CubicalSignatureKaposiKovacsDisplayedLocalCodes

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedFieldLookup

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureLexicalTypeClosure (TypeForm TypeAt Value)
open SignatureLargeFormations (Formed)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}

private noncomputable def carryValue : ∀ {scope : Scope.{u}} {written : RawSignature}
    (fields : Fields host scope written), Value scope.total → Value fields.finish.total
  | _, _, .empty _, value => value
  | _, _, .extend formation _ tail, value => carryValue tail (value.weaken (baseProjection formation))

private theorem carry_lookup {written : RawSignature} (fields : Fields host scope written)
    {index : Nat} {value : Value scope.total} (existsHere : scope.locals[index]? = some value) :
    RawTerm.elaborate host fields.finish (.variable (index + written.length)) = some (carryValue fields value) := by
  induction fields generalizing index with
  | empty =>
    change _ = some value
    rw [List.length_nil, Nat.add_zero]
    exact existsHere
  | @extend start written rest formation checked tail ih =>
    have shift := (ScopeWeakening.bind start formation).locals index
    rw [existsHere] at shift
    have next : (start.bind formation).locals[index + 1]? =
        some (value.weaken (baseProjection formation)) := shift
    have readLater := ih next
    simpa only [carryValue, Fields.finish, List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using readLater

/-- The original local read and the displayed value have one common
declaration origin. The forward maps record that origin on the current
original and displayed parameter contexts. -/
structure Reading {written : RawSignature} {fields : Fields host scope written}
    (display : DisplayedFields fields over) (index : Nat) where
  origin : Scope.{u}
  formation : TypeForm origin.total
  earlier : Context.{u}
  prior : Map earlier origin.total
  family : Formed (FieldContext formation prior)
  original : Map fields.finish.total (origin.bind formation).total
  witness : Map display.total.context family.total
  commutes : witness.thenMap (fieldErase family) = display.total.erase.thenMap original
  localValue : Value fields.finish.total
  checked : RawTerm.elaborate host fields.finish (.variable index) = some localValue

private noncomputable def here {written : RawType} {rest : RawSignature}
    {formation : TypeForm scope.total} {checked : RawType.Derives host scope written formation}
    {tail : Fields host (scope.bind formation) rest}
    (family : Formed (FieldContext formation over)) (display : DisplayedFields tail (fieldErase family)) :
    Reading (DisplayedFields.extend (checked := checked) family display) rest.length where
  origin := scope
  formation := formation
  earlier := P
  prior := over
  family := family
  original := basePrefix tail
  witness := display.total.previous
  commutes := display.prefix_commutes
  localValue := carryValue tail (Value.boundVariable (TypeAt.here formation))
  checked := by
    simpa only [Nat.zero_add, Fields.finish] using carry_lookup tail (index := 0)
      (value := Value.boundVariable (TypeAt.here formation)) rfl

private noncomputable def older {written : RawType} {rest : RawSignature}
    {formation : TypeForm scope.total} {checked : RawType.Derives host scope written formation}
    {tail : Fields host (scope.bind formation) rest}
    (family : Formed (FieldContext formation over)) {display : DisplayedFields tail (fieldErase family)}
    {index : Nat} (reading : Reading display index) :
    Reading (DisplayedFields.extend (checked := checked) family display) index :=
  ⟨reading.origin, reading.formation, reading.earlier, reading.prior, reading.family, reading.original,
    reading.witness, reading.commutes, reading.localValue, reading.checked⟩

/-- Look up an actual displayed field using the source de Bruijn index.
The newest field is searched in the suffix first. -/
noncomputable def select : ∀ {scope : Scope.{u}} {written : RawSignature} {fields : Fields host scope written}
    {P : Context.{u}} {over : Map P scope.total} (display : DisplayedFields fields over)
    (index : Nat), Option (Reading display index)
  | _, _, _, _, _, .empty _, _ => none
  | _, _ :: rest, _, _, _, .extend family tail, index =>
    if found : rest.length = index then
      some (found ▸ here family tail)
    else (select tail index).map (older family)

/-- The selected field range is exactly the displayed declarations
of the prefix. Older ambient variables may be interpreted separately. -/
theorem select_exact {written : RawSignature} {fields : Fields host scope written}
    (display : DisplayedFields fields over) (index : Nat) :
    (select display index).isSome ↔ index < written.length := by
  induction display with
  | empty => simp [select]
  | @extend scope written rest formation checked tail P over family display ih =>
    rw [select]
    by_cases found : rest.length = index
    · rw [dite_eq_left found]
      simp only [Option.isSome_some, List.length_cons, true_iff]
      exact found ▸ Nat.lt_succ_self rest.length
    · rw [dite_eq_right found, Option.isSome_map, ih, List.length_cons]
      exact ⟨Nat.lt_succ_of_lt, fun before =>
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before)).elim id (fun same => (found same.symm).elim)⟩

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedFieldLookup
