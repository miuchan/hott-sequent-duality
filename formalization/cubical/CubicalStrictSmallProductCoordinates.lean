import CubicalSmallDisplayedProducts

namespace NatCubical.Glue.Sections.StrictSmallProductCoordinates

open BoundSides (CubeSub)
open SmallDisplayedProducts (Coordinates Tests Member readCoordinate readCoordinate_at)

universe a b c u v

section Predicate

variable {A : Presheaf.{a}} (D : Displayed.{a,u} A) (E : Displayed.{max a u,v} D.total)
  {d : Nat} (parameter : A.At d)

theorem tests_iff_section (coord : Coordinates D E parameter) :
    Tests D E parameter coord ↔
      ∃ sectionValue : DependentProduct.Section D.projection E.projection parameter,
        ∀ {e : Nat} (sub : CubeSub d e) (arg : D.total.At e)
          (over : D.projection.apply arg = A.restrict parameter sub),
          sectionValue.apply sub arg over = readCoordinate coord sub arg over := by
  constructor
  · intro lawful
    exact ⟨SmallDisplayedProducts.Member.encode (⟨coord, lawful⟩ : Member D E parameter), fun _ _ _ => rfl⟩
  · rintro ⟨sectionValue, observes⟩
    constructor
    · intro e f sub arg atArg next atNext
      rw [← observes sub arg atArg, ← observes (sub.thenDo next) (D.total.restrict arg next) atNext]
      exact sectionValue.natural sub arg atArg next atNext
    · intro e sub next same arg atArg atNext
      rw [← observes sub arg atArg, ← observes next arg atNext]
      exact sectionValue.congruent same arg atArg atNext

end Predicate

section Reindex

variable {A : Presheaf.{a}} {B : Presheaf.{b}} (change : Map B A)
  (D : Displayed.{a,u} A) (E : Displayed.{max a u,v} D.total)

private abbrev input := D.reindex change
private abbrev inputMap := D.reindexFamilyMap change
private abbrev inputLift := D.reindexLift change
private abbrev output := E.reindex (inputMap change D).value
private abbrev outputMap := E.reindexFamilyMap (inputMap change D).value
private abbrev outputLift := E.reindexLift (inputMap change D).value

private def pointwiseType (n : Nat) (site : A.At n) : Type (max u v) :=
  ∀ argument : D.fibre site, E.fibre (⟨site, argument⟩ : D.total.At n)

variable {d : Nat} (parameter : B.At d)

private abbrev previousSchema : ∀ e, CubeSub d e → Type (max u v) :=
  fun e sub => pointwiseType D E e (A.restrict (change.apply parameter) sub)

private abbrev currentSchema : ∀ e, CubeSub d e → Type (max u v) :=
  fun e sub => pointwiseType D E e (change.apply (B.restrict parameter sub))

private theorem schemas_eq : previousSchema change D E parameter = currentSchema change D E parameter :=
  funext fun e => funext fun sub => congrArg (pointwiseType D E e) (change.natural parameter sub)

theorem coordinates_reindex :
    Coordinates D E (change.apply parameter) = Coordinates (input change D) (output change D E) parameter :=
  congrArg (fun P : ∀ e, CubeSub d e → Type (max u v) => ∀ {e} (sub : CubeSub d e), P e sub)
    (schemas_eq change D E parameter)

private theorem coordinate_component {P Q : ∀ e, CubeSub d e → Type c}
    (equal : P = Q) {first : ∀ {e} (sub : CubeSub d e), P e sub}
    {next : ∀ {e} (sub : CubeSub d e), Q e sub}
    (same : HEq @first @next) (sub : CubeSub d e) :
    HEq (first sub) (next sub) := by
  cases equal
  cases (eq_of_heq same : @first = @next)
  rfl

private def packAt {e : Nat} (site : A.At e) (evaluate : pointwiseType D E e site)
    (arg : D.total.At e) (over : arg.1 = site) : E.total.At e := by
  rcases arg with ⟨point, value⟩
  change point = site at over
  subst point
  exact ⟨⟨site, value⟩, evaluate value⟩

private theorem packAt_agrees {e : Nat} {first next : A.At e} (same : first = next)
    {prior : pointwiseType D E e first} {later : pointwiseType D E e next}
    (agrees : HEq prior later) (argument : D.fibre next) :
    packAt D E first prior ⟨next, argument⟩ same.symm = ⟨⟨next, argument⟩, later argument⟩ := by
  cases same
  cases eq_of_heq agrees
  rfl

/-- Reading the exact new coordinates and projecting their value
recovers the old coordinate at the projected argument. -/
theorem readCoordinate_reindex
    {first : Coordinates D E (change.apply parameter)}
    {next : Coordinates (input change D) (output change D E) parameter}
    (same : HEq @first @next) (sub : CubeSub d e) (argument : (input change D).total.At e)
    (atNext : (input change D).projection.apply argument = B.restrict parameter sub)
    (atOld : D.projection.apply ((inputMap change D).value.apply argument) = A.restrict (change.apply parameter) sub) :
    (outputMap change D E).value.apply (readCoordinate next sub argument atNext) =
      readCoordinate first sub ((inputMap change D).value.apply argument) atOld := by
  rcases argument with ⟨site, value⟩
  change site = B.restrict parameter sub at atNext
  subst site
  have component := coordinate_component (schemas_eq change D E parameter) same sub
  exact (packAt_agrees D E (change.natural parameter sub) component value).symm

private theorem argument_fits {e : Nat} (sub : CubeSub d e) (arg : (input change D).total.At e)
    (named : (input change D).projection.apply arg = B.restrict parameter sub) :
    D.projection.apply ((inputMap change D).value.apply arg) = A.restrict (change.apply parameter) sub :=
  ((inputMap change D).over arg).trans ((congrArg change.apply named).trans (change.natural parameter sub).symm)

private theorem read_arg_eq {e : Nat} {first next : D.total.At e}
    (coords : Coordinates D E (change.apply parameter)) (sub : CubeSub d e) (same : first = next)
    (firstFits : D.projection.apply first = A.restrict (change.apply parameter) sub)
    (nextFits : D.projection.apply next = A.restrict (change.apply parameter) sub) :
    readCoordinate coords sub first firstFits = readCoordinate coords sub next nextFits := by
  cases same
  rfl

private theorem lifted_read
    (first : DependentProduct.Section D.projection E.projection (change.apply parameter))
    (sub : CubeSub d e) (argument : (input change D).total.At e)
    (atArg : (input change D).projection.apply argument = B.restrict parameter sub) :
    (outputMap change D E).value.apply
        ((DependentProduct.liftedSection (inputMap change D) (outputMap change D E) (outputLift change D E) first).apply
          sub argument atArg) =
      first.apply sub ((inputMap change D).value.apply argument) (argument_fits change D parameter sub argument atArg) :=
  (outputLift change D E).lift_value argument _
    (first.atArgument sub ((inputMap change D).value.apply argument) (argument_fits change D parameter sub argument atArg))

private theorem mapped_reads
    {first : Coordinates D E (change.apply parameter)}
    {next : Coordinates (input change D) (output change D E) parameter}
    (same : HEq @first @next)
    (localSection : DependentProduct.Section (input change D).projection (output change D E).projection parameter)
    (checks : ∀ {e : Nat} (sub : CubeSub d e) (argument : (input change D).total.At e)
      (atNext : (input change D).projection.apply argument = B.restrict parameter sub),
      localSection.apply sub argument atNext = readCoordinate next sub argument atNext)
    (sub : CubeSub d e) (argument : D.total.At e)
    (atOld : D.projection.apply argument = A.restrict (change.apply parameter) sub) :
    (DependentProduct.mappedSection (inputMap change D) (outputMap change D E) (inputLift change D) localSection).apply
      sub argument atOld = readCoordinate first sub argument atOld := by
  let mapped := DependentProduct.mappedSection (inputMap change D) (outputMap change D E) (inputLift change D) localSection
  let lift := inputLift change D
  let chosen := lift.lift (B.restrict parameter sub) argument (atOld.trans (change.natural parameter sub))
  have atChosen : (input change D).projection.apply chosen = B.restrict parameter sub :=
    lift.lift_parameter _ argument _
  have projected : (inputMap change D).value.apply chosen = argument :=
    lift.lift_value _ argument _
  let atMapped := argument_fits change D parameter sub chosen atChosen
  exact (mapped.apply_arg_eq sub projected atMapped atOld).symm.trans
    ((DependentProduct.mappedSection_apply (inputMap change D) (outputMap change D E) lift
      localSection sub chosen atChosen atMapped).trans
      ((congrArg (outputMap change D E).value.apply (checks sub chosen atChosen)).trans
        ((readCoordinate_reindex change D E parameter same sub chosen atChosen atMapped).trans
          (read_arg_eq change D E parameter first sub projected atMapped atOld))))

/-- The original naturality and cube congruence requirements are
invariant under canonical change of the actual dependent domains. -/
theorem tests_reindex
    {first : Coordinates D E (change.apply parameter)}
    {next : Coordinates (input change D) (output change D E) parameter}
    (same : HEq @first @next) :
    Tests D E (change.apply parameter) first ↔
      Tests (input change D) (output change D E) parameter next := by
  rw [tests_iff_section, tests_iff_section]
  constructor
  · rintro ⟨old, checks⟩
    let pulled := DependentProduct.liftedSection (inputMap change D) (outputMap change D E) (outputLift change D E) old
    refine ⟨pulled, ?_⟩
    intro e sub argument atNext
    let atOld := argument_fits change D parameter sub argument atNext
    apply (outputLift change D E).ext
    · exact (pulled.atArgument sub argument atNext).trans (readCoordinate_at next sub argument atNext).symm
    · exact (lifted_read change D E parameter old sub argument atNext).trans
        ((checks sub ((inputMap change D).value.apply argument) atOld).trans
          (readCoordinate_reindex change D E parameter same sub argument atNext atOld).symm)
  · rintro ⟨localSection, checks⟩
    exact ⟨_, mapped_reads change D E parameter same localSection checks⟩

private theorem predicates_eq {A B : Type c} {P : A → Prop} {Q : B → Prop}
    (same : A = B) (checks : ∀ (a : A) (b : B), HEq a b → (P a ↔ Q b)) :
    HEq P Q := by
  cases same
  exact heq_of_eq (funext fun value => propext (checks value value HEq.rfl))

private theorem sameTests :
    HEq (Tests D E (change.apply parameter)) (Tests (input change D) (output change D E) parameter) :=
  predicates_eq (coordinates_reindex change D E parameter)
    (fun first next same => tests_reindex change D E parameter (first := first) (next := next) same)

private theorem subtype_values {A B : Type c} {P : A → Prop} {Q : B → Prop}
    (types : A = B) (conditions : HEq P Q) {first : Subtype P} {next : Subtype Q}
    (same : HEq first next) : HEq first.val next.val := by
  cases types
  cases eq_of_heq conditions
  cases eq_of_heq same
  rfl

/-- The normalized product fibres are equal as Lean types, including
the naturality and cube congruence of their complete functions. -/
theorem fibre_eq :
    Member D E (change.apply parameter) = Member (input change D) (output change D E) parameter := by
  let equal := coordinates_reindex change D E parameter
  have subtype {A B : Type (max u v)} {P : A → Prop} {Q : B → Prop}
      (types : A = B) (predicates : HEq P Q) : Subtype P = Subtype Q := by
    cases types
    cases eq_of_heq predicates
    rfl
  exact subtype equal (sameTests change D E parameter)


/-- The strict fibre identification reads the same whole ordinary
dependent section through the actual canonical product comparison. -/
theorem encoding_along
    (first : Member D E (change.apply parameter))
    (next : Member (input change D) (output change D E) parameter)
    (same : HEq first next) :
    (SmallDisplayedProducts.encodeMap D E).apply ⟨change.apply parameter, first⟩ =
      (DependentProduct.productMap (inputMap change D) (outputMap change D E) (inputLift change D)).value.apply
        ((SmallDisplayedProducts.encodeMap (input change D) (output change D E)).apply ⟨parameter, next⟩) := by
  have coordinates : HEq @first.val @next.val :=
    subtype_values (coordinates_reindex change D E parameter) (sameTests change D E parameter) same
  change (⟨change.apply parameter, SmallDisplayedProducts.Member.encode first⟩ :
      (DependentProduct.displayed D.projection E.projection).total.At d) =
    ⟨change.apply parameter,
      DependentProduct.mappedSection (inputMap change D) (outputMap change D E) (inputLift change D)
        (SmallDisplayedProducts.Member.encode next)⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply DependentProduct.Section.ext
  intro e sub argument atOld
  exact (mapped_reads change D E parameter coordinates (SmallDisplayedProducts.Member.encode next)
    (fun _ _ _ => rfl) sub argument atOld).symm


end Reindex

end NatCubical.Glue.Sections.StrictSmallProductCoordinates
