import SyntacticCwFHoTTRelativePath
import SyntacticCwFHoTTSequentIdentity

namespace SyntacticCwF.HoTTComprehension

open HoTTJudgments (HasTerm PrincipalBeta TermEquality TypedPrincipalBeta identityArguments substitute_projection)
open HoTTSequent (identityArguments_lifted identityContext_lift)
open HoTTRaw (Sub Term)
open RawBinders (Expr Substitution)

variable {Γ : TelescopeContext}

private def pathPrefix (A : TypeAt Γ) : Hom (pathContext A) Γ :=
  thenDo (thenDo (project (pathType A)) (leftEndpoint A)) (project A)

private abbrev genericLeft (n : Nat) : Term (n+3) := .var (0 : Fin (n+1)).succ.succ
private abbrev genericRight (n : Nat) : Term (n+3) := .var (0 : Fin (n+2)).succ
private abbrev genericPath (n : Nat) : Term (n+3) := .var 0

private theorem raw_generic_arguments (A : TypeAt Γ) :
    ((pathPrefix A).val.under 3).thenDo (identityArguments (genericLeft Γ.size) (genericRight Γ.size) (genericPath Γ.size)) = Expr.var := by
  rw [identityArguments_lifted]
  funext address
  exact Fin.cases rfl (fun second => Fin.cases rfl (fun first => Fin.cases rfl (fun _ => rfl) first) second) address

private theorem generic_endpoints (A : TypeAt Γ) :
    HasTerm (pathContext A).written (genericLeft Γ.size) (pullType A (pathPrefix A)).val ∧
    HasTerm (pathContext A).written (genericRight Γ.size) (pullType A (pathPrefix A)).val := by
  let P := relativePath A
  have first := (member A P.source).property
  have second : HasTerm (pathContext A).written (genericRight Γ.size) (pullType A (thenDo P.target (project A))).val :=
    (member A P.target).property
  have overBase : thenDo P.target (project A) = pathPrefix A := rfl
  rw [overBase] at second
  exact ⟨first, second⟩

private theorem generic_has_path (A : TypeAt Γ) :
    HasTerm (pathContext A).written (genericPath Γ.size)
      (HoTTRaw.identity (pullType A (pathPrefix A)).val (genericLeft Γ.size) (genericRight Γ.size)) := by
  have found : HasTerm (pathContext A).written (genericPath Γ.size)
      (HoTTJudgments.weaken (HoTTJudgments.identityHypothesis A.val)) :=
    .var 0 (pathContext A).formed
  rw [HoTTJudgments.identityHypothesis, HoTTJudgments.weaken_identityType] at found
  have prefixRead : (pullType A (pathPrefix A)).val =
      HoTTJudgments.weaken (HoTTJudgments.weaken (HoTTJudgments.weaken A.val)) := by
    change A.val.substitute ((Substitution.projection Γ.size).thenDo
      ((Substitution.projection (Γ.size+1)).thenDo (Substitution.projection (Γ.size+2)))) = _
    rw [← Expr.substitute_comp, ← Expr.substitute_comp, substitute_projection, substitute_projection, substitute_projection]
  rw [prefixRead]
  exact found

/-- The written filler weakens the original motive and method across the three generic path coordinates. -/
def pathInductionTerm (A : TypeAt Γ) (C : TypeAt (pathContext A)) (branch : Term (Γ.size+1)) : Term (Γ.size+3) :=
  let base := (pathPrefix A).val
  HoTTRaw.j (A.val.substitute base) (C.val.substitute (base.under 3)) (branch.substitute base.lift)
    (genericLeft Γ.size) (genericRight Γ.size) (genericPath Γ.size)

/-- A method over the concrete diagonal fills the original motive on the actual path telescope. -/
theorem pathInduction_typed (A : TypeAt Γ) (C : TypeAt (pathContext A)) (branch : TermAt (pullType C (relativePath A).refl)) :
    HasTerm (pathContext A).written (pathInductionTerm A C branch.val) C.val := by
  let base := pathPrefix A
  let domain := pullType A base
  have lifted := identityContext_lift Γ.formed (pathContext A).formed A.property base.property
  have checkedMotive := C.property.substitute lifted
  have checkedBranch := branch.property.substitute (base.property.lift (pathContext A).formed A.property)
  have branchType : ((C.val.substitute (base.val.under 3)).substitute (HoTTRaw.identityDiagonal domain.val)) =
      ((C.val.substitute (relativePath A).refl.val).substitute base.val.lift) := by
    change (C.val.substitute (base.val.under 3)).substitute (HoTTRaw.identityDiagonal (A.val.substitute base.val)) =
      (C.val.substitute (HoTTRaw.identityDiagonal A.val)).substitute base.val.lift
    rw [Expr.substitute_comp, Expr.substitute_comp, HoTTRaw.identityDiagonal_exchange]
  have computed := HasTerm.j domain.property checkedMotive (branchType.symm ▸ checkedBranch)
    (generic_endpoints A).1 (generic_endpoints A).2 (generic_has_path A)
  have resultType : (C.val.substitute (base.val.under 3)).substitute
      (identityArguments (genericLeft Γ.size) (genericRight Γ.size) (genericPath Γ.size)) = C.val := by
    rw [Expr.substitute_comp, raw_generic_arguments, Expr.substitute_identity]
  exact resultType ▸ computed

/-- Restricting the filler along the written reflexivity map gives a genuine
    principal beta step to the original method at its original written type. -/
theorem pathInduction_beta (A : TypeAt Γ) (C : TypeAt (pathContext A)) (branch : TermAt (pullType C (relativePath A).refl)) :
    TypedPrincipalBeta (extend A).written ((pathInductionTerm A C branch.val).substitute (relativePath A).refl.val)
      branch.val (pullType C (relativePath A).refl).val := by
  let base : Sub Γ.size (Γ.size+3) := (pathPrefix A).val
  let diagonal : Sub (Γ.size+3) (Γ.size+1) := (relativePath A).refl.val
  let project : Sub Γ.size (Γ.size+1) := Substitution.projection Γ.size
  let point : Term (Γ.size+1) := .var 0
  have baseRead : base.thenDo diagonal = project := rfl
  have motiveRead : (base.under 3).thenDo (diagonal.under 3) = project.under 3 := by
    rw [← Substitution.under_thenDo, baseRead]
  have branchRead : base.lift.thenDo diagonal.lift = project.lift := by
    rw [← Substitution.lift_thenDo, baseRead]
  have pathRead : (genericPath Γ.size).substitute diagonal = HoTTRaw.refl (A.val.substitute project) point :=
    congrArg (fun domain => HoTTRaw.refl domain point) (substitute_projection A.val).symm
  have reduced : (branch.val.substitute project.lift).substitute (Substitution.termSection point) = branch.val := by
    rw [Expr.substitute_comp, Substitution.lift_projection_section, Expr.substitute_identity]
  have beta := PrincipalBeta.j (A.val.substitute project) (C.val.substitute (project.under 3))
    (branch.val.substitute project.lift) point
  rw [reduced] at beta
  refine ⟨?_, (pathInduction_typed A C branch).substitute (relativePath A).refl.property, branch.property⟩
  change PrincipalBeta
    ((HoTTRaw.j (A.val.substitute base) (C.val.substitute (base.under 3)) (branch.val.substitute base.lift)
      (genericLeft Γ.size) (genericRight Γ.size) (genericPath Γ.size)).substitute diagonal) branch.val
  rw [HoTTRaw.substitute_j, Expr.substitute_comp, Expr.substitute_comp, Expr.substitute_comp, baseRead, motiveRead]
  change PrincipalBeta (HoTTRaw.j (A.val.substitute project) (C.val.substitute (project.under 3))
    (branch.val.substitute (base.lift.thenDo diagonal.lift)) point point ((genericPath Γ.size).substitute diagonal)) branch.val
  rw [branchRead, pathRead]
  exact beta

/-- The filler of an arbitrary square against one display is strictly over
    the prescribed lower map. Its last coordinate on the upper edge computes
    to the prescribed one by a typed principal beta step. -/
theorem displayLift_beta {B : TelescopeContext} (A : TypeAt Γ) (R : TypeAt B)
    (upper : Hom (extend A) (extend R)) (lower : Hom (pathContext A) B)
    (square : thenDo upper (project R) = thenDo (relativePath A).refl lower) :
    ∃ lifted : Hom (pathContext A) (extend R),
      thenDo lifted (project R) = lower ∧
        TypedPrincipalBeta (extend A).written ((thenDo (relativePath A).refl lifted).val (0 : Fin (B.size+1)))
          (upper.val (0 : Fin (B.size+1))) (pullType (pullType R lower) (relativePath A).refl).val := by
  let C := pullType R lower
  have typeRead : pullType C (relativePath A).refl = pullType R (thenDo upper (project R)) :=
    (pullType_comp R lower (relativePath A).refl).trans (congrArg (pullType R) square.symm)
  have upperAt : HasTerm (extend A).written (upper.val (0 : Fin (B.size+1)))
      (pullType R (thenDo upper (project R))).val := (member R upper).property
  let method : TermAt (pullType C (relativePath A).refl) :=
    ⟨upper.val (0 : Fin (B.size+1)), (congrArg Subtype.val typeRead).symm ▸ upperAt⟩
  let lifted := pair R lower ⟨pathInductionTerm A C method.val, pathInduction_typed A C method⟩
  exact ⟨lifted, rfl, pathInduction_beta A C method⟩

/-- Componentwise typed equality at the first substitution's actual lookup types. -/
def CoordinatesEqual {X Y : TelescopeContext} (first next : Hom X Y) : Prop :=
  ∀ position, TermEquality X.written (first.val position) (next.val position)
    ((Y.written.lookup position).substitute first.val)

theorem CoordinatesEqual.pull {X Y Z : TelescopeContext} {first next : Hom X Y}
    (equation : CoordinatesEqual first next) (map : Hom Z X) :
    CoordinatesEqual (thenDo map first) (thenDo map next) := by
  intro position
  have read := (equation position).substitute map.property
  rw [Expr.substitute_comp] at read
  exact read

/-- In a square with strict lower and earlier coordinates, a typed computation
    of the newest coordinate supplies componentwise conversion of the upper leg. -/
theorem CoordinatesEqual.lift {W T B : TelescopeContext} (R : TypeAt B) (diagonal : Hom W T)
    (upper : Hom W (extend R)) (lower : Hom T B) (lifted : Hom T (extend R))
    (square : thenDo upper (project R) = thenDo diagonal lower) (lowerRead : thenDo lifted (project R) = lower)
    (equation : TermEquality W.written ((thenDo diagonal lifted).val (0 : Fin (B.size+1)))
      (upper.val (0 : Fin (B.size+1))) (pullType (pullType R lower) diagonal).val) :
    CoordinatesEqual (thenDo diagonal lifted) upper := by
  let back := thenDo diagonal lifted
  have oldRead : thenDo back (project R) = thenDo upper (project R) := by
    calc
      _ = thenDo diagonal (thenDo lifted (project R)) := contexts.assoc _ _ _
      _ = _ := (congrArg (thenDo diagonal) lowerRead).trans square.symm
  intro position
  change TermEquality W.written (back.val position) (upper.val position)
    (((extend R).written.lookup position).substitute back.val)
  refine Fin.cases ?_ (fun earlier => ?_) position
  · have typeRead : (HoTTJudgments.weaken R.val).substitute back.val =
        (pullType (pullType R lower) diagonal).val := by
      rw [← substitute_projection R.val, Expr.substitute_comp]
      change (pullType R (thenDo back (project R))).val = _
      rw [oldRead, square, ← pullType_comp]
    exact typeRead.symm ▸ equation
  · have checked : HasTerm W.written (back.val earlier.succ)
        (((extend R).written.lookup earlier.succ).substitute back.val) :=
      (HasTerm.var earlier.succ (extend R).formed).substitute back.property
    have unchanged : back.val earlier.succ = upper.val earlier.succ := congrFun (congrArg Subtype.val oldRead) earlier
    rw [← unchanged]
    exact .refl checked

/-- The relative reflexivity square against any display fills up to typed
    componentwise conversion. Every earlier coordinate commutes strictly. -/
theorem displayLift_coordinates {B : TelescopeContext} (A : TypeAt Γ) (R : TypeAt B)
    (upper : Hom (extend A) (extend R)) (lower : Hom (pathContext A) B)
    (square : thenDo upper (project R) = thenDo (relativePath A).refl lower) :
    ∃ lifted : Hom (pathContext A) (extend R),
      thenDo lifted (project R) = lower ∧ CoordinatesEqual (thenDo (relativePath A).refl lifted) upper := by
  obtain ⟨lifted, lowerRead, beta⟩ := displayLift_beta A R upper lower square
  exact ⟨lifted, lowerRead, CoordinatesEqual.lift R (relativePath A).refl upper lower lifted square lowerRead beta.equality⟩

/-- Elimination of a written contextual path includes the computation of
    its method in the source term equality judgment. -/
structure PathElimination {X : TelescopeContext} (P : ContextPath contexts X) where
  fill : (family : TypeAt P.total) → TermAt (pullType family P.refl) → TermAt family
  computes : ∀ (family : TypeAt P.total) (method : TermAt (pullType family P.refl)),
    TermEquality X.written ((fill family method).val.substitute P.refl.val) method.val (pullType family P.refl).val

def relativeElimination (A : TypeAt Γ) : PathElimination (relativePath A) where
  fill C method := ⟨pathInductionTerm A C method.val, pathInduction_typed A C method⟩
  computes C method := (pathInduction_beta A C method).equality

/-- Contextual path induction solves a strict written square with a display
    projection. Its original upper leg is recovered in source term equality. -/
theorem PathElimination.displayLift {X B : TelescopeContext} {P : ContextPath contexts X} (elimination : PathElimination P)
    (R : TypeAt B) (upper : Hom X (extend R)) (lower : Hom P.total B)
    (square : thenDo upper (project R) = thenDo P.refl lower) :
    ∃ lifted : Hom P.total (extend R), thenDo lifted (project R) = lower ∧ CoordinatesEqual (thenDo P.refl lifted) upper := by
  let C := pullType R lower
  have typeRead : pullType C P.refl = pullType R (thenDo upper (project R)) :=
    (pullType_comp R lower P.refl).trans (congrArg (pullType R) square.symm)
  have upperAt : HasTerm X.written (upper.val (0 : Fin (B.size+1)))
      (pullType R (thenDo upper (project R))).val := (member R upper).property
  let method : TermAt (pullType C P.refl) :=
    ⟨upper.val (0 : Fin (B.size+1)), (congrArg Subtype.val typeRead).symm ▸ upperAt⟩
  let lifted := pair R lower (elimination.fill C method)
  exact ⟨lifted, rfl, CoordinatesEqual.lift R P.refl upper lower lifted square rfl (elimination.computes C method)⟩

end SyntacticCwF.HoTTComprehension
