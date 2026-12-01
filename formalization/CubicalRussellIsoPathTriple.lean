import CubicalRussellIsoPathSquare

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u

namespace FibrantIso

variable {context : Presheaf.{0}} {A B C D : Fibrant.{0,u} context}

theorem thenIso_assoc (first : FibrantIso A B) (second : FibrantIso B C) (third : FibrantIso C D) :
    (first.thenIso second).thenIso third = first.thenIso (second.thenIso third) := by
  apply FibrantIso.eq_of_forward
  exact FamilyMap.equal_of_value_eq (fun _ => rfl)

theorem relabel_target_eq (atB : B = C) (first : FibrantIso A B) (next : FibrantIso A C)
    (agrees : ∀ {n : Nat} (member : A.family.total.At n),
      HEq (first.forward.value.apply member) (next.forward.value.apply member)) :
    relabel rfl atB first = next := by
  subst C
  apply FibrantIso.eq_of_forward
  exact FamilyMap.equal_of_value_eq (fun member => eq_of_heq (agrees member))

/-- Pulling back a composite isomorphism recovers the two pulled-back
    maps and their chosen operations exactly. -/
theorem reindex_then (first : FibrantIso A B) (next : FibrantIso B C)
    {localContext : Presheaf.{0}} (change : Map localContext context) :
    (first.thenIso next).reindex change = (first.reindex change).thenIso (next.reindex change) := by
  apply FibrantIso.eq_of_forward
  apply FamilyMap.equal_of_value_eq
  intro d member
  apply (C.family.reindexLift change).ext
  · exact (((first.thenIso next).reindex change).forward.over member).trans
      (((first.reindex change).thenIso (next.reindex change)).forward.over member).symm
  · refine ((first.thenIso next).reindex_forward_project change member).trans ?_
    exact ((next.reindex_forward_project change ((first.reindex change).forward.value.apply member)).trans
      (congrArg next.forward.value.apply (first.reindex_forward_project change member))).symm

end FibrantIso

namespace Russell.IsoPath

variable {d : Nat} {A B C D : RussellCode.{u} d}
variable (first : FibrantIso A B) (next : FibrantIso B C) (last : FibrantIso C D)

private theorem cast_heq {A B : Type u} (same : A = B) (member : A) :
    HEq (cast same member) member := by
  subst B
  rfl

private theorem second_eq_heq {I : Type} {F : I → Type u} {before after : Sigma F}
    (same : before = after) : HEq before.2 after.2 := by
  subst after
  rfl

private theorem total_heq {context : Presheaf.{0}} {left right : Fibrant.{0,u} context}
    (same : left = right) {n : Nat} (site : context.At n)
    {before : left.family.fibre site} {after : right.family.fibre site} (members : HEq before after) :
    HEq (⟨site, before⟩ : left.family.total.At n) (⟨site, after⟩ : right.family.total.At n) := by
  subst right
  cases members
  rfl

/-- At a generalized point outside the zero branch, the next iso
    acts on the literal selected B fibre. -/
theorem step_on_other {e : Nat} (site : (representable (d+1)).At e) (inactive : zeroAt site ≠ true)
    (before : (code first).family.fibre site) (after : (code (first.thenIso next)).family.fibre site)
    (agrees : FibrantIso.onFibre next.forward ((uaExterior d).apply site)
      (cast (fibre_if_false (A := A) (B := B) site inactive) before) =
      cast (fibre_if_false (A := A) (B := C) site inactive) after) :
    (step first next).forward.value.apply ⟨site, before⟩ = ⟨site, after⟩ := by
  apply step_raw_match
  let m := (uaExterior d).apply site
  refine Sigma.ext ?_ ?_
  · exact ((next.reindex (uaExterior d)).forward.over ⟨site, encodeAt first site before⟩)
  · exact (next.reindex_member_heq (uaExterior d) site (encodeAt first site before)).trans
      (heq_of_eq ((congrArg (FibrantIso.onFibre next.forward m) (encode_false first site inactive before)).trans
        (agrees.trans (encode_false (first.thenIso next) site inactive after).symm)))

/-- Passing through two consecutive changes of the target is exactly
    the same code isomorphism as using their composite. -/
theorem step_assoc :
    FibrantIso.relabel rfl (congrArg code (FibrantIso.thenIso_assoc first next last))
      ((step first next).thenIso (step (first.thenIso next) last)) =
    step first (next.thenIso last) := by
  apply FibrantIso.relabel_target_eq
  intro e member
  let site := member.1
  let comp := first.thenIso next
  let endA := (first.thenIso next).thenIso last
  let endB := first.thenIso (next.thenIso last)
  have endEquality : code endA = code endB := congrArg code (FibrantIso.thenIso_assoc first next last)
  by_cases zero : zeroAt site = true
  · let a := cast (fibre_if_true (A := A) (B := B) site zero) member.2
    let mid := cast (fibre_if_true (A := A) (B := C) site zero).symm a
    let left := cast (fibre_if_true (A := A) (B := D) site zero).symm a
    let right := cast (fibre_if_true (A := A) (B := D) site zero).symm a
    have midpoint : HEq member.2 mid := (cast_heq _ member.2).symm.trans (cast_heq _ a).symm
    have firstAction := step_on_zero first next site zero member.2 mid midpoint
    have nextAction := step_on_zero comp last site zero mid left ((cast_heq _ a).trans (cast_heq _ a).symm)
    have endAction := step_on_zero first (next.thenIso last) site zero member.2 right
      ((cast_heq _ member.2).symm.trans (cast_heq _ a).symm)
    have leftAction := (congrArg (step comp last).forward.value.apply firstAction).trans nextAction
    exact (heq_of_eq leftAction).trans ((total_heq endEquality site (HEq.rfl : HEq left right)).trans (heq_of_eq endAction).symm)
  · let outer := (uaExterior d).apply site
    let b := cast (fibre_if_false (A := A) (B := B) site zero) member.2
    let c := FibrantIso.onFibre next.forward outer b
    let out := FibrantIso.onFibre last.forward outer c
    let mid := cast (fibre_if_false (A := A) (B := C) site zero).symm c
    let left := cast (fibre_if_false (A := A) (B := D) site zero).symm out
    let right := cast (fibre_if_false (A := A) (B := D) site zero).symm out
    have firstAction := step_on_other first next site zero member.2 mid (by
      change c = cast (fibre_if_false (A := A) (B := C) site zero) mid
      simp [mid])
    have nextAction := step_on_other comp last site zero mid left (by
      change FibrantIso.onFibre last.forward outer
        (cast (fibre_if_false (A := A) (B := C) site zero) mid) =
          cast (fibre_if_false (A := A) (B := D) site zero) left
      simp [mid, left, out])
    have endAction := step_on_other first (next.thenIso last) site zero member.2 right (by
      change FibrantIso.onFibre (next.thenIso last).forward outer b =
        cast (fibre_if_false (A := A) (B := D) site zero) right
      simpa [right, out, c] using (FibrantIso.onFibre_then_heq next last outer b).symm)
    have leftAction := (congrArg (step comp last).forward.value.apply firstAction).trans nextAction
    exact (heq_of_eq leftAction).trans ((total_heq endEquality site (HEq.rfl : HEq left right)).trans (heq_of_eq endAction).symm)

/-- Iterate the exact two-iso square on three composable isomorphisms. -/
def tripleCube : RussellCode.{u} (((d+1)+1)+1) :=
  compositionSquare (step first next) (step (first.thenIso next) last)

theorem tripleCube_bottom :
    russellUniverse.restrict (tripleCube first next last) (CubeSub.close false) =
      compositionSquare first next :=
  compositionSquare_bottom (step first next) (step (first.thenIso next) last)

private theorem code_iso_heq {n : Nat} {W X Y Z : RussellCode.{u} n}
    (left : W = Y) (right : X = Z) {first : FibrantIso W X} {next : FibrantIso Y Z} (same : HEq first next) :
    code first = code next := by
  subst Y Z
  cases same
  rfl

theorem tripleCube_top :
    russellUniverse.restrict (tripleCube first next last) (CubeSub.close true) =
      compositionSquare first (next.thenIso last) :=
  (compositionSquare_top (step first next) (step (first.thenIso next) last)).trans
    (code_iso_heq rfl (congrArg code (FibrantIso.thenIso_assoc first next last))
      ((FibrantIso.relabel_heq rfl (congrArg code (FibrantIso.thenIso_assoc first next last))
        ((step first next).thenIso (step (first.thenIso next) last))).symm.trans
          (heq_of_eq (step_assoc first next last))))

theorem tripleCube_left :
    russellUniverse.restrict (tripleCube first next last) ((CubeSub.close false : CubeSub ((d+1)+1) (d+1)).lift) =
      (code first).reindex (uaExterior (d+1)) :=
  compositionSquare_left (step first next) (step (first.thenIso next) last)

theorem tripleCube_right :
    russellUniverse.restrict (tripleCube first next last) ((CubeSub.close true : CubeSub ((d+1)+1) (d+1)).lift) =
      compositionSquare (first.thenIso next) last :=
  compositionSquare_right (step first next) (step (first.thenIso next) last)

private theorem zeroAt_preserved {e k : Nat} (name : CubeSub d e) (site : (representable (e+1)).At k) :
    zeroAt ((cubeMap name.lift).apply site) = zeroAt site := by
  induction site using Quot.ind with
  | mk sub => rfl

section ReindexStep

variable {e : Nat} (name : CubeSub d e)

private abbrev change := cubeMap name
private abbrev lifted := cubeMap name.lift
private abbrev firstLocal := first.reindex (change name)
private abbrev nextLocal := next.reindex (change name)

private theorem step_target_pull :
    (code (first.thenIso next)).reindex (lifted name) = code ((firstLocal first name).thenIso (nextLocal next name)) :=
  (code_pull (first.thenIso next) name).trans (congrArg code (first.reindex_then next (change name)))

private abbrev sourceInclude :=
  (code first).family.realizedMap (lifted name) (congrArg Fibrant.family (code_pull first name))

private abbrev targetInclude :=
  (code (first.thenIso next)).family.realizedMap (lifted name)
    (congrArg Fibrant.family (step_target_pull first next name))

private theorem step_commutes {k : Nat}
    (member : (code (firstLocal first name)).family.total.At k) :
    (step first next).forward.value.apply ((sourceInclude first name).value.apply member) =
      (targetInclude first next name).value.apply ((step (firstLocal first name) (nextLocal next name)).forward.value.apply member) := by
  let localIso := step (firstLocal first name) (nextLocal next name)
  let chosen := localIso.forward.value.apply member
  let site := (lifted name).apply member.1
  let projected := (sourceInclude first name).value.apply member
  let target := (targetInclude first next name).value.apply chosen
  have beforeAt : projected.1 = site := (sourceInclude first name).over member
  have afterAt : target.1 = site :=
    ((targetInclude first next name).over chosen).trans (congrArg (lifted name).apply (localIso.forward.over member))
  let before := cast (congrArg (code first).family.fibre beforeAt) projected.2
  let after := cast (congrArg (code (first.thenIso next)).family.fibre afterAt) target.2
  have left : (⟨site, before⟩ : (code first).family.total.At k) = projected :=
    Sigma.ext beforeAt.symm (cast_heq _ _)
  have right : (⟨site, after⟩ : (code (first.thenIso next)).family.total.At k) = target :=
    Sigma.ext afterAt.symm (cast_heq _ _)
  have beforeMember : HEq before member.2 := (cast_heq _ _).trans
    ((code first).family.realizedMap_value (lifted name) (congrArg Fibrant.family (code_pull first name)) member)
  have afterMember : HEq after chosen.2 := (cast_heq _ _).trans
    ((code (first.thenIso next)).family.realizedMap_value (lifted name)
      (congrArg Fibrant.family (step_target_pull first next name)) chosen)
  refine (congrArg (step first next).forward.value.apply left.symm).trans ?_
  refine Eq.trans ?_ right
  by_cases zero : zeroAt member.1 = true
  · let localAfter := cast ((fibre_if_true (A := russellUniverse.restrict A name) (B := russellUniverse.restrict C name)
      member.1 zero).symm) (cast (fibre_if_true (A := russellUniverse.restrict A name)
        (B := russellUniverse.restrict B name) member.1 zero) member.2)
    have localId : HEq member.2 localAfter := (cast_heq _ _).symm.trans (cast_heq _ _).symm
    have selected := step_on_zero (firstLocal first name) (nextLocal next name) member.1 zero member.2 localAfter localId
    have aligned := (second_eq_heq selected : HEq chosen.2 localAfter)
    exact step_on_zero first next site ((zeroAt_preserved name member.1).trans zero) before after
      (beforeMember.trans (localId.trans (aligned.symm.trans afterMember.symm)))
  · let outside := fun hit => zero ((zeroAt_preserved name member.1).symm.trans hit)
    let localIn := cast (fibre_if_false (A := russellUniverse.restrict A name)
      (B := russellUniverse.restrict B name) member.1 zero) member.2
    let localLocation := (uaExterior e).apply member.1
    let localOut := FibrantIso.onFibre (nextLocal next name).forward localLocation localIn
    let localAfter := cast (fibre_if_false (A := russellUniverse.restrict A name)
      (B := russellUniverse.restrict C name) member.1 zero).symm localOut
    have chosenEq := step_on_other (firstLocal first name) (nextLocal next name) member.1 zero member.2 localAfter (by
      change localOut = cast (fibre_if_false (A := russellUniverse.restrict A name)
        (B := russellUniverse.restrict C name) member.1 zero) localAfter
      let h := fibre_if_false (A := russellUniverse.restrict A name)
        (B := russellUniverse.restrict C name) member.1 zero
      exact ((cast_cast h.symm h localOut).trans (cast_eq _ _)).symm)
    have selected : HEq chosen.2 localAfter := second_eq_heq chosenEq
    let actualIn := cast (fibre_if_false (A := A) (B := B) site outside) before
    let actualOut := cast (fibre_if_false (A := A) (B := C) site outside) after
    have names : (uaExterior d).apply site = (change name).apply localLocation :=
      congrArg (fun map => map.apply member.1) (UaReindex.drop_square name)
    have values : HEq actualIn localIn := (cast_heq _ _).trans (beforeMember.trans (cast_heq _ _).symm)
    have outputs : HEq localOut actualOut :=
      (cast_heq _ localOut).symm.trans (selected.symm.trans (afterMember.symm.trans (cast_heq _ after).symm))
    exact step_on_other first next site outside before after
      (eq_of_heq ((next.onFibre_pull_heq (change name) _ _ names actualIn localIn values).trans outputs))

/-- The step isomorphism itself commutes with reindexing after
    naming the source and target by the exact code-pullback equations. -/
theorem step_reindex :
    FibrantIso.relabel (code_pull first name) (step_target_pull first next name)
      ((step first next).reindex (lifted name)) =
        step (firstLocal first name) (nextLocal next name) :=
  FibrantIso.reindex_eq_of_projects (step first next) (lifted name) (code_pull first name)
    (step_target_pull first next name) (step (firstLocal first name) (nextLocal next name))
    (step_commutes first next name)

theorem compositionSquare_pull :
    russellUniverse.restrict (compositionSquare first next) name.lift.lift =
      compositionSquare (firstLocal first name) (nextLocal next name) :=
  (code_pull (step first next) name.lift).trans
    (code_iso_heq (code_pull first name) (step_target_pull first next name)
      ((FibrantIso.relabel_heq (code_pull first name) (step_target_pull first next name)
        ((step first next).reindex (lifted name))).symm.trans
        (heq_of_eq (step_reindex first next name))))

end ReindexStep


private theorem square_of_heq {n : Nat} {W X Y W' X' Y' : RussellCode.{u} n}
    (atFirst : W = W') (atMiddle : X = X') (atLast : Y = Y')
    {first : FibrantIso W X} {next : FibrantIso X Y} {first' : FibrantIso W' X'} {next' : FibrantIso X' Y'}
    (firstEq : HEq first first') (nextEq : HEq next next') :
    compositionSquare first next = compositionSquare first' next' := by
  subst W' X' Y'
  cases firstEq
  cases nextEq
  rfl

private theorem step_end_one :
    FibrantIso.relabel (code_endpoint first true) (code_endpoint (first.thenIso next) true)
      ((step first next).reindex (cubeMap (CubeSub.close true))) = next :=
  FibrantIso.reindex_eq_of_projects (step first next) (cubeMap (CubeSub.close true))
    (code_endpoint first true) (code_endpoint (first.thenIso next) true) next (step_right first next)

/-- Closing the original axis at one drops the first isomorphism, and
    leaves the exact composition square of the other two. -/
theorem tripleCube_original_one :
    russellUniverse.restrict (tripleCube first next last) ((CubeSub.close true : CubeSub (d+1) d).lift.lift) =
      compositionSquare next last := by
  let cut : CubeSub (d+1) d := CubeSub.close true
  let firstStep := step first next
  let nextStep := step (first.thenIso next) last
  let atA := code_endpoint first true
  let atB := code_endpoint (first.thenIso next) true
  let atC := code_endpoint ((first.thenIso next).thenIso last) true
  have one : HEq (firstStep.reindex (cubeMap cut)) next :=
    (FibrantIso.relabel_heq atA atB (firstStep.reindex (cubeMap cut))).symm.trans
      (heq_of_eq (step_end_one first next))
  have two : HEq (nextStep.reindex (cubeMap cut)) last :=
    (FibrantIso.relabel_heq atB atC (nextStep.reindex (cubeMap cut))).symm.trans
      (heq_of_eq (step_end_one (first.thenIso next) last))
  exact (compositionSquare_pull firstStep nextStep cut).trans (square_of_heq atA atB atC one two)

private theorem zero_at_name {k : Nat} (name : (representable d).At k) :
    zeroAt ((cubeMap (CubeSub.close false)).apply name) = true := by
  induction name using Quot.ind with
  | mk sub => rfl

private theorem step_initial_fixed {A B C : RussellCode.{u} d} (first : FibrantIso A B) (next : FibrantIso B C) :
    FixedOn (step first next) (CubeSub.close false : CubeSub (d+1) d) := by
  intro k site name identified before after same
  exact step_on_zero first next site ((congrArg zeroAt identified).symm.trans (zero_at_name name)) before after same

/-- Closing the original axis at zero produces the original first code,
    degenerate along both remaining coordinates. -/
theorem tripleCube_original_zero :
    russellUniverse.restrict (tripleCube first next last) ((CubeSub.close false : CubeSub (d+1) d).lift.lift) =
      (A.reindex (uaExterior d)).reindex (uaExterior (d+1)) := by
  let firstStep := step first next
  let nextStep := step (first.thenIso next) last
  let cut : CubeSub (d+1) d := CubeSub.close false
  have ab := (code_endpoint first false).trans (code_endpoint (first.thenIso next) false).symm
  have bc := (code_endpoint (first.thenIso next) false).trans (code_endpoint ((first.thenIso next).thenIso last) false).symm
  exact (compositionSquare_relative firstStep nextStep cut ab bc
    (step_initial_fixed first next) (step_initial_fixed (first.thenIso next) last)).trans
      (congrArg (fun type : RussellCode.{u} d => (type.reindex (uaExterior d)).reindex (uaExterior (d+1)))
        (code_endpoint ((first.thenIso next).thenIso last) false))

/-- The whole triple comparison stays literally fixed on any named face
    where the successive comparison maps are fibre identifications. -/
theorem tripleCube_relative {e : Nat} (name : CubeSub d e)
    (ab : russellUniverse.restrict A name = russellUniverse.restrict B name)
    (bc : russellUniverse.restrict B name = russellUniverse.restrict C name)
    (cd : russellUniverse.restrict C name = russellUniverse.restrict D name)
    (firstFixed : FixedOn first name) (nextFixed : FixedOn next name) (lastFixed : FixedOn last name) :
    russellUniverse.restrict (tripleCube first next last) name.lift.lift.lift =
      (((russellUniverse.restrict D name).reindex (uaExterior e)).reindex (uaExterior (e+1))).reindex (uaExterior ((e+1)+1)) := by
  let inter := first.thenIso next
  let full := (first.thenIso next).thenIso last
  have interFixed : FixedOn inter name := fixed_then first next name ab firstFixed nextFixed
  have fullFixed : FixedOn full name := fixed_then inter last name (ab.trans bc) interFixed lastFixed
  have lowerEdge := code_relative first name ab firstFixed
  have interEdge := code_relative inter name (ab.trans bc) interFixed
  have fullEdge := code_relative full name (ab.trans (bc.trans cd)) fullFixed
  have lowerEq := lowerEdge.trans ((congrArg (fun type : RussellCode.{u} e => type.reindex (uaExterior e)) bc).trans interEdge.symm)
  have upperEq := interEdge.trans ((congrArg (fun type : RussellCode.{u} e => type.reindex (uaExterior e)) cd).trans fullEdge.symm)
  exact (compositionSquare_relative (step first next) (step inter last) name.lift lowerEq upperEq
    (step_fixed first next name nextFixed) (step_fixed inter last name lastFixed)).trans
      (congrArg (fun type : RussellCode.{u} (e+1) => (type.reindex (uaExterior (e+1))).reindex (uaExterior ((e+1)+1))) fullEdge)


end Russell.IsoPath

end NatCubical.Glue.Sections
