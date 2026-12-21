import CubicalFreeChosenCircleAtoms
import CubicalSignatureNativeTorusMotiveFiller
import CubicalSignatureBrownMappingPaths

namespace NatCubical.Glue.Sections.SignatureNativeAnchorPathChoiceObstruction

open BoundSides (CubeSub)
open FreeCircleInterpretation (terminal forget)
open FreeChosenCircleAtoms.ProbeTest (space)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (constant)

noncomputable section

private abbrev carrier := space 3 Bool
private abbrev project := forget.{0,0} carrier
private abbrev probe : CubeSub 3 2 := CubeSub.close false

private theorem read_generic {d : Nat} (value : carrier.At d) (sub : CubeSub d 3) :
    carrier.restrict value sub (genericCube 3) = value (Quot.mk _ sub) :=
  congrArg (fun q => value (Quot.mk _ q)) (cube_right_identity sub)

private def comp {d : Nat} (box : Box project d) : carrier.At d := fun name => by
  classical
  refine Quot.lift (fun q => if active : box.extent.holds q then
    (box.side.endpoint true).value q active (genericCube 3) else decide (box.extent.holds (q.thenDo probe))) ?_ name
  intro first next same
  by_cases active : box.extent.holds first
  · have nextActive := (box.extent.congruent same).mp active
    rw [dite_eq_left active, dite_eq_left nextActive]
    exact congrFun ((box.side.endpoint true).congruent same active nextActive) (genericCube 3)
  · have nextAway : ¬ box.extent.holds next := fun nextActive => active ((box.extent.congruent same).mpr nextActive)
    rw [dite_eq_right active, dite_eq_right nextAway]
    have reduced := box.extent.congruent (same.after probe)
    by_cases selected : box.extent.holds (first.thenDo probe)
    · rw [@decide_eq_true _ (Classical.propDecidable _) selected,
          @decide_eq_true _ (Classical.propDecidable _) (reduced.mp selected)]
    · rw [@decide_eq_false _ (Classical.propDecidable _) selected,
          @decide_eq_false _ (Classical.propDecidable _) (fun p => selected (reduced.mpr p))]

private def kan : Kan Cofibrations.original project where
  compose box _ := comp box
  atUpper _ _ := rfl
  natural box _ sub := by
    funext name
    induction name using Quot.ind with
    | mk q =>
      classical
      change (if active : box.extent.holds (sub.thenDo q) then
        (box.side.endpoint true).value (sub.thenDo q) active (genericCube 3)
        else decide (box.extent.holds ((sub.thenDo q).thenDo probe))) =
        (if active : box.extent.holds (sub.thenDo q) then
          (box.side.endpoint true).value (sub.thenDo q) active (genericCube 3)
          else decide (box.extent.holds (sub.thenDo (q.thenDo probe))))
      rw [cube_compose]
  full box _ whole := by
    funext name
    induction name using Quot.ind with
    | mk q =>
      classical
      have actual : box.extent.holds q := cube_left_identity q ▸ box.extent.stable whole q
      change (if active : box.extent.holds q then (box.side.endpoint true).value q active (genericCube 3)
        else decide (box.extent.holds (q.thenDo probe))) = _
      rw [dite_eq_left actual]
      have onWall := (box.side.endpoint true).natural CubeSub.identity q whole (box.extent.stable whole q)
      exact (congrFun ((onWall.trans ((box.side.endpoint true).congruent (fun _ _ => by rw [cube_left_identity]) _ actual)))
        (genericCube 3)).symm.trans (read_generic _ q)

private theorem read_away {d : Nat} (box : Box project d) (allowed : Cofibrations.original.allows box.extent)
    (sub : CubeSub d 3) (absent : ¬ box.extent.holds sub) :
    (kan.compose box allowed) (Quot.mk _ sub) = @decide (box.extent.holds (sub.thenDo probe)) (Classical.propDecidable _) := by
  classical
  change (if active : box.extent.holds sub then (box.side.endpoint true).value sub active (genericCube 3)
    else decide (box.extent.holds (sub.thenDo probe))) = _
  rw [dite_eq_right absent]

private abbrev olderZero := (Extent.newest 0 false).pull (CubeSub.weaken : CubeSub 1 2)
private abbrev jGuard := ((Extent.newest 1 false).union (Extent.newest 1 true)).union olderZero
private abbrev zero {d : Nat} : carrier.At d := fun _ => false
private abbrev terminalPoint {d : Nat} : (terminal.{0}).At d := PUnit.unit

private def ambientBox : Box project 2 where
  parameter := terminalPoint
  extent := jGuard
  cap := zero
  side := ⟨fun _ _ => zero, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  capAt := rfl
  sideAt _ _ := rfl
  lower _ _ := rfl

private def pointed : BasedIdentity.PointedFamily terminal.{0} where
  total := carrier
  over := project
  point := ⟨fun _ => zero, fun _ _ => rfl⟩
  atPoint _ := rfl

private def method : RelativeMapHomotopy (Map.identityMap terminal.{0}) pointed.over where
  line _ := zero
  lineAt _ := rfl
  natural _ _ := rfl

private theorem methodEnd : (method.atEnd true).value = pointed.point := rfl

private abbrev motive := SignatureNativeTorusMotiveFiller.motive pointed method methodEnd kan
private abbrev originalLine := SignatureNativeTorusMotiveFiller.line pointed method
private abbrev test := motive.box (pointed.reflValue (d := 0) PUnit.unit)

/-- The example uses the actual expanded CCHM box for a constant
    original method and reflexive argument, rather than only its guard. -/
theorem original_box : originalLine.compositionBox test.fillingBox = ambientBox := by
  apply Box.ext_components
  · rfl
  · apply Extent.ext_holds
    intro e sub
    constructor
    · rintro (walls | cap | nothing)
      · exact Or.inl walls
      · exact Or.inr cap
      · exact (Extent.empty_elim nothing).elim
    · rintro (walls | cap)
      · exact Or.inl walls
      · exact Or.inr (Or.inl cap)
  · rfl
  · intro e sub active other
    rcases active with (bottom | top) | original
    · exact originalLine.compositionBox_side_atEndpoint test.fillingBox false sub bottom _
    · exact originalLine.compositionBox_side_atEndpoint test.fillingBox true sub top _
    · refine (originalLine.compositionBox_side_atGiven test.fillingBox sub original _).trans ?_
      rcases original with cap | nothing
      · have filled := congrArg (fun x => x.2.value) (test.fillingWall_on_cap (exteriorMap sub) cap)
        exact (congrArg (fun x => carrier.restrict x (FibreAxes.specializePath (sub 0))) filled)
      · exact (Extent.empty_elim nothing).elim

private theorem allowed : Cofibrations.original.allows ambientBox.extent :=
  Cofibrations.original.union (Cofibrations.original.union
    (Extent.newest_allowed 1 false) (Extent.newest_allowed 1 true))
    (Cofibrations.original.pull (Extent.newest_allowed 0 false) CubeSub.weaken)

private def line : PathLine carrier project where
  line _ := terminalPoint
  natural _ _ := rfl
  endpoint _ := Map.identityMap _
  endpoint_at _ _ := rfl

private def liftConstant {d : Nat} (point : carrier.At d) : line.displayed.total.At d :=
  ⟨point, ⟨carrier.restrict point CubeSub.weaken, rfl, restrict_weaken_close carrier point⟩⟩

private def extBox : Box line.displayed.projection 2 where
  parameter := kan.cchmFilling.fill ambientBox allowed
  extent := ambientBox.extent
  cap := liftConstant zero
  side := ⟨fun _ _ => liftConstant zero, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  capAt := (kan.cchmFilling.lower ambientBox allowed).symm
  sideAt sub active := (kan.cchmFilling.onSide ambientBox allowed sub active).symm
  lower _ _ := rfl

private theorem j_proper : ¬ jGuard.holds CubeSub.identity := by
  rintro ((zeroFace | oneFace) | older)
  · have absurd := (Extent.newest_holds false CubeSub.identity).mp zeroFace
    change false = true at absurd
    cases absurd
  · have absurd := (Extent.newest_holds true CubeSub.identity).mp oneFace
    change false = true at absurd
    cases absurd
  · have absurd := (Extent.newest_holds false (CubeSub.weaken.thenDo CubeSub.identity)).mp older
    change false = true at absurd
    cases absurd

private theorem weaken_proper : ¬ jGuard.holds (CubeSub.weaken : CubeSub 2 3) := by
  intro active
  exact j_proper ((weaken_close 2 false) ▸ jGuard.stable active (CubeSub.close false))

private theorem ext_proper : ¬ (line.compositionBox extBox).extent.holds CubeSub.identity := by
  rintro ((zeroFace | oneFace) | given)
  · have absurd := (Extent.newest_holds false CubeSub.identity).mp zeroFace
    change false = true at absurd
    cases absurd
  · have absurd := (Extent.newest_holds true CubeSub.identity).mp oneFace
    change false = true at absurd
    cases absurd
  · exact weaken_proper ((cube_right_identity CubeSub.weaken) ▸ given)

/-- Even with constant partial tracks and both requested endpoints
    given by the same exact CCHM filler, the standard relative path
    operation can produce a nonconstant output on the expanded J guard. -/
theorem selected_path_not_constant :
    ((line.kan kan).compose extBox allowed).2.value ≠ (constant carrier).apply (kan.compose ambientBox allowed) := by
  intro same
  have observe := congrFun same (genericCube 3)
  change (kan.compose (line.compositionBox extBox) (line.compositionBox_allowed extBox allowed))
    (Quot.mk _ CubeSub.identity) = carrier.restrict (kan.compose ambientBox allowed) CubeSub.weaken (genericCube 3) at observe
  rw [read_generic, read_away _ _ _ ext_proper, read_away _ _ _ weaken_proper] at observe
  have extra : (line.compositionBox extBox).extent.holds (CubeSub.identity.thenDo probe) :=
    (cube_left_identity probe).symm ▸ Or.inl (Or.inl (Extent.newest_close_active 2 false))
  have absent : ¬ ambientBox.extent.holds (CubeSub.weaken.thenDo probe) :=
    fun active => j_proper ((weaken_close 2 false) ▸ active)
  have left := @decide_eq_true ((line.compositionBox extBox).extent.holds (CubeSub.identity.thenDo probe))
    (Classical.propDecidable _) extra
  have right := @decide_eq_false (ambientBox.extent.holds (CubeSub.weaken.thenDo probe)) (Classical.propDecidable _) absent
  rw [left, right] at observe
  contradiction


section NoLiteralClassifier

open BoundSides (Dimension)
open CCHMGeometry (Formula)

private def variables {d e : Nat} (index : Fin d → Fin e) : CubeSub d e :=
  fun i => .literal (index i) true

/-- Original faces cannot distinguish two probes that replace every
    clock by a variable, even when one probe identifies clocks. -/
theorem variable_probes {d e f : Nat} (face : Extent d)
    (allowed : Cofibrations.original.allows face) (first : Fin d → Fin e) (next : Fin d → Fin f) :
    face.holds (variables first) ↔ face.holds (variables next) := by
  obtain ⟨formula, exactFace⟩ := allowed
  rw [← exactFace, Extent.formula_holds, Extent.formula_holds]
  have evaluation {g : Nat} (index : Fin d → Fin g) (guard : Dimension d) :
      (guard.subst (variables index)).erase.holds [] = guard.erase.holds [] := by
    induction guard with
    | bottom => rfl
    | top => rfl
    | literal name positive => cases positive <;> rfl
    | meet left right a b =>
      change ((left.subst (variables index)).erase.holds [] && (right.subst (variables index)).erase.holds []) =
        (left.erase.holds [] && right.erase.holds [])
      rw [a, b]
    | join left right a b =>
      change ((left.subst (variables index)).erase.holds [] || (right.subst (variables index)).erase.holds []) =
        (left.erase.holds [] || right.erase.holds [])
      rw [a, b]
  rw [evaluation, evaluation]

private abbrev visibleNewest := Extent.newest 1 false
private abbrev visibleOther := (Extent.newest 0 false).pull (CubeSub.weaken : CubeSub 1 2)

private def wallContained {d : Nat} (probe : CubeSub 2 d) : Prop :=
  ∀ {e} (sub : CubeSub d e), visibleNewest.holds (probe.thenDo sub) → visibleOther.holds (probe.thenDo sub)

/-- Universal visibility over the given wall is not original-cofibrant
    in general, even when the given wall and the visibility condition
    each have a single explicit signed face. -/
theorem wall_containment_not_cofibrant :
    ¬ ∃ face : Extent 2, Cofibrations.original.allows face ∧
        ∀ {d} (probe : CubeSub 2 d), face.holds probe ↔ wallContained probe := by
  rintro ⟨face, allowed, reads⟩
  let diagonal : Fin 2 → Fin 1 := fun _ => 0
  have diagonalGood : wallContained (variables diagonal) := by
    intro e sub active
    exact (Extent.newest_holds false _).mpr ((Extent.newest_holds false _).mp active)
  have whole : wallContained (variables id) :=
    (reads _).mp ((variable_probes face allowed diagonal id).mp ((reads _).mpr diagonalGood))
  let probe : CubeSub 2 0 := Fin.cases .bottom (fun _ => .top)
  have onNewest : visibleNewest.holds ((variables id).thenDo probe) := by
    apply (Extent.newest_holds false _).mpr
    rfl
  have impossible := (Extent.newest_holds false _).mp (whole probe onNewest)
  change false = true at impossible
  contradiction

private def equalClock (q : CubeSub 2 3) : Prop := ∀ value, (q 0).erase.eval value = (q 1).erase.eval value

private def unequal (q : CubeSub 2 3) : Bool := @decide (¬ equalClock q) (Classical.propDecidable _)

private def tag : carrier.At 2 := Quot.lift unequal fun first next same => by
  classical
  have identical : equalClock first ↔ equalClock next :=
    ⟨fun equal val => (same 0 val).symm.trans ((equal val).trans (same 1 val)),
      fun equal val => (same 0 val).trans ((equal val).trans (same 1 val).symm)⟩
  unfold unequal
  exact (congrArg (fun p => @decide p (Classical.propDecidable _)) (propext (not_congr identical)))

private def identifyIndex : Fin 4 → Fin 3 := Fin.cases 0 (Fin.cases 1 (fun _ => 2))
private abbrev identify := variables identifyIndex
private abbrev keep := variables (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 4))
private abbrev forgetTwo := variables (fun i : Fin 2 => (⟨i.val+2, by omega⟩ : Fin 4))
private abbrev taggedCap : carrier.At 4 := carrier.restrict tag forgetTwo

private theorem tag_identified : carrier.restrict taggedCap identify = zero := by
  funext name
  induction name using Quot.ind with
  | mk q =>
    have same : equalClock ((forgetTwo.thenDo identify).thenDo q) := fun _ => rfl
    change unequal (forgetTwo.thenDo (identify.thenDo q)) = false
    rw [← cube_compose]
    exact @decide_eq_false (¬ equalClock ((forgetTwo.thenDo identify).thenDo q))
      (Classical.propDecidable _) (fun differs => differs same)

private theorem taggedCap_nonzero : taggedCap ≠ zero := by
  intro eq
  let observe : CubeSub 4 3 := Fin.cases .bottom (Fin.cases .bottom (Fin.cases (.literal 0 true) (fun _ => .literal 1 true)))
  have result := congrFun eq (Quot.mk _ observe)
  change unequal (forgetTwo.thenDo observe) = false at result
  have different : ¬ equalClock (forgetTwo.thenDo observe) := by
    intro same
    have no := same (fun lit => lit.1 == 0)
    change true = false at no
    contradiction
  have trueRead : unequal (forgetTwo.thenDo observe) = true :=
    @decide_eq_true (¬ equalClock (forgetTwo.thenDo observe)) (Classical.propDecidable _) different
  rw [trueRead] at result
  contradiction

private def candidate : Box project 4 where
  parameter := terminalPoint
  extent := (ambientBox.pull keep).extent
  cap := taggedCap
  side := {
    value sub _ := carrier.restrict (carrier.restrict taggedCap sub) CubeSub.weaken
    natural sub next _ _ := (restrict_weaken_lift carrier _ next).trans
      (congrArg (fun x => carrier.restrict x CubeSub.weaken) (carrier.compose taggedCap sub next))
    congruent same _ _ := congrArg (fun x => carrier.restrict x CubeSub.weaken) (carrier.congruent taggedCap same) }
  capAt := rfl
  sideAt _ _ := rfl
  lower sub _ := restrict_weaken_close carrier (carrier.restrict taggedCap sub) false

private abbrev expanded {d : Nat} : Box project ((d+1)+1) :=
  originalLine.compositionBox (motive.box (pointed.reflValue (d := d) PUnit.unit)).fillingBox

private abbrev found {d : Nat} (sub : CubeSub 4 d) : Prop :=
  ∃ (n : Nat) (probe : CubeSub ((n+1)+1) d), candidate.pull sub = (expanded (d := n)).pull probe

private theorem found_identify : found identify := by
  refine ⟨0, keep.thenDo identify, ?_⟩
  rw [show (expanded (d := 0)) = ambientBox from original_box]
  refine Box.ext_components rfl ?_ tag_identified ?_
  · exact Extent.ext_holds fun next => Iff.of_eq
      (congrArg (ambientBox.extent.holds) (cube_compose keep identify next).symm)
  · intro e sub _ _
    change carrier.restrict (carrier.restrict taggedCap (identify.thenDo sub)) CubeSub.weaken = zero
    rw [← carrier.compose, tag_identified]
    rfl

private theorem not_found_generic : ¬ found (CubeSub.identity : CubeSub 4 4) := by
  rintro ⟨n, probe, equal⟩
  apply taggedCap_nonzero
  exact ((carrier.identity taggedCap).symm.trans (congrArg Box.cap equal))

/-- Even for two identical constant methods, the raw pullback locus of
    their actual expanded J boxes in all parameter dimensions need not
    be an original face. The matching cap can become constant at a
    variable identification with every clock still generic. -/
theorem raw_test_locus_not_cofibrant :
    ¬ ∃ face : Extent 4, Cofibrations.original.allows face ∧
        ∀ {d} (sub : CubeSub 4 d), face.holds sub ↔ found sub := by
  rintro ⟨face, ok, captures⟩
  exact not_found_generic ((captures _).mp ((variable_probes face ok identifyIndex id).mp
    ((captures _).mpr found_identify)))

end NoLiteralClassifier

end
end NatCubical.Glue.Sections.SignatureNativeAnchorPathChoiceObstruction
