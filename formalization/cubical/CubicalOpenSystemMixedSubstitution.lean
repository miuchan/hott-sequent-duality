import CubicalOpenSystemSubstitutionLaws

namespace NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms

open BoundSides (CubeSub)

variable {Γ Δ Θ Ξ : List Family} {family binder : Family}

def OrdinarySubstitution.reindex (substitution : OrdinarySubstitution Γ Δ d) (map : CubeSub d e) :
    OrdinarySubstitution Γ Δ e :=
  fun {_} name => (substitution name).reindex map

private theorem observeRelated {first next : Option (CheckedTerm family d)}
    (same : Option.Rel CheckedTerm.Shape first next) :
    first.map (fun value => family.codes.denote value.code) =
      next.map (fun value => family.codes.denote value.code) :=
  option_rel_eq (related_map same _ _ (fun related => related.member_eq))

/-- Independently supplied arguments at the target cube may stand in
for pulled arguments when their observations agree at every probe. -/
theorem OrdinarySubstitution.instantiate_along
    (substitution : OrdinarySubstitution Γ Δ d) {map : CubeSub d e}
    {old : Environment Δ d} {new : Environment Δ e} (along : old.Along new map) :
    Environment.Along (OrdinarySubstitution.instantiate substitution old)
      (OrdinarySubstitution.instantiate (OrdinarySubstitution.reindex substitution map) new) map := by
  intro family name f probe
  simpa only [OrdinarySubstitution.instantiate, OrdinarySubstitution.reindex, OpenExpr.inferAt,
    Expr.inferAt, Option.map_map, Function.comp_def] using
    observeRelated ((substitution name).instantiate_after_reindex probe along)

/-- Ordinary substitution and signed reindexing can be interchanged
when the environments are related by the exterior signed map. -/
theorem OpenExpr.inferAt_mixed_interchange_along (term : OpenExpr Γ family d)
    (substitution : OrdinarySubstitution Γ Δ d) {map : CubeSub d e}
    {old : Environment Δ d} {new : Environment Δ e} (along : old.Along new map) (probe : CubeSub e f) :
    ((((term.substVars substitution).reindex map).inferAt new probe).map family.codes.denote) =
      (((term.reindex map).substVars (OrdinarySubstitution.reindex substitution map)).inferAt
        new probe).map family.codes.denote := by
  have first := observeRelated ((term.substVars substitution).instantiate_after_reindex probe along)
  have next := observeRelated (term.instantiate_after_reindex probe
    (OrdinarySubstitution.instantiate_along substitution along))
  have observesFirst :
      (((term.substVars substitution).reindex map).inferAt new probe).map family.codes.denote =
        ((term.substVars substitution).inferAt old (map.thenDo probe)).map family.codes.denote := by
    simpa only [OpenExpr.inferAt, Expr.inferAt, Option.map_map, Function.comp_def] using first
  have observesNext :
      ((term.reindex map).inferAt
        (OrdinarySubstitution.instantiate (OrdinarySubstitution.reindex substitution map) new) probe).map
          family.codes.denote =
        (term.inferAt (OrdinarySubstitution.instantiate substitution old) (map.thenDo probe)).map
          family.codes.denote := by
    simpa only [OpenExpr.inferAt, Expr.inferAt, Option.map_map, Function.comp_def] using next
  exact observesFirst.trans ((term.inferAt_after_subst substitution old (map.thenDo probe)).trans
    (observesNext.symm.trans
      ((term.reindex map).inferAt_after_subst (OrdinarySubstitution.reindex substitution map) new probe).symm))

theorem OpenExpr.inferAt_mixed_interchange (term : OpenExpr Γ family d)
    (substitution : OrdinarySubstitution Γ Δ d) (env : Environment Δ d)
    (map : CubeSub d e) (probe : CubeSub e f) :
    (((term.substVars substitution).reindex map).inferAt (env.reindex map) probe).map family.codes.denote =
      (((term.reindex map).substVars (OrdinarySubstitution.reindex substitution map)).inferAt
        (env.reindex map) probe).map family.codes.denote :=
  term.inferAt_mixed_interchange_along substitution (env.along_reindex map) probe

/-- A strict beta substitution commutes with a signed pull. Its
argument must still check at that probe before the body is returned. -/
theorem OpenExpr.cut_beta_reindex (argument : OpenExpr Γ binder d) (body : OpenExpr (binder :: Γ) family d)
    (env : Environment Γ d) (map : CubeSub d e) (probe : CubeSub e f) :
    (((argument.cut body).reindex map).inferAt (env.reindex map) probe).map family.codes.denote =
      (argument.inferAt env (map.thenDo probe)).bind (fun _ =>
        (((body.reindex map).substVars
          (OrdinarySubstitution.reindex (OrdinarySubstitution.single argument) map)).inferAt
            (env.reindex map) probe).map family.codes.denote) := by
  rw [(argument.cut body).inferAt_after_reindex env map probe, OpenExpr.cut_beta]
  apply congrArg ((argument.inferAt env (map.thenDo probe)).bind)
  funext _
  exact ((body.substVars (OrdinarySubstitution.single argument)).inferAt_after_reindex env map probe).symm.trans
    (body.inferAt_mixed_interchange (OrdinarySubstitution.single argument) env map probe)

/-- A mixed morphism first changes cube coordinates, then substitutes
ordinary terms typed in the target cube. -/
structure MixedSubstitution (source target : List Family) (d e : Nat) where
  cube : CubeSub d e
  ordinary : OrdinarySubstitution source target e

namespace MixedSubstitution

def act (morphism : MixedSubstitution Γ Δ d e) (term : OpenExpr Γ family d) : OpenExpr Δ family e :=
  (term.reindex morphism.cube).substVars morphism.ordinary

def identity (context : List Family) (d : Nat) : MixedSubstitution context context d d :=
  ⟨CubeSub.identity, OrdinarySubstitution.identity context d⟩

def thenDo (first : MixedSubstitution Γ Δ d e) (next : MixedSubstitution Δ Θ e f) :
    MixedSubstitution Γ Θ d f :=
  ⟨first.cube.thenDo next.cube, OrdinarySubstitution.thenDo
    (OrdinarySubstitution.reindex first.ordinary next.cube) next.ordinary⟩

def Along (morphism : MixedSubstitution Γ Δ d e) (old : Environment Γ d) (new : Environment Δ e) : Prop :=
  old.Along (OrdinarySubstitution.instantiate morphism.ordinary new) morphism.cube

theorem inferAt_along (morphism : MixedSubstitution Γ Δ d e) (term : OpenExpr Γ family d)
    {old : Environment Γ d} {new : Environment Δ e} (along : morphism.Along old new) (probe : CubeSub e f) :
    ((morphism.act term).inferAt new probe).map family.codes.denote =
      (term.inferAt old (morphism.cube.thenDo probe)).map family.codes.denote := by
  refine ((term.reindex morphism.cube).inferAt_after_subst morphism.ordinary new probe).trans ?_
  simpa only [OpenExpr.inferAt, Expr.inferAt, Option.map_map, Function.comp_def] using
    observeRelated (term.instantiate_after_reindex probe along)

theorem identity_along (env : Environment Γ d) : (identity Γ d).Along env env := by
  intro family name e probe
  change ((env name).inferAt probe).map family.codes.denote =
    ((env name).inferAt (CubeSub.identity.thenDo probe)).map family.codes.denote
  rw [cube_left_identity]

theorem thenDo_along {first : MixedSubstitution Γ Δ d e} {next : MixedSubstitution Δ Θ e f}
    {old : Environment Γ d} {middle : Environment Δ e} {new : Environment Θ f}
    (base : first.Along old middle) (step : next.Along middle new) :
    (first.thenDo next).Along old new := by
  intro family name g probe
  have composed := OrdinarySubstitution.instantiate_thenDo
    (OrdinarySubstitution.reindex first.ordinary next.cube) next.ordinary new name probe
  have pulled := OrdinarySubstitution.instantiate_along first.ordinary step name probe
  have inherited := base name (next.cube.thenDo probe)
  rw [← cube_compose] at inherited
  exact composed.trans (pulled.trans inherited)

/-- The written successive action and the mixed composite preserve
the same optional actual member. -/
theorem inferAt_thenDo {first : MixedSubstitution Γ Δ d e} {next : MixedSubstitution Δ Θ e f}
    {old : Environment Γ d} {middle : Environment Δ e} {new : Environment Θ f}
    (base : first.Along old middle) (step : next.Along middle new)
    (term : OpenExpr Γ family d) (probe : CubeSub f g) :
    ((next.act (first.act term)).inferAt new probe).map family.codes.denote =
      (((first.thenDo next).act term).inferAt new probe).map family.codes.denote := by
  have initial := first.inferAt_along term base (next.cube.thenDo probe)
  rw [← cube_compose] at initial
  exact (next.inferAt_along (first.act term) step probe).trans
    (initial.trans ((first.thenDo next).inferAt_along term (thenDo_along base step) probe).symm)

/-- Two compatible mixed presentations with equivalent cube maps
induce the same interpreted ordinary environment at every probe. -/
theorem environment_congruent {first next : MixedSubstitution Γ Δ d e}
    {old : Environment Γ d} {new : Environment Δ e} (same : CubeEquivalent first.cube next.cube)
    (left : first.Along old new) (right : next.Along old new) :
    Environment.Same (OrdinarySubstitution.instantiate first.ordinary new)
      (OrdinarySubstitution.instantiate next.ordinary new) := by
  intro family name f probe
  exact (left name probe).trans
    (((old name).inferAt_equivalent (same.after probe)).trans (right name probe).symm)

theorem inferAt_congruent {first next : MixedSubstitution Γ Δ d e}
    {old : Environment Γ d} {new : Environment Δ e} (same : CubeEquivalent first.cube next.cube)
    (left : first.Along old new) (right : next.Along old new)
    (term : OpenExpr Γ family d) (probe : CubeSub e f) :
    ((first.act term).inferAt new probe).map family.codes.denote =
      ((next.act term).inferAt new probe).map family.codes.denote := by
  exact (first.inferAt_along term left probe).trans
    (((term.instantiate old).inferAt_equivalent (same.after probe)).trans
      (next.inferAt_along term right probe).symm)

theorem inferAt_left_unit (morphism : MixedSubstitution Γ Δ d e)
    {old : Environment Γ d} {new : Environment Δ e} (along : morphism.Along old new)
    (term : OpenExpr Γ family d) (probe : CubeSub e f) :
    ((((identity Γ d).thenDo morphism).act term).inferAt new probe).map family.codes.denote =
      ((morphism.act term).inferAt new probe).map family.codes.denote := by
  apply inferAt_congruent _ (thenDo_along (identity_along old) along) along term probe
  intro name valuation
  change (((CubeSub.identity.thenDo morphism.cube) name).erase.eval valuation) = _
  rw [cube_left_identity]

theorem inferAt_right_unit (morphism : MixedSubstitution Γ Δ d e)
    {old : Environment Γ d} {new : Environment Δ e} (along : morphism.Along old new)
    (term : OpenExpr Γ family d) (probe : CubeSub e f) :
    (((morphism.thenDo (identity Δ e)).act term).inferAt new probe).map family.codes.denote =
      ((morphism.act term).inferAt new probe).map family.codes.denote := by
  apply inferAt_congruent _ (thenDo_along along (identity_along new)) along term probe
  intro name valuation
  change (((morphism.cube.thenDo CubeSub.identity) name).erase.eval valuation) = _
  rw [cube_right_identity]

theorem inferAt_identity (term : OpenExpr Γ family d) (env : Environment Γ d) (probe : CubeSub d e) :
    (((identity Γ d).act term).inferAt env probe).map family.codes.denote =
      (term.inferAt env probe).map family.codes.denote := by
  have same := (identity Γ d).inferAt_along term (identity_along env) probe
  simpa only [identity, cube_left_identity] using same

theorem inferAt_assoc {first : MixedSubstitution Γ Δ d e} {middle : MixedSubstitution Δ Θ e f}
    {last : MixedSubstitution Θ Ξ f g} {a : Environment Γ d} {b : Environment Δ e}
    {c : Environment Θ f} {z : Environment Ξ g}
    (firstAlong : first.Along a b) (middleAlong : middle.Along b c) (lastAlong : last.Along c z)
    (term : OpenExpr Γ family d) (probe : CubeSub g h) :
    ((((first.thenDo middle).thenDo last).act term).inferAt z probe).map family.codes.denote =
      (((first.thenDo (middle.thenDo last)).act term).inferAt z probe).map family.codes.denote := by
  have left := ((first.thenDo middle).thenDo last).inferAt_along term
    (thenDo_along (thenDo_along firstAlong middleAlong) lastAlong) probe
  have right := (first.thenDo (middle.thenDo last)).inferAt_along term
    (thenDo_along firstAlong (thenDo_along middleAlong lastAlong)) probe
  change _ = (term.inferAt a (((first.cube.thenDo middle.cube).thenDo last.cube).thenDo probe)).map
    family.codes.denote at left
  change _ = (term.inferAt a ((first.cube.thenDo (middle.cube.thenDo last.cube)).thenDo probe)).map
    family.codes.denote at right
  rw [cube_compose first.cube middle.cube last.cube] at left
  exact left.trans right.symm

end MixedSubstitution

namespace MixedExample

open ComposedKanInference.Example (discreteFamily)

private abbrev flags := discreteFamily Bool
private abbrev numerals := discreteFamily Nat

private def decoded (bound free : Bool) : Nat :=
  if bound then (if free then 9 else 7) else 3

private def view : Binary flags flags numerals where
  valid _ _ := True
  check _ _ := true
  check_iff _ _ := by simp
  evaluate bound free _ := ⟨(), decoded bound.2 free.2⟩
  code bound free _ := decoded bound free
  sound _ _ _ := rfl
  valid_restrict ready _ := ready
  natural _ _ := rfl

private def source : OpenExpr [flags, flags] numerals 1 :=
  .cut (.var .here)
    (.compose () (.binary view (.var .here) (.var (.there (.there .here))))
      (.cons (.literal 0 true)
        (.system () (.cons (.literal 1 true)
          (.binary view (.var .here) (.var (.there (.there .here)))) .nil)) .nil))

private def firstOrdinary : OrdinarySubstitution [flags, flags] [flags] 1 := by
  intro family name
  cases name with
  | here => exact .var .here
  | there old =>
    cases old with
    | here => exact .closed (.ordinary (.given false))
    | there impossible => cases impossible

private def secondOrdinary : OrdinarySubstitution [flags] [flags, flags] 0 := by
  intro family name
  cases name with
  | here => exact .var .here
  | there impossible => cases impossible

private def thirdOrdinary : OrdinarySubstitution [flags, flags] [] 0 := by
  intro family name
  cases name with
  | here => exact .closed (.ordinary (.given true))
  | there old =>
    cases old with
    | here => exact .closed (.ordinary (.given false))
    | there impossible => cases impossible

private def reversal : CubeSub 1 1 := fun index => .literal index false
private def lowerEndpoint : CubeSub 1 0 := fun _ => .bottom
private def upperEndpoint : CubeSub 1 0 := fun _ => .top

private def first : MixedSubstitution [flags, flags] [flags] 1 1 := ⟨reversal, firstOrdinary⟩
private def second : MixedSubstitution [flags] [flags, flags] 1 0 := ⟨lowerEndpoint, secondOrdinary⟩
private def third : MixedSubstitution [flags, flags] [] 0 0 := ⟨CubeSub.identity, thirdOrdinary⟩

private def empty {d : Nat} : Environment [] d := by
  intro family impossible
  cases impossible

private def one {d : Nat} : Environment [flags] d :=
  Environment.extend empty (.ordinary (.given true))

private def two {d : Nat} : Environment [flags, flags] d :=
  Environment.extend (Environment.extend empty (.ordinary (.given false))) (.ordinary (.given true))

private theorem firstAlong : first.Along (two (d := 1)) (one (d := 1)) := by
  intro family name e probe
  cases name with
  | here => rfl
  | there old =>
    cases old with
    | here => rfl
    | there impossible => cases impossible

private theorem secondAlong : second.Along (one (d := 1)) (two (d := 0)) := by
  intro family name e probe
  cases name with
  | here => rfl
  | there impossible => cases impossible

private theorem thirdAlong : third.Along (two (d := 0)) (empty (d := 0)) := by
  intro family name e probe
  cases name with
  | here => rfl
  | there old =>
    cases old with
    | here => rfl
    | there impossible => cases impossible

#guard (third.act (second.act (first.act source))).inferAt empty CubeSub.identity == some 7
#guard (((first.thenDo second).thenDo third).act source).inferAt empty CubeSub.identity == some 7
#guard ((first.thenDo (second.thenDo third)).act source).inferAt empty CubeSub.identity == some 7

theorem distinct_contexts_agree :
    ((((first.thenDo second).thenDo third).act source).inferAt empty CubeSub.identity).map numerals.codes.denote =
      (((first.thenDo (second.thenDo third)).act source).inferAt empty CubeSub.identity).map numerals.codes.denote :=
  MixedSubstitution.inferAt_assoc firstAlong secondAlong thirdAlong source CubeSub.identity

private def partialArgument : OpenExpr [] flags 1 :=
  .system () (.cons (.literal 0 true) (.closed (.ordinary (.given true))) .nil)

private def constantBody : OpenExpr [flags] numerals 1 := .closed (.ordinary (.given 7))

#guard ((partialArgument.cut constantBody).reindex reversal).inferAt empty lowerEndpoint == some 7
#guard (((partialArgument.cut constantBody).reindex reversal).inferAt empty upperEndpoint).isNone

end MixedExample
end NatCubical.Glue.Sections.ComposedKanInference.NestedSystems.OpenPrograms
