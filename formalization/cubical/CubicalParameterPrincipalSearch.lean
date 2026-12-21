import CubicalParameterUnifiedReduction
import CubicalParameterContextSearch

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw

/-- Decisions about matching dependent Pi/Sigma annotations and
recognizing globally full sides of an exterior parameter face. -/
structure PrincipalDecisions (registry : Conversions) where
  ordinary : ∀ {context : Presheaf.{0}} {count} {scope : Telescope context count} (term : ParameterRaw scope),
    Option {target : ParameterRaw scope // OrdinaryRootStep registry term target}
  ordinary_exhausted : ∀ {context : Presheaf.{0}} {count} {scope : Telescope context count}
    (term : ParameterRaw scope), ordinary term = none → ∀ target, ¬OrdinaryRootStep registry term target
  fullWall : ∀ {context : Presheaf.{0}} {count arity} {scope : Telescope context count}
    (written : CodedComposition scope arity), Option {index : Fin arity // written.Full index}
  fullWall_exhausted : ∀ {context : Presheaf.{0}} {count arity} {scope : Telescope context count}
    (written : CodedComposition scope arity), fullWall written = none → ∀ index, ¬written.Full index

namespace PrincipalDecisions

variable {registry : Conversions}

abbrev PrincipalReduct {context : Presheaf.{0}} {scope : Telescope context count} (term : ParameterRaw scope) :=
  {target : ParameterRaw scope // PrincipalStep registry term target}

private def boxHead (decisions : PrincipalDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
    (written : CodedComposition scope arity)
    (cap : ParameterRaw scope) (walls : (i : Fin arity) → ParameterRaw (written.sideScope i)) :
    Option (PrincipalReduct (registry := registry) (.compose written cap walls)) :=
  match written.parameterCheck registry cap walls with
  | none => none
  | some checked =>
    match choice : selectKanKernel written.formed with
    | some kernel => some ⟨_, .kan (.typed checked kernel choice)⟩
    | none => (decisions.fullWall written).map fun wall => ⟨_, .kan (.full checked wall.val wall.property)⟩

private def cubicalOrLeaf (decisions : PrincipalDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} (term : ParameterRaw scope) :
    Option (PrincipalReduct (registry := registry) term) :=
  match term with
  | .pathApply (.pathAbstract body) position => some ⟨_, .path (.inferredBeta body position)⟩
  | .pathApply (.pathAbstractAt stated lower upper body) position =>
    some ⟨_, .path (.declaredBeta stated lower upper body position)⟩
  | .unglue (.glue formed agreement base part) => some ⟨_, .glue (.beta formed agreement base part)⟩
  | .ascribeRussell formed meaning witness body =>
    match found : selectRussellCode registry formed meaning witness with
    | none => none
    | some code => some ⟨_, .russell (.selected formed meaning witness body code found)⟩
  | .compose written cap walls => decisions.boxHead written cap walls
  | .substitute target written (.given formed member) =>
    some ⟨_, .leaf (.given target written formed member)⟩
  | .substitute target written (.variable _ index) => some ⟨_, .leaf (.lookup target written index)⟩
  | .ascribe form (.given formed member) =>
    (ParameterSelectedArgument.select registry form (.given formed member)).map fun chosen =>
      ⟨_, .leaf (.ascribed formed member form chosen)⟩
  | _ => none

private theorem boxHead_not_none (decisions : PrincipalDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
    {written : CodedComposition scope arity} {cap target : ParameterRaw scope}
    {walls : (i : Fin arity) → ParameterRaw (written.sideScope i)}
    (move : written.ParameterHeadStep registry cap walls target) :
    decisions.boxHead written cap walls ≠ none := by
  intro empty
  cases move with
  | typed checked kernel choice =>
    simp only [boxHead, checked.check_complete] at empty
    split at empty
    · contradiction
    · rename_i absent
      rw [choice] at absent
      contradiction
  | full checked index full =>
    simp only [boxHead, checked.check_complete] at empty
    split at empty
    · contradiction
    · exact decisions.fullWall_exhausted written (Option.map_eq_none_iff.mp empty) index full

private theorem ordinary_or_structural (decisions : PrincipalDecisions registry)
    {context : Presheaf.{0}} {scope : Telescope context count} {term target : ParameterRaw scope}
    (move : PrincipalStep registry term target) :
    OrdinaryRootStep registry term target ∨ decisions.cubicalOrLeaf term ≠ none := by
  cases move with
  | ordinary step => exact .inl step
  | path step =>
    apply Or.inr
    cases step <;> simp [cubicalOrLeaf]
  | glue step =>
    apply Or.inr
    cases step <;> simp [cubicalOrLeaf]
  | russell step =>
    apply Or.inr
    cases step with
    | selected _ _ _ _ _ found =>
      intro absent
      simp only [cubicalOrLeaf] at absent
      split at absent
      · rename_i missing
        rw [found] at missing
        contradiction
      · contradiction
  | kan step => exact .inr (decisions.boxHead_not_none step)
  | leaf step =>
    apply Or.inr
    cases step with
    | given => simp [cubicalOrLeaf]
    | lookup => simp [cubicalOrLeaf]
    | ascribed _ _ _ chosen => simp [cubicalOrLeaf, chosen.select_complete]

/-- A root locator for the whole principal relation. At a declared
Path endpoint, beta already suffices to witness an available move. -/
def rootSelector (decisions : PrincipalDecisions registry) : RootSelector (principalRule registry) where
  next term :=
    ((decisions.ordinary term).map fun move => ⟨move.val, PrincipalStep.ordinary move.property⟩).orElse
      fun _ => decisions.cubicalOrLeaf term
  exhausted term absent target move := by
    have casesForRoot := decisions.ordinary_or_structural move
    cases ordinaryChoice : decisions.ordinary term with
    | some selected => simp [ordinaryChoice, Option.orElse] at absent
    | none =>
      have structuralAbsent : decisions.cubicalOrLeaf term = none := by
        simpa [ordinaryChoice, Option.orElse, principalRule] using absent
      exact casesForRoot.elim (decisions.ordinary_exhausted term ordinaryChoice target)
        (fun nonempty => nonempty structuralAbsent)

/-- Strong normalization, including all compatible positions, turns
the root locator into a normalizer with a checked reduction trace. -/
def normalize (decisions : PrincipalDecisions registry) {context : Presheaf.{0}}
    {scope : Telescope context count} (term : ParameterRaw scope) : FinishedReduction (principalRule registry) term :=
  let root := decisions.rootSelector
  normalizeWith (principalRule_decreases registry) root.locate
    (fun term absent => (root.locate_none_iff term).mp absent) term

theorem normalize_recheck (decisions : PrincipalDecisions registry) {context : Presheaf.{0}}
    {scope : Telescope context count} {term : ParameterRaw scope} {input : Typed scope}
    (accepted : term.infer registry = some input) :
    ∃ output, (decisions.normalize term).normal.infer registry = some output ∧
      input.inferredMember = output.inferredMember :=
  (decisions.normalize term).path.recheck (principalRule_preserves registry) accepted

end PrincipalDecisions

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterRaw
