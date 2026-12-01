import CubicalLocalPathCuts

namespace NatCubical.DependentVectors.PathCuts

open BoundSides (CubeSub Covers Dimension Profile liftProfile pullCube signed)
open CCHMGeometry (Consistent)
open SimpleFunctions (ChartImage)

private theorem pullOne (sub : CubeSub d e) (literal : Fin d × Bool) :
    pullCube sub [literal] = ((sub literal.1).signed literal.2).clauses := by
  rcases literal with ⟨name, side⟩
  simp [pullCube, BoundSides.profileDimension, Dimension.subst, Dimension.clauses]

private theorem clauses_holds (dimension : Dimension d) (chart : Profile d) :
    dimension.erase.holds (signed chart) = true ↔
      ∃ face ∈ dimension.clauses, Covers chart face := by
  rw [CCHMGeometry.holds_iff_clause, Dimension.erase_clauses]
  constructor
  · rintro ⟨_, found, forced⟩
    obtain ⟨face, present, rfl⟩ := List.mem_map.mp found
    refine ⟨face, present, fun literal member => ?_⟩
    obtain ⟨seen, inChart, same⟩ := List.mem_map.mp (forced _ (List.mem_map.mpr ⟨literal, member, rfl⟩))
    have exactLiteral : seen = literal :=
      Prod.ext (Fin.ext (congrArg Prod.fst same)) (congrArg (fun literal : Nat × Bool => literal.2) same)
    exact exactLiteral ▸ inChart
  · rintro ⟨face, member, forced⟩
    refine ⟨signed face, List.mem_map.mpr ⟨face, member, rfl⟩, ?_⟩
    intro _ present
    obtain ⟨literal, inFace, rfl⟩ := List.mem_map.mp present
    exact List.mem_map.mpr ⟨literal, forced literal inFace, rfl⟩

/-- Endpoint forcing for a path argument in the signed face geometry. -/
def EndpointForced (chart : Profile d) (argument : Dimension d) (side : Bool) : Prop :=
  ChartImage (pathArgument argument) [(0, side)] chart

def endpointForcedB (chart : Profile d) (argument : Dimension d) (side : Bool) : Bool :=
  (pullCube (pathArgument argument) [(0, side)]).any (BoundSides.coversB chart)

theorem endpointForcedB_iff (chart : Profile d) (argument : Dimension d) (side : Bool) :
    endpointForcedB chart argument side = true ↔ EndpointForced chart argument side := by
  simp only [endpointForcedB, EndpointForced, ChartImage, List.any_eq_true, BoundSides.coversB_iff]

theorem endpointForced_iff_semantic (chart : Profile d) (argument : Dimension d)
    (valid : Consistent (signed chart)) (side : Bool) :
    EndpointForced chart argument side ↔
      ∀ valuation, (CCHMGeometry.specialize (signed chart) argument.erase).eval valuation = side := by
  unfold EndpointForced ChartImage
  rw [pullOne]
  change (∃ face ∈ (argument.signed side).clauses, Covers chart face) ↔ _
  have signedFormula : (argument.signed side).erase = CCHMGeometry.endpoint argument.erase side := by
    cases side <;> simp [Dimension.signed, CCHMGeometry.endpoint, Dimension.erase_neg]
  rw [← clauses_holds (argument.signed side), signedFormula]
  exact CCHMGeometry.forces_endpoint _ valid _ _

theorem EndpointForced.refine {chart scope : Profile d} {argument : Dimension d} {side : Bool}
    (forced : EndpointForced chart argument side) (covered : Covers scope chart) :
    EndpointForced scope argument side :=
  let ⟨face, member, active⟩ := forced
  ⟨face, member, covered.trans active⟩

theorem EndpointForced.reindex {source : Profile d} {argument : Dimension d} {side : Bool}
    (forced : EndpointForced source argument side) (sub : CubeSub d e) {target : Profile e}
    (image : ChartImage sub source target) : EndpointForced target (argument.subst sub) side := by
  obtain ⟨previous, found, covers⟩ := forced
  obtain ⟨face, pulled, ready⟩ := BoundSides.pullCube_restrict sub covers image
  have both := (BoundSides.pullCube_compose_member (pathArgument argument) sub [(0, side)] face).mpr
    ⟨previous, found, pulled⟩
  rw [← pathArgument_natural] at both
  obtain ⟨middle, middleMember, last⟩ := (BoundSides.pullCube_compose_member _ _ _ _).mp both
  have identityAtBinder : pullCube sub.lift [(0, side)] = [[(0, side)]] := by
    rw [pullOne]
    cases side <;> rfl
  rw [identityAtBinder, List.mem_singleton] at middleMember
  subst middle
  exact ⟨face, last, ready⟩

/-- Compare every signed literal on the current chart and all its
    consistent refinements. This will be preserved under a fresh binder. -/
def CubesAgree (chart : Profile e) (first next : CubeSub d e) : Prop :=
  ∀ scope : Profile e, Covers scope chart → Consistent (signed scope) →
    ∀ literal : Fin d × Bool, ChartImage first [literal] scope ↔ ChartImage next [literal] scope

theorem CubesAgree.refine {chart target : Profile e} {first next : CubeSub d e}
    (same : CubesAgree chart first next) (covers : Covers target chart) : CubesAgree target first next :=
  fun scope onTarget valid literal => same scope (onTarget.trans covers) valid literal

theorem CubesAgree.symm {chart : Profile e} {first next : CubeSub d e}
    (same : CubesAgree chart first next) : CubesAgree chart next first :=
  fun scope covers valid literal => (same scope covers valid literal).symm

private theorem imageAppend (sub : CubeSub d e) (first next : Profile d) (scope : Profile e) :
    ChartImage sub (first ++ next) scope ↔ ChartImage sub first scope ∧ ChartImage sub next scope := by
  constructor
  · intro h
    exact ⟨BoundSides.pullCube_restrict sub (BoundSides.covers_append_left _ _) h,
      BoundSides.pullCube_restrict sub (BoundSides.covers_append_right _ _) h⟩
  · rintro ⟨⟨l, inLeft, left⟩, ⟨r, inRight, right⟩⟩
    refine ⟨l ++ r, ?_, fun literal member => ?_⟩
    · rw [BoundSides.pullCube_append]
      exact List.mem_flatMap.mpr ⟨l, inLeft, List.mem_map.mpr ⟨r, inRight, rfl⟩⟩
    · rcases List.mem_append.mp member with before | after
      · exact left literal before
      · exact right literal after

theorem CubesAgree.guards {chart : Profile e} {first next : CubeSub d e}
    (same : CubesAgree chart first next) {scope : Profile e} (covers : Covers scope chart)
    (valid : Consistent (signed scope)) (face : Profile d) :
    ChartImage first face scope ↔ ChartImage next face scope := by
  induction face with
  | nil => simp only [ChartImage, pullCube, BoundSides.profileDimension, Dimension.subst, Dimension.clauses]
  | cons literal rest ih =>
    change ChartImage first ([literal] ++ rest) scope ↔ ChartImage next ([literal] ++ rest) scope
    rw [imageAppend, imageAppend]
    exact and_congr (same scope covers valid literal) ih

private def outerProfile (scope : Profile (d+1)) : Profile d :=
  scope.filterMap (fun literal => Fin.cases none (fun name => some (name, literal.2)) literal.1)

private theorem memOuter (scope : Profile (d+1)) (literal : Fin d × Bool) :
    literal ∈ outerProfile scope ↔ (literal.1.succ, literal.2) ∈ scope := by
  constructor
  · intro member
    obtain ⟨pair, inside, projected⟩ := List.mem_filterMap.mp member
    rcases pair with ⟨name, positive⟩
    refine Fin.cases ?_ (fun outer => ?_) name inside projected
    · intro _ falseEq; cases falseEq
    · intro member same
      have agrees := Option.some.inj same
      exact (congrArg (fun p : Fin d × Bool => (p.1.succ,p.2)) agrees) ▸ member
  · intro member
    exact List.mem_filterMap.mpr ⟨(literal.1.succ, literal.2), member, rfl⟩

private theorem coversLift_iff (scope : Profile (d+1)) (chart : Profile d) :
    Covers scope (liftProfile chart) ↔ Covers (outerProfile scope) chart := by
  constructor
  · intro covers literal member
    exact (memOuter scope literal).mpr (covers _ (List.mem_map.mpr ⟨literal, member, rfl⟩))
  · intro covers _ member
    obtain ⟨literal, inChart, rfl⟩ := List.mem_map.mp member
    exact (memOuter scope literal).mp (covers literal inChart)

private theorem outerValid {scope : Profile (d+1)} (valid : Consistent (signed scope)) :
    Consistent (signed (outerProfile scope)) := by
  intro literal first next
  obtain ⟨a, aIn, rfl⟩ := List.mem_map.mp first
  obtain ⟨b, bIn, equal⟩ := List.mem_map.mp next
  have names : b.1 = a.1 := Fin.ext (congrArg Prod.fst equal)
  have flags : b.2 = !a.2 := congrArg Prod.snd equal
  exact valid (a.1.succ.val, a.2)
    (List.mem_map.mpr ⟨(a.1.succ, a.2), (memOuter _ _).mp aIn, rfl⟩)
    (List.mem_map.mpr ⟨(b.1.succ, b.2), (memOuter _ _).mp bIn, by
      simp only [names, flags, CCHMGeometry.opposite]⟩)

private theorem imageLift_iff (sub : CubeSub d e) (source : Profile d) (scope : Profile (e+1)) :
    ChartImage sub.lift (liftProfile source) scope ↔ ChartImage sub source (outerProfile scope) := by
  unfold ChartImage
  rw [BoundSides.pullCube_liftProfile]
  constructor
  · rintro ⟨_, member, covered⟩
    obtain ⟨face, pulled, rfl⟩ := List.mem_map.mp member
    exact ⟨face, pulled, (coversLift_iff _ _).mp covered⟩
  · rintro ⟨face, pulled, covered⟩
    exact ⟨liftProfile face, List.mem_map.mpr ⟨face, pulled, rfl⟩, (coversLift_iff _ _).mpr covered⟩

theorem CubesAgree.lift {chart : Profile e} {first next : CubeSub d e}
    (same : CubesAgree chart first next) : CubesAgree (liftProfile chart) first.lift next.lift := by
  intro scope covers valid literal
  obtain ⟨name, side⟩ := literal
  refine Fin.cases ?_ (fun old => ?_) name
  · unfold ChartImage
    rw [pullOne, pullOne]
    rfl
  · change ChartImage first.lift (liftProfile [(old, side)]) scope ↔
      ChartImage next.lift (liftProfile [(old, side)]) scope
    rw [imageLift_iff, imageLift_iff]
    exact same _ ((coversLift_iff _ _).mp covers) (outerValid valid) (old, side)

theorem EndpointForced.cubesAgree {chart : Profile d} {argument : Dimension d} {side : Bool}
    (forced : EndpointForced chart argument side) : CubesAgree chart (pathArgument argument) (CubeSub.close side) := by
  intro scope covers valid pair
  obtain ⟨name, sign⟩ := pair
  refine Fin.cases ?_ (fun other => ?_) name
  · change EndpointForced scope argument sign ↔ ChartImage (CubeSub.close side) [(0, sign)] scope
    by_cases same : sign = side
    · subst sign
      constructor
      · intro _
        unfold ChartImage
        rw [pullOne]
        refine ⟨[], ?_, BoundSides.covers_empty _⟩
        cases side <;> exact List.mem_cons_self
      · intro _
        exact forced.refine covers
    · constructor
      · intro impossible
        have atSide := (endpointForced_iff_semantic _ _ valid _).mp (forced.refine covers)
        have atOther := (endpointForced_iff_semantic _ _ valid _).mp impossible
        exact (same ((atOther (fun _ => false)).symm.trans (atSide (fun _ => false)))).elim
      · intro impossible
        unfold ChartImage at impossible
        rw [pullOne] at impossible
        cases side <;> cases sign <;> simp_all [CubeSub.close, Dimension.signed, Dimension.neg, Dimension.clauses]
  · unfold ChartImage
    rw [pullOne, pullOne]
    rfl

/-- Chart-local agreement of cube maps preserves native source
    equations, including recursively bound moving side lines and
    arbitrary guard clause expansions. -/
theorem nativeSubstitutions_agree (term : BoundSides.Expr v d) (typed : BoundSides.Typed term)
    {first next : CubeSub d e} {chart : Profile e} (same : CubesAgree chart first next) :
    BoundSides.Eqn chart (BoundSides.substituteCube first term) (BoundSides.substituteCube next term) := by
  refine BoundSides.Expr.rec
    (motive_1 := fun d term => ∀ {e} {first next : CubeSub d e} {chart : Profile e}, BoundSides.Typed term →
      CubesAgree chart first next →
        BoundSides.Eqn chart (BoundSides.substituteCube first term) (BoundSides.substituteCube next term))
    (motive_2 := fun d rows => ∀ row ∈ rows.entries,
      ∀ {e} {first next : CubeSub (d+1) e} {chart : Profile e}, BoundSides.Typed row.2 →
        CubesAgree chart first next →
          BoundSides.Eqn chart (BoundSides.substituteCube first row.2) (BoundSides.substituteCube next row.2))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ term typed same
  · intros
    exact .refl .zero
  · intro _ index _ _ _ _ _ _
    exact .refl (.var index)
  · intro _ _ ih _ _ _ _ typed same
    exact .succ (ih typed.unSucc same)
  · intro _ _ ih _ _ _ _ typed same
    cases typed with | pred inner => exact .pred (ih inner same)
  · intro _ cap side capIH sideIH _ first next chart typed agreement
    have lineTyped (row : _ × _) (member : row ∈ side.entries) : BoundSides.Typed row.2 := by
      cases typed with | box _ lines _ _ _ _ => exact lines row member
    refine BoundSides.Eqn.boxScopedRows_of_matches (typed.substituteCube first) (typed.substituteCube next)
      (capIH typed.cap agreement) ?_ ?_
    · intro row member valid
      obtain ⟨old, inSide, pulled, exactLine⟩ := BoundSides.substituteCubeSide_origin member
      obtain ⟨face, nextPull, ready⟩ :=
        (agreement.guards (BoundSides.covers_append_left _ _) valid old.1).mp
          ⟨row.1, pulled, BoundSides.covers_append_right _ _⟩
      refine ⟨⟨face, BoundSides.substituteCube next.lift old.2,
        BoundSides.substituteCubeSide_branch next inSide nextPull, ready⟩, ?_⟩
      rw [← exactLine]
      exact sideIH old inSide (lineTyped old inSide) (agreement.refine (BoundSides.covers_append_left _ _)).lift
    · intro row member valid
      obtain ⟨old, inSide, pulled, exactLine⟩ := BoundSides.substituteCubeSide_origin member
      obtain ⟨face, nextPull, ready⟩ :=
        (agreement.guards (BoundSides.covers_append_left _ _) valid old.1).mpr
          ⟨row.1, pulled, BoundSides.covers_append_right _ _⟩
      refine ⟨⟨face, BoundSides.substituteCube first.lift old.2,
        BoundSides.substituteCubeSide_branch first inSide nextPull, ready⟩, ?_⟩
      rw [← exactLine]
      exact sideIH old inSide (lineTyped old inSide) (agreement.refine (BoundSides.covers_append_left _ _)).lift
  · intro _ _ absent
    cases absent
  · intro _ face line rest lineIH restIH row member
    simp only [BoundSides.System.entries, List.mem_cons] at member
    rcases member with rfl | remaining
    · exact lineIH
    · exact restIH row remaining

theorem simpleReindex_agree (term : SimpleFunctions.Term Γ d A)
    {first next : CubeSub d e} {chart : Profile e} (same : CubesAgree chart first next) :
    SimpleFunctions.SimpleEq chart (term.reindex first) (term.reindex next) := by
  induction term with
  | var slot => exact .refl _
  | lam body ih => exact .lam (ih same)
  | app function argument ihFun ihArg => exact .app (ihFun same) (ihArg same)
  | natOp code typed args ih =>
    exact (SimpleFunctions.SimpleEq.payload (nativeSubstitutions_agree code typed same) _).trans
      (.natArgs _ _ (fun slot => ih slot same))

theorem familyReindex_agree (family : Family Γ d)
    {first next : CubeSub d e} {chart : Profile e} (same : CubesAgree chart first next) :
    FamilyEq chart (family.reindex first) (family.reindex next) := by
  induction family with
  | base type => exact .base type
  | vec index => exact .vec (simpleReindex_agree index same)
  | piNat body ih => exact .piNat (ih same)

theorem EndpointForced.familyEq {chart : Profile d} {argument : Dimension d} {side : Bool}
    (forced : EndpointForced chart argument side) (family : Family Γ (d+1)) :
    FamilyEq chart (family.reindex (pathArgument argument)) (family.reindex (CubeSub.close side)) :=
  familyReindex_agree family forced.cubesAgree

inductive ContextSupport (chart : Profile d) : LocalContext Γ d → LocalContext Γ d → Prop
  | nil : ContextSupport chart [] []
  | cons : FamilyEq chart first next → ContextSupport chart before after →
      ContextSupport chart (first :: before) (next :: after)

theorem contextReindex_agree (ctx : LocalContext Γ d)
    {first next : CubeSub d e} {chart : Profile e} (same : CubesAgree chart first next) :
    ContextSupport chart (ctx.reindex first) (ctx.reindex next) := by
  induction ctx with
  | nil => exact .nil
  | cons family rest ih => exact .cons (familyReindex_agree family same) ih

/-- A semantic endpoint branch returns a normalized term in the actual
    endpoint telescope, with explicit comparison of the original
    family and all original local declarations on the chart. -/
structure EndpointReadback (chart : Profile d) (argument : Dimension d)
    {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    (boundary : PathBoundary lineContext family) where
  side : Bool
  forced : EndpointForced chart argument side
  familyEq : FamilyEq chart (family.reindex (pathArgument argument)) (family.reindex (CubeSub.close side))
  contextEq : ContextSupport chart (lineContext.reindex (pathArgument argument)) (lineContext.reindex (CubeSub.close side))
  term : LocalTerm Γ d (lineContext.reindex (CubeSub.close side)) (family.reindex (CubeSub.close side))
  eq : LocalDirectedConversion (boundary.endpoint side) term

private def endpointReadback {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    (boundary : PathBoundary lineContext family)
    {chart : Profile d} {argument : Dimension d} {side : Bool}
    (forced : EndpointForced chart argument side) : EndpointReadback chart argument boundary :=
  ⟨side, forced, forced.familyEq family, contextReindex_agree lineContext forced.cubesAgree,
    (normalizeLocalContext (boundary.endpoint side)).result,
    reductionPath_equation (normalizeLocalContext (boundary.endpoint side)).reached⟩

def semanticEndpoint (chart : Profile d) {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    (boundary : PathBoundary lineContext family) (argument : Dimension d) :
    Option (EndpointReadback chart argument boundary) :=
  if zero : endpointForcedB chart argument false = true then
    some (endpointReadback boundary ((endpointForcedB_iff _ _ _).mp zero))
  else if one : endpointForcedB chart argument true = true then
    some (endpointReadback boundary ((endpointForcedB_iff _ _ _).mp one))
  else none

theorem semanticEndpoint_isSome_iff (chart : Profile d) {lineContext : LocalContext Γ (d+1)}
    {family : Family Γ (d+1)} (boundary : PathBoundary lineContext family)
    (argument : Dimension d) :
    (semanticEndpoint chart boundary argument).isSome = true ↔ ∃ side, EndpointForced chart argument side := by
  unfold semanticEndpoint
  split
  · rename_i zero
    exact ⟨fun _ => ⟨false, (endpointForcedB_iff _ _ _).mp zero⟩, fun _ => rfl⟩
  · rename_i notZero
    split
    · rename_i one
      exact ⟨fun _ => ⟨true, (endpointForcedB_iff _ _ _).mp one⟩, fun _ => rfl⟩
    · rename_i notOne
      constructor
      · intro impossible
        cases impossible
      · rintro ⟨side, forced⟩
        cases side
        · exact (notZero ((endpointForcedB_iff _ _ _).mpr forced)).elim
        · exact (notOne ((endpointForcedB_iff _ _ _).mpr forced)).elim

theorem semanticEndpoint_reindex_isSome {source : Profile d} {argument : Dimension d}
    {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    {targetContext : LocalContext Δ (e+1)}
    (boundary : PathBoundary lineContext family) (sub : PathMixedSubstitution lineContext targetContext)
    {target : Profile e} (image : ChartImage sub.exterior source target)
    (accepted : (semanticEndpoint source boundary argument).isSome = true) :
    (semanticEndpoint target (boundary.substMixed sub) (argument.subst sub.exterior)).isSome = true := by
  obtain ⟨side, forced⟩ := (semanticEndpoint_isSome_iff _ _ _).mp accepted
  exact (semanticEndpoint_isSome_iff _ _ _).mpr ⟨side, forced.reindex sub.exterior image⟩

/-- Exact directed comparison remains a separate question in the
    intrinsic syntax, since its families and contexts are indexed by
    literal codes. This certificate includes the actual casts. -/
structure ExactEndpointApplication {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    {boundary : PathBoundary lineContext family} (path : DependentPath boundary)
    (argument : Dimension d) (side : Bool) : Type where
  contextEq : lineContext.reindex (pathArgument argument) = lineContext.reindex (CubeSub.close side)
  familyEq : family.reindex (pathArgument argument) = family.reindex (CubeSub.close side)
  directed : LocalDirectedConversion
    ((path.apply argument).castContext contextEq |>.castFamily familyEq) (boundary.endpoint side)

def checkExactEndpoint {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    {boundary : PathBoundary lineContext family} (path : DependentPath boundary)
    (argument : Dimension d) (side : Bool) : Option (ExactEndpointApplication path argument side) :=
  if contextEq : lineContext.reindex (pathArgument argument) = lineContext.reindex (CubeSub.close side) then
    if familyEq : family.reindex (pathArgument argument) = family.reindex (CubeSub.close side) then
      let actual := (path.apply argument).castContext contextEq |>.castFamily familyEq
      if same : checkLocalDirectedConversion actual (boundary.endpoint side) = true then
        some ⟨contextEq, familyEq, (checkLocalDirectedConversion_iff _ _).mp same⟩
      else none
    else none
  else none

theorem checkExactEndpoint_isSome_iff {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    {boundary : PathBoundary lineContext family} (path : DependentPath boundary) (argument : Dimension d) (side : Bool) :
    (checkExactEndpoint path argument side).isSome = true ↔ Nonempty (ExactEndpointApplication path argument side) := by
  constructor
  · intro accepted
    cases found : checkExactEndpoint path argument side with
    | none => simp [found] at accepted
    | some certificate => exact ⟨certificate⟩
  · rintro ⟨certificate⟩
    unfold checkExactEndpoint
    split
    · rename_i first
      split
      · rename_i next
        have forced := (checkLocalDirectedConversion_iff _ _).mpr certificate.directed
        simp only [forced, dite_true, Option.isSome_some]
      · rename_i impossible
        exact (impossible certificate.familyEq).elim
    · rename_i impossible
      exact (impossible certificate.contextEq).elim

open SimpleFunctions (RelatedValuationsWith SymbolicValuation singleChart)

private theorem indexSubstitutions_agree (index : NatIndex Γ d)
    {first next : CubeSub d e} {chart : Profile e} (same : CubesAgree chart first next)
    {ordinary : SymbolicValuation v e Γ}
    (ordinaryStable : RelatedValuationsWith (singleChart e) chart ordinary ordinary) :
    BoundSides.Eqn chart ((index.reindex first).evalSymbolic ordinary).code
      ((index.reindex next).evalSymbolic ordinary).code :=
  (simpleReindex_agree index same).evalSymbolic_soundWith (fun _ member => member) ordinaryStable

/-- The actual symbolic Nat values agree in the native source equality
    for an authenticated path presented by an arbitrary checked index. -/
theorem EndpointForced.nativeNat_eval {chart : Profile d} {argument : Dimension d} {side : Bool}
    (forced : EndpointForced chart argument side) {index : NatIndex Γ (d+1)}
    {lineContext : LocalContext Γ (d+1)} {boundary : PathBoundary lineContext (.base .nat)}
    (path : DependentPath boundary) (actual : path.line = .inherited (.base index))
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (atArgument : LocalValuation numbers ordinary (lineContext.reindex (pathArgument argument)))
    (atEndpoint : LocalValuation numbers ordinary (lineContext.reindex (CubeSub.close side)))
    (stable : RelatedValuationsWith (singleChart d) chart ordinary ordinary) :
    BoundSides.Eqn chart
      (((path.apply argument).eval numbers ordinary atArgument)).code
      (((boundary.endpoint side).eval numbers ordinary atEndpoint)).code := by
  have symbolic := indexSubstitutions_agree index forced.cubesAgree stable
  have first : ((path.apply argument).eval numbers ordinary atArgument) =
      (index.reindex (pathArgument argument)).evalSymbolic ordinary := by
    unfold DependentPath.apply
    rw [actual]
    rfl
  have next : ((path.apply (endpointArgument side)).eval numbers ordinary atEndpoint) =
      (index.reindex (CubeSub.close side)).evalSymbolic ordinary := by
    unfold DependentPath.apply
    rw [actual]
    rfl
  have firstCode := congrArg (fun value : SimpleFunctions.OpenNativeCode v d => value.code) first
  have boundaryValue := (path.apply_endpoint_eval side numbers ordinary atEndpoint).symm.trans next
  have nextCode := congrArg (fun value : SimpleFunctions.OpenNativeCode v d => value.code) boundaryValue
  exact firstCode.symm ▸ nextCode.symm ▸ symbolic

theorem EndpointForced.replicaLength_eq {chart : Profile d} {argument : Dimension d} {side : Bool}
    (forced : EndpointForced chart argument side) (length : NatIndex Γ (d+1))
    (valid : Consistent (signed chart)) (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (stable : RelatedValuationsWith (singleChart d) chart ordinary ordinary) :
    indexValue numbers ordinary (length.reindex (pathArgument argument)) =
      indexValue numbers ordinary (length.reindex (CubeSub.close side)) :=
  (indexSubstitutions_agree length forced.cubesAgree stable).readNat valid numbers

/-- Checked replica lines retain the actual dependent indexing of each
    vector entry. Endpoint reflection compares each entry after the
    certified equality of the two lengths. -/
theorem EndpointForced.replicaEntries_eqn {chart : Profile d} {argument : Dimension d} {side : Bool}
    (forced : EndpointForced chart argument side) {length scalar : NatIndex Γ (d+1)}
    {lineContext : LocalContext Γ (d+1)} {boundary : PathBoundary lineContext (.vec length)}
    (path : DependentPath boundary)
    (actual : path.line = .replicate length (.inherited (.base scalar)))
    (valid : Consistent (signed chart)) (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (atArgument : LocalValuation numbers ordinary (lineContext.reindex (pathArgument argument)))
    (atEndpoint : LocalValuation numbers ordinary (lineContext.reindex (CubeSub.close side)))
    (stable : RelatedValuationsWith (singleChart d) chart ordinary ordinary)
    (slot : Fin (indexValue numbers ordinary (length.reindex (pathArgument argument)))) :
    BoundSides.Eqn chart
      (((path.apply argument).eval numbers ordinary atArgument) slot).code
      (((boundary.endpoint side).eval numbers ordinary atEndpoint)
        (Fin.cast (forced.replicaLength_eq length valid numbers ordinary stable) slot)).code := by
  have symbolic := indexSubstitutions_agree scalar forced.cubesAgree stable
  have first (slot : Fin (indexValue numbers ordinary (length.reindex (pathArgument argument)))) :
      ((path.apply argument).eval numbers ordinary atArgument) slot =
        (scalar.reindex (pathArgument argument)).evalSymbolic ordinary := by
    unfold DependentPath.apply
    rw [actual]
    rfl
  have next (slot : Fin (indexValue numbers ordinary (length.reindex (CubeSub.close side)))) :
      ((path.apply (endpointArgument side)).eval numbers ordinary atEndpoint) slot =
        (scalar.reindex (CubeSub.close side)).evalSymbolic ordinary := by
    unfold DependentPath.apply
    rw [actual]
    rfl
  let endpointSlot := Fin.cast (forced.replicaLength_eq length valid numbers ordinary stable) slot
  have firstCode := congrArg (fun value : SimpleFunctions.OpenNativeCode v d => value.code) (first slot)
  have boundaryValue := (congrFun
    (path.apply_endpoint_eval side numbers ordinary atEndpoint).symm endpointSlot).trans
      (next endpointSlot)
  have nextCode := congrArg (fun value : SimpleFunctions.OpenNativeCode v d => value.code) boundaryValue
  exact firstCode.symm ▸ nextCode.symm ▸ symbolic

/-- The value equation can be used after the actual mixed path substitution,
    including arbitrary De Morgan expressions in the exterior map. -/
theorem EndpointForced.nativeNat_eval_mixed {source : Profile d} {argument : Dimension d} {side : Bool}
    (forced : EndpointForced source argument side) {index : NatIndex Γ (d+1)}
    {lineContext : LocalContext Γ (d+1)} {targetContext : LocalContext Δ (e+1)}
    {boundary : PathBoundary lineContext (.base .nat)}
    (path : DependentPath boundary) (actual : path.line = .inherited (.base index))
    (sub : PathMixedSubstitution lineContext targetContext) {target : Profile e}
    (image : ChartImage sub.exterior source target)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v e Δ)
    (atArgument : LocalValuation numbers ordinary (targetContext.reindex (pathArgument (argument.subst sub.exterior))))
    (atEndpoint : LocalValuation numbers ordinary (targetContext.reindex (CubeSub.close side)))
    (stable : RelatedValuationsWith (singleChart e) target ordinary ordinary) :
    BoundSides.Eqn target
      ((((path.substMixed sub).apply (argument.subst sub.exterior)).eval numbers ordinary atArgument)).code
      ((((boundary.substMixed sub).endpoint side).eval numbers ordinary atEndpoint)).code := by
  have shape : (path.substMixed sub).line =
      .inherited (.base ((index.reindex sub.exterior.lift).subst sub.terms)) :=
    congrArg sub.onLine.applyLocal actual
  exact (forced.reindex sub.exterior image).nativeNat_eval (path.substMixed sub) shape
    numbers ordinary atArgument atEndpoint stable

theorem EndpointReadback.nativeNat_sound {chart : Profile d} {argument : Dimension d}
    {index : NatIndex Γ (d+1)} {lineContext : LocalContext Γ (d+1)}
    {boundary : PathBoundary lineContext (.base .nat)}
    (readback : EndpointReadback chart argument boundary)
    (path : DependentPath boundary) (actual : path.line = .inherited (.base index))
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (atArgument : LocalValuation numbers ordinary (lineContext.reindex (pathArgument argument)))
    (atEndpoint : LocalValuation numbers ordinary (lineContext.reindex (CubeSub.close readback.side)))
    (stable : RelatedValuationsWith (singleChart d) chart ordinary ordinary) :
    BoundSides.Eqn chart
      (((path.apply argument).eval numbers ordinary atArgument)).code
      ((readback.term.eval numbers ordinary atEndpoint)).code := by
  have endpoint := readback.forced.nativeNat_eval path actual numbers ordinary atArgument atEndpoint stable
  have normal := congrArg (fun value : SimpleFunctions.OpenNativeCode v d => value.code)
    (readback.eq.eval_eq numbers ordinary atEndpoint)
  exact normal ▸ endpoint

/-- Cut-free applications whose result is explicitly read at its
    endpoint on a forced chart. The retained ordinary cases keep
    the old intrinsic result family and neutral syntax. -/
inductive SemanticUse (chart : Profile d)
    {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    (boundary : PathBoundary lineContext family) (n : Nat) (argument : Dimension d)
  | endpoint (value : EndpointReadback chart argument boundary)
  | ordinary (value : NormalUse boundary n argument)

inductive SemanticBatch (chart : Profile d)
    {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    (boundary : PathBoundary lineContext family) (n : Nat) : List (Dimension d) → Type
  | nil : SemanticBatch chart boundary n []
  | cons (head : SemanticUse chart boundary n argument) (tail : SemanticBatch chart boundary n arguments) :
      SemanticBatch chart boundary n (argument :: arguments)

def NormalUse.semanticReadback {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    {boundary : PathBoundary lineContext family} {argument : Dimension d}
    (use : NormalUse boundary n argument) (chart : Profile d) : SemanticUse chart boundary n argument :=
  match semanticEndpoint chart boundary argument with
  | some value => .endpoint value
  | none => .ordinary use

def SemanticUse.isEndpoint {chart : Profile d} {lineContext : LocalContext Γ (d+1)}
    {family : Family Γ (d+1)} {boundary : PathBoundary lineContext family} {argument : Dimension d} :
    SemanticUse chart boundary n argument → Bool
  | .endpoint _ => true
  | .ordinary _ => false

theorem NormalUse.semanticReadback_isEndpoint_iff {lineContext : LocalContext Γ (d+1)}
    {family : Family Γ (d+1)} {boundary : PathBoundary lineContext family} {argument : Dimension d}
    (use : NormalUse boundary n argument) (chart : Profile d) :
    (use.semanticReadback chart).isEndpoint = true ↔ ∃ side, EndpointForced chart argument side := by
  rw [← semanticEndpoint_isSome_iff chart boundary argument]
  unfold NormalUse.semanticReadback
  cases semanticEndpoint chart boundary argument <;> rfl

def NormalBatch.semanticReadback {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    {boundary : PathBoundary lineContext family} (batch : NormalBatch boundary n args) (chart : Profile d) :
    SemanticBatch chart boundary n args :=
  match batch with
  | .nil => .nil
  | .cons first tail => .cons (first.semanticReadback chart) (tail.semanticReadback chart)

def eliminateSemanticCuts {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    {boundary : PathBoundary lineContext family} (chart : Profile d) (batch : PathBatch boundary n args) :
    SemanticBatch chart boundary n args :=
  (eliminateCuts batch).semanticReadback chart

namespace SemanticEndpointExamples

open BoundSides (Expr Typed)

private def guarded : Expr 0 2 := .box .zero (.cons [(0,false)] .zero .empty)

private theorem guardedTyped : Typed guarded :=
  Typed.singletonBox [(0,false)] .zero .zero .zero .zero (.refl .zero)

private def index : NatIndex [] 2 := .natOp guarded guardedTyped Fin.elim0

private def line : LocalTerm [] 2 [] (.base .nat) := .inherited (.base index)

private def boundary : PathBoundary ([] : LocalContext [] 2) (.base .nat) :=
  ⟨fun side => line.reindex (CubeSub.close side)⟩

private def path : DependentPath boundary := ⟨line, fun _ => .refl _⟩

private def constantLine : LocalTerm [] 2 [] (.base .nat) := .inherited (.base natZero)

private def constantBoundary : PathBoundary ([] : LocalContext [] 2) (.base .nat) :=
  ⟨fun side => constantLine.reindex (CubeSub.close side)⟩

private def constantPath : DependentPath constantBoundary := ⟨constantLine, fun _ => .refl _⟩

private def compound : Dimension 1 := .meet .bottom (.literal 0 true)

private def openCut : PathBatch boundary 1 [compound] :=
  .cut (.hyp 0) (.use (.hyp 0) compound (.nil 2))

private def readbackAtEndpoint : SemanticBatch ([] : Profile 1) boundary 1 [compound] → Bool
  | .cons (.endpoint _) .nil => true
  | _ => false

/-- The demanded exact comparison is stronger than semantic forcing:
    a native guard has different written clause lists along the two
    application routes. Chart-level native conversion still applies. -/
theorem forcedEndpoint_not_exact :
    EndpointForced [] compound false ∧ ¬ Nonempty (ExactEndpointApplication path compound false) := by
  refine ⟨(endpointForcedB_iff _ _ _).mp (by decide +kernel), ?_⟩
  intro certificate
  have accepted := (checkExactEndpoint_isSome_iff _ _ _).mpr certificate
  have rejected : (checkExactEndpoint path compound false).isSome = false := by decide +kernel
  rw [rejected] at accepted
  cases accepted

theorem sharedNeutral_semantically_eliminated :
    readbackAtEndpoint (eliminateSemanticCuts [] openCut) = true := by decide +kernel

#guard endpointForcedB [] compound false
#guard !(checkExactEndpoint path compound false).isSome
#guard (checkExactEndpoint constantPath compound false).isSome
#guard readbackAtEndpoint (eliminateSemanticCuts [] openCut)

end SemanticEndpointExamples

end NatCubical.DependentVectors.PathCuts
