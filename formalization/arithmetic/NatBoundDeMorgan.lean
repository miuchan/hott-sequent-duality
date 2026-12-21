import NatBoundSides

namespace NatCubical.BoundSides

open CCHMGeometry

/-- A dimension expression in signed De Morgan form, with a finite name
    context. Negation moves to the literal signs. -/
inductive Dimension (depth : Nat) where
  | bottom
  | top
  | literal (name : Fin depth) (positive : Bool)
  | meet (left right : Dimension depth)
  | join (left right : Dimension depth)

def Dimension.neg : Dimension d → Dimension d
  | .bottom => .top
  | .top => .bottom
  | .literal name positive => .literal name (!positive)
  | .meet a b => .join a.neg b.neg
  | .join a b => .meet a.neg b.neg

theorem Dimension.neg_neg (dimension : Dimension d) : dimension.neg.neg = dimension := by
  induction dimension <;> simp [Dimension.neg, *]

def Dimension.signed (dimension : Dimension d) (positive : Bool) : Dimension d :=
  if positive then dimension else dimension.neg

def Dimension.erase : Dimension d → Formula
  | .bottom => .bottom
  | .top => .top
  | .literal name positive => .atom (name.val, positive)
  | .meet a b => .meet a.erase b.erase
  | .join a b => .join a.erase b.erase

theorem Dimension.erase_neg (dimension : Dimension d) :
    dimension.neg.erase = dimension.erase.neg := by
  induction dimension <;> simp [Dimension.erase, Dimension.neg, Formula.neg, opposite, *]

abbrev CubeSub (source target : Nat) := Fin source → Dimension target

def Dimension.subst (sub : CubeSub d e) : Dimension d → Dimension e
  | .bottom => .bottom
  | .top => .top
  | .literal name positive => (sub name).signed positive
  | .meet a b => .meet (a.subst sub) (b.subst sub)
  | .join a b => .join (a.subst sub) (b.subst sub)

theorem Dimension.subst_neg (dimension : Dimension d) (sub : CubeSub d e) :
    dimension.neg.subst sub = (dimension.subst sub).neg := by
  induction dimension with
  | bottom => rfl
  | top => rfl
  | literal name positive => cases positive <;> simp [Dimension.neg, Dimension.subst, Dimension.signed, Dimension.neg_neg]
  | meet a b ihA ihB => simp [Dimension.neg, Dimension.subst, ihA, ihB]
  | join a b ihA ihB => simp [Dimension.neg, Dimension.subst, ihA, ihB]

def CubeSub.identity : CubeSub d d :=
  fun name => .literal name true

def CubeSub.thenDo (first : CubeSub d e) (next : CubeSub e f) : CubeSub d f :=
  fun name => (first name).subst next

theorem Dimension.subst_identity (dimension : Dimension d) : dimension.subst CubeSub.identity = dimension := by
  induction dimension with
  | bottom => rfl
  | top => rfl
  | literal name positive => cases positive <;> rfl
  | meet a b ihA ihB => simp [Dimension.subst, ihA, ihB]
  | join a b ihA ihB => simp [Dimension.subst, ihA, ihB]

theorem Dimension.subst_compose (dimension : Dimension d) (first : CubeSub d e) (next : CubeSub e f) :
    (dimension.subst first).subst next = dimension.subst (first.thenDo next) := by
  induction dimension with
  | bottom => rfl
  | top => rfl
  | literal name positive =>
    cases positive <;> simp [Dimension.subst, Dimension.signed, CubeSub.thenDo, Dimension.subst_neg]
  | meet a b ihA ihB => simp [Dimension.subst, ihA, ihB]
  | join a b ihA ihB => simp [Dimension.subst, ihA, ihB]

def CubeSub.weaken : CubeSub d (d+1) := fun name => .literal name.succ true

def CubeSub.lift (sub : CubeSub d e) : CubeSub (d+1) (e+1) :=
  Fin.cases (.literal 0 true) (fun name => (sub name).subst CubeSub.weaken)

def CubeSub.close (value : Bool) : CubeSub (d+1) d :=
  Fin.cases (if value then .top else .bottom) CubeSub.identity

theorem CubeSub.lift_compose (first : CubeSub d e) (next : CubeSub e f) :
    first.lift.thenDo next.lift = (first.thenDo next).lift := by
  funext name
  refine Fin.cases ?_ (fun old => ?_) name
  · rfl
  · change ((first old).subst CubeSub.weaken).subst next.lift =
      ((first old).subst next).subst CubeSub.weaken
    rw [Dimension.subst_compose, Dimension.subst_compose]
    rfl

theorem CubeSub.lift_close (sub : CubeSub d e) (value : Bool) :
    sub.lift.thenDo (CubeSub.close value) = (CubeSub.close value).thenDo sub := by
  funext name
  refine Fin.cases ?_ (fun old => ?_) name
  · cases value <;> rfl
  · change ((sub old).subst CubeSub.weaken).subst (CubeSub.close value) = sub old
    rw [Dimension.subst_compose]
    exact (sub old).subst_identity

def CubeSub.fromBasic (sub : Sub d e) : CubeSub d e :=
  fun name => match sub name with
    | .name renamed => .literal renamed true
    | .endpoint value => if value then .top else .bottom

theorem CubeSub.fromBasic_lift (sub : Sub d e) :
    CubeSub.fromBasic sub.lift = (CubeSub.fromBasic sub).lift := by
  funext name
  refine Fin.cases ?_ (fun old => ?_) name
  · rfl
  · cases h : sub old with
    | name _ => simp [CubeSub.fromBasic, Sub.lift, Image.raise, CubeSub.lift, h,
        Dimension.subst, Dimension.signed, CubeSub.weaken]
    | endpoint value =>
      cases value <;> simp [CubeSub.fromBasic, Sub.lift, Image.raise, CubeSub.lift, h, Dimension.subst]

def CubeSub.erase (sub : CubeSub d e) (name : Nat) : Formula :=
  if inside : name < d then (sub ⟨name, inside⟩).erase else .bottom

theorem Dimension.erase_subst (dimension : Dimension d) (sub : CubeSub d e) :
    (dimension.subst sub).erase = dimension.erase.subst (dimensionImage sub.erase) := by
  induction dimension with
  | bottom => rfl
  | top => rfl
  | literal name positive =>
    cases positive <;>
      simp [Dimension.subst, Dimension.signed, Dimension.erase, Formula.subst,
        CubeSub.erase, dimensionImage, endpoint, name.isLt, Dimension.erase_neg]
  | meet a b ihA ihB => simp [Dimension.subst, Dimension.erase, Formula.subst, ihA, ihB]
  | join a b ihA ihB => simp [Dimension.subst, Dimension.erase, Formula.subst, ihA, ihB]

def profileDimension : Profile d → Dimension d
  | [] => .top
  | (name, value) :: rest => .meet (.literal name value) (profileDimension rest)

theorem profileDimension_erase (profile : Profile d) :
    (profileDimension profile).erase = clauseFormula (signed profile) := by
  induction profile with
  | nil => rfl
  | cons literal rest ih =>
    rcases literal with ⟨name, value⟩
    change Formula.meet (.atom (name.val, value)) (profileDimension rest).erase =
      Formula.meet (.atom (name.val, value)) (clauseFormula (signed rest))
    rw [ih]

def Dimension.clauses : Dimension d → List (Profile d)
  | .bottom => []
  | .top => [[]]
  | .literal name positive => [[(name, positive)]]
  | .meet a b => a.clauses.flatMap (fun p => b.clauses.map (fun q => p ++ q))
  | .join a b => a.clauses ++ b.clauses

theorem Dimension.erase_clauses (dimension : Dimension d) :
    dimension.erase.clauses = dimension.clauses.map NatCubical.BoundSides.signed := by
  induction dimension with
  | bottom => rfl
  | top => rfl
  | literal _ _ => rfl
  | join a b ihA ihB => simp only [Dimension.erase, Formula.clauses, Dimension.clauses, ihA, ihB, List.map_append]
  | meet a b ihA ihB =>
    simp only [Dimension.erase, Formula.clauses, Dimension.clauses, ihA, ihB,
      List.flatMap_map, List.map_flatMap]
    apply congrArg (List.flatMap · a.clauses)
    funext p
    simp only [List.map_map, Function.comp_def, NatCubical.BoundSides.signed, List.map_append]

/-- All clauses of the pulled-back face. Contradictory clauses may remain
    in this presentation; no consistent chart can activate one. -/
def pullCube (sub : CubeSub d e) (profile : Profile d) : List (Profile e) :=
  ((profileDimension profile).subst sub).clauses

theorem pullCube_coverage (sub : CubeSub d e) (source : Profile d) (atChart : Profile e) :
    ((clauseFormula (signed source)).subst (dimensionImage sub.erase)).holds (signed atChart) = true ↔
      ∃ clause ∈ pullCube sub source, Covers atChart clause := by
  have clauses :
      ((clauseFormula (signed source)).subst (dimensionImage sub.erase)).clauses =
        (pullCube sub source).map signed := by
    rw [← profileDimension_erase, ← Dimension.erase_subst, Dimension.erase_clauses]
    rfl
  rw [holds_iff_clause, clauses]
  constructor
  · rintro ⟨_, member, included⟩
    obtain ⟨clause, inPull, rfl⟩ := List.mem_map.mp member
    refine ⟨clause, inPull, fun l hl => ?_⟩
    have inSigned : (l.1.val, l.2) ∈ signed clause := List.mem_map.mpr ⟨l, hl, rfl⟩
    obtain ⟨same, inTarget, equality⟩ := List.mem_map.mp (included _ inSigned)
    have h : same = l := by
      apply Prod.ext
      · exact Fin.ext (congrArg Prod.fst equality)
      · exact congrArg (fun x : Literal => x.2) equality
    exact h ▸ inTarget
  · rintro ⟨clause, inPull, covered⟩
    refine ⟨signed clause, List.mem_map.mpr ⟨clause, inPull, rfl⟩, ?_⟩
    intro literal member
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨l, covered l hl, rfl⟩

/-- Arbitrary substitutions compose on face coverage. Their DNF lists may
    enumerate the same clauses in different orders. -/
theorem pullCube_compose_coverage (first : CubeSub d e) (next : CubeSub e f)
    (source : Profile d) (target : Profile f) :
    (∃ clause ∈ pullCube (first.thenDo next) source, Covers target clause) ↔
      ∃ middle ∈ pullCube first source, ∃ clause ∈ pullCube next middle, Covers target clause := by
  rw [← pullCube_coverage, ← profileDimension_erase, ← Dimension.erase_subst, ← Dimension.subst_compose]
  let valuation : Literal → Bool := fun l => (dimensionImage next.erase l).holds (signed target)
  have rewriteHolds (expression : Dimension e) :
      ((expression.subst next).erase).holds (signed target) = expression.erase.eval valuation := by
    rw [Dimension.erase_subst, Formula.holds, eval_subst]
    rfl
  rw [rewriteHolds, eval_iff_clause, Dimension.erase_clauses]
  change (∃ c ∈ (pullCube first source).map signed, ∀ l ∈ c, valuation l = true) ↔ _
  constructor
  · rintro ⟨c, member, evaluated⟩
    obtain ⟨middle, inPull, rfl⟩ := List.mem_map.mp member
    refine ⟨middle, inPull, (pullCube_coverage next middle target).mp ?_⟩
    rw [← profileDimension_erase, ← Dimension.erase_subst, rewriteHolds, profileDimension_erase]
    exact (eval_clauseFormula valuation (signed middle)).mpr evaluated
  · rintro ⟨middle, inPull, activated⟩
    refine ⟨signed middle, List.mem_map.mpr ⟨middle, inPull, rfl⟩, ?_⟩
    have held := (pullCube_coverage next middle target).mpr activated
    rw [← profileDimension_erase, ← Dimension.erase_subst, rewriteHolds, profileDimension_erase] at held
    exact (eval_clauseFormula valuation (signed middle)).mp held

private theorem pull_append_bind (sub : Sub d e) (left right : Profile d) :
    pull sub (left ++ right) = (pull sub left).bind (fun p => (pull sub right).map (p ++ ·)) := by
  rw [pull_append]
  cases pull sub left <;> cases pull sub right <;> rfl

private theorem pull_products (sub : Sub d e) (left right : List (Profile d)) :
    (left.flatMap (fun p => right.map (p ++ ·))).filterMap (pull sub) =
      (left.filterMap (pull sub)).flatMap (fun p => (right.filterMap (pull sub)).map (p ++ ·)) := by
  have one_row (profile : Profile d) :
      (right.map (profile ++ ·)).filterMap (pull sub) =
        (pull sub profile).toList.flatMap (fun p => (right.filterMap (pull sub)).map (p ++ ·)) := by
    induction right with
    | nil => cases pull sub profile <;> rfl
    | cons first rest ih =>
      cases p : pull sub profile <;> cases q : pull sub first <;>
        simp [pull_append_bind, p, q, ih]
  induction left with
  | nil => rfl
  | cons first rest ih =>
    rw [List.flatMap_cons, List.filterMap_append, one_row, ih]
    cases p : pull sub first <;> simp [p]

theorem Dimension.clauses_basic (dimension : Dimension d) (sub : Sub d e) :
    (dimension.subst (CubeSub.fromBasic sub)).clauses = dimension.clauses.filterMap (pull sub) := by
  induction dimension with
  | bottom => rfl
  | top => rfl
  | literal name positive =>
    cases image : sub name with
    | name renamed =>
      cases positive <;> simp [Dimension.subst, CubeSub.fromBasic, Dimension.signed,
        Dimension.neg, Dimension.clauses, image, pull]
    | endpoint value =>
      cases positive <;> cases value <;>
        simp [Dimension.subst, CubeSub.fromBasic, Dimension.signed, Dimension.neg,
          Dimension.clauses, image, pull]
  | meet left right ihLeft ihRight =>
    simp only [Dimension.subst, Dimension.clauses, ihLeft, ihRight, pull_products]
  | join left right ihLeft ihRight =>
    simp only [Dimension.subst, Dimension.clauses, ihLeft, ihRight, List.filterMap_append]

private theorem profile_clauses (profile : Profile d) :
    (profileDimension profile).clauses = [profile] := by
  induction profile with
  | nil => rfl
  | cons literal rest ih =>
    rcases literal with ⟨name, value⟩
    simp only [profileDimension, Dimension.clauses, ih, List.flatMap_cons, List.map_cons,
      List.map_nil, List.flatMap_nil, List.append_nil, List.singleton_append]

theorem pullCube_basic (sub : Sub d e) (profile : Profile d) :
    pullCube (CubeSub.fromBasic sub) profile = (pull sub profile).toList := by
  unfold pullCube
  rw [Dimension.clauses_basic, profile_clauses]
  cases h : pull sub profile <;> simp [h]

theorem pullCube_then_basic (sub : CubeSub d e) (next : Sub e f) (profile : Profile d) :
    (pullCube sub profile).filterMap (pull next) =
      pullCube (sub.thenDo (CubeSub.fromBasic next)) profile := by
  simp only [pullCube, ← Dimension.clauses_basic, Dimension.subst_compose]

theorem pullCube_after_basic (sub : Sub d e) (next : CubeSub e f) (profile : Profile d) :
    (pull sub profile).toList.flatMap (pullCube next) =
      pullCube ((CubeSub.fromBasic sub).thenDo next) profile := by
  induction profile with
  | nil => rfl
  | cons literal rest ih =>
    rcases literal with ⟨name, signedAt⟩
    cases image : sub name with
    | endpoint value =>
      cases value <;> cases signedAt <;>
        simp [pull, pullCube, profileDimension, Dimension.subst, CubeSub.thenDo, CubeSub.fromBasic,
          image, Dimension.signed, Dimension.neg, Dimension.clauses] at ih ⊢ <;> exact ih
    | name renamed =>
      cases hit : pull sub rest <;> simp [hit, pullCube] at ih
      · simp [pull, image, hit, pullCube, profileDimension, Dimension.subst,
          CubeSub.thenDo, CubeSub.fromBasic, Dimension.signed, Dimension.clauses, ih]
      · simp [pull, image, hit, pullCube, profileDimension, Dimension.subst,
          CubeSub.thenDo, CubeSub.fromBasic, Dimension.signed, Dimension.clauses, ih]

private def pushCharts (line : Expr variables (d+1)) (tail : System variables d) :
    List (Profile d) → System variables d
  | [] => tail
  | first :: rest => .cons first line (pushCharts line tail rest)

mutual
  /-- General De Morgan substitution can split an exterior clause. The line
      is substituted with the lifted map, so it keeps its private name 0. -/
  def substituteCube (sub : CubeSub d e) : Expr variables d → Expr variables e
    | .zero => .zero
    | .var x => .var x
    | .succ child => .succ (substituteCube sub child)
    | .pred child => .pred (substituteCube sub child)
    | .box cap side => .box (substituteCube sub cap) (substituteCubeSide sub side)

  def substituteCubeSide (sub : CubeSub d e) : System variables d → System variables e
    | .empty => .empty
    | .cons profile line tail =>
      pushCharts (substituteCube sub.lift line) (substituteCubeSide sub tail) (pullCube sub profile)
end

private theorem pushCharts_entries (line : Expr variables (d+1)) (tail : System variables d)
    (clauses : List (Profile d)) :
    (pushCharts line tail clauses).entries =
      (clauses.map (fun profile => (profile, line))) ++ tail.entries := by
  induction clauses with
  | nil => rfl
  | cons clause rest ih => simp [pushCharts, System.entries, ih]

theorem substituteCubeSide_entries (sub : CubeSub d e) (side : System variables d) :
    (substituteCubeSide sub side).entries =
      side.entries.flatMap (fun pair => (pullCube sub pair.1).map
        (fun profile => (profile, substituteCube sub.lift pair.2))) := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun depth side => ∀ {e} (sub : CubeSub depth e),
      (substituteCubeSide sub side).entries =
        side.entries.flatMap (fun pair => (pullCube sub pair.1).map
          (fun profile => (profile, substituteCube sub.lift pair.2))))
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) ?_ ?_ side sub
  · intros; rfl
  · intro _ profile line tail _ tailIH _ sub
    simp only [substituteCubeSide, pushCharts_entries, tailIH sub, System.entries, List.flatMap_cons]

theorem substituteCube_fromBasic (term : Expr v d) (sub : Sub d e) :
    substituteCube (CubeSub.fromBasic sub) term = substitute sub term := by
  refine Expr.rec
    (motive_1 := fun d term => ∀ {e} (sub : Sub d e),
      substituteCube (CubeSub.fromBasic sub) term = substitute sub term)
    (motive_2 := fun d side => ∀ {e} (sub : Sub d e),
      substituteCubeSide (CubeSub.fromBasic sub) side = substituteSide sub side)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ term sub
  · intros; rfl
  · intros; rfl
  · intro _ _ ih _ sub
    simp only [substituteCube, substitute, ih sub]
  · intro _ _ ih _ sub
    simp only [substituteCube, substitute, ih sub]
  · intro _ _ _ capIH sideIH _ sub
    simp only [substituteCube, substitute, capIH sub, sideIH sub]
  · intros; rfl
  · intro _ profile line tail lineIH tailIH _ sub
    rw [substituteCubeSide, pullCube_basic, ← CubeSub.fromBasic_lift, lineIH, tailIH, substituteSide]
    cases pull sub profile <;> rfl

private theorem substituteSide_pushCharts (sub : Sub d e) (line : Expr v (d+1))
    (tail : System v d) (charts : List (Profile d)) :
    substituteSide sub (pushCharts line tail charts) =
      pushCharts (substitute sub.lift line) (substituteSide sub tail) (charts.filterMap (pull sub)) := by
  induction charts with
  | nil => rfl
  | cons first rest ih =>
    cases hit : pull sub first <;> simp [pushCharts, substituteSide, hit, ih]

theorem substitute_basic_afterCube (term : Expr v d) (sub : CubeSub d e) (next : Sub e f) :
    substitute next (substituteCube sub term) =
      substituteCube (sub.thenDo (CubeSub.fromBasic next)) term := by
  refine Expr.rec
    (motive_1 := fun d term => ∀ {e f} (sub : CubeSub d e) (next : Sub e f),
      substitute next (substituteCube sub term) =
        substituteCube (sub.thenDo (CubeSub.fromBasic next)) term)
    (motive_2 := fun d side => ∀ {e f} (sub : CubeSub d e) (next : Sub e f),
      substituteSide next (substituteCubeSide sub side) =
        substituteCubeSide (sub.thenDo (CubeSub.fromBasic next)) side)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ term sub next
  · intros; rfl
  · intros; rfl
  · intro _ _ ih _ _ sub next
    simp only [substitute, substituteCube, ih sub next]
  · intro _ _ ih _ _ sub next
    simp only [substitute, substituteCube, ih sub next]
  · intro _ _ _ capIH sideIH _ _ sub next
    simp only [substitute, substituteCube, capIH sub next, sideIH sub next]
  · intros; rfl
  · intro _ profile line tail lineIH tailIH _ _ sub next
    simp only [substituteCubeSide, substituteSide_pushCharts, lineIH sub.lift next.lift,
      tailIH sub next, CubeSub.fromBasic_lift, CubeSub.lift_compose, pullCube_then_basic]

theorem substitute_cube_afterBasic (term : Expr v d) (sub : Sub d e) (next : CubeSub e f) :
    substituteCube next (substitute sub term) =
      substituteCube ((CubeSub.fromBasic sub).thenDo next) term := by
  refine Expr.rec
    (motive_1 := fun d term => ∀ {e f} (sub : Sub d e) (next : CubeSub e f),
      substituteCube next (substitute sub term) =
        substituteCube ((CubeSub.fromBasic sub).thenDo next) term)
    (motive_2 := fun d side => ∀ {e f} (sub : Sub d e) (next : CubeSub e f),
      substituteCubeSide next (substituteSide sub side) =
        substituteCubeSide ((CubeSub.fromBasic sub).thenDo next) side)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ term sub next
  · intros; rfl
  · intros; rfl
  · intro _ _ ih _ _ sub next
    simp only [substitute, substituteCube, ih sub next]
  · intro _ _ ih _ _ sub next
    simp only [substitute, substituteCube, ih sub next]
  · intro _ _ _ capIH sideIH _ _ sub next
    simp only [substitute, substituteCube, capIH sub next, sideIH sub next]
  · intros; rfl
  · intro _ profile line tail lineIH tailIH _ _ sub next
    simp only [substituteSide, substituteCubeSide, ← pullCube_after_basic]
    cases hit : pull sub profile with
    | none => exact tailIH sub next
    | some middle =>
      rw [substituteCubeSide, lineIH sub.lift next.lift, tailIH sub next,
        CubeSub.fromBasic_lift, CubeSub.lift_compose]
      simp

theorem CubeSub.close_fromBasic (value : Bool) :
    CubeSub.fromBasic (Sub.close (d := d) value) = CubeSub.close value := by
  funext name
  refine Fin.cases ?_ (fun outer => ?_) name <;> cases value <;> rfl

/-- Specializing a bound side at an endpoint commutes exactly with
    arbitrary De Morgan substitution in the exterior dimensions. -/
theorem closeAt_cube (value : Bool) (line : Expr v (d+1)) (sub : CubeSub d e) :
    closeAt value (substituteCube sub.lift line) = substituteCube sub (closeAt value line) := by
  simp only [closeAt, substitute_basic_afterCube, substitute_cube_afterBasic,
    CubeSub.close_fromBasic, CubeSub.lift_close]

theorem pullCube_append (sub : CubeSub d e) (left right : Profile d) :
    pullCube sub (left ++ right) =
      (pullCube sub left).flatMap (fun p => (pullCube sub right).map (p ++ ·)) := by
  induction left with
  | nil => simp [pullCube, profileDimension, Dimension.subst, Dimension.clauses]
  | cons literal rest ih =>
    rcases literal with ⟨name, value⟩
    change ((sub name).signed value).clauses.flatMap (fun p =>
      (pullCube sub (rest ++ right)).map (p ++ ·)) =
      (((sub name).signed value).clauses.flatMap (fun p =>
        (pullCube sub rest).map (p ++ ·))).flatMap (fun p => (pullCube sub right).map (p ++ ·))
    simp only [ih, List.flatMap_assoc, List.map_flatMap, List.flatMap_map, List.map_map,
      Function.comp_def, List.append_assoc]

private theorem pullCube_single (sub : CubeSub d e) (name : Fin d) (value : Bool) :
    pullCube sub [(name, value)] = ((sub name).signed value).clauses := by
  simp only [pullCube, profileDimension, Dimension.subst, Dimension.clauses, List.map_cons,
    List.map_nil, List.append_nil]
  induction ((sub name).signed value).clauses with
  | nil => rfl
  | cons c rest ih => simp only [List.flatMap_cons, List.singleton_append, ih]

/-- DNF substitution preserves the set of clauses obtained by distributing
    once before substitution. The ordering of the two lists can differ. -/
theorem Dimension.clauses_subst_member (dimension : Dimension d) (sub : CubeSub d e)
    (target : Profile e) :
    target ∈ (dimension.subst sub).clauses ↔
      ∃ profile ∈ dimension.clauses, target ∈ pullCube sub profile := by
  induction dimension generalizing target with
  | bottom => simp [Dimension.subst, Dimension.clauses]
  | top => simp [Dimension.subst, Dimension.clauses, pullCube, profileDimension]
  | literal index value => simp [Dimension.subst, Dimension.clauses, pullCube_single]
  | join left right leftIH rightIH =>
    simp only [Dimension.subst, Dimension.clauses, List.mem_append, leftIH, rightIH]
    constructor
    · rintro (⟨old, member, supplies⟩ | ⟨old, member, supplies⟩)
      · exact ⟨old, .inl member, supplies⟩
      · exact ⟨old, .inr member, supplies⟩
    · rintro ⟨old, member | member, supplies⟩
      · exact .inl ⟨old, member, supplies⟩
      · exact .inr ⟨old, member, supplies⟩
  | meet left right leftIH rightIH =>
    change target ∈ (left.subst sub).clauses.flatMap (fun a => (right.subst sub).clauses.map (a ++ ·)) ↔
      ∃ old ∈ left.clauses.flatMap (fun a => right.clauses.map (a ++ ·)), target ∈ pullCube sub old
    constructor
    · intro found
      obtain ⟨newL, newInLeft, rest⟩ := List.mem_flatMap.mp found
      obtain ⟨newR, newInRight, rfl⟩ := List.mem_map.mp rest
      obtain ⟨oldL, inLeft, comesL⟩ := (leftIH newL).mp newInLeft
      obtain ⟨oldR, inRight, comesR⟩ := (rightIH newR).mp newInRight
      refine ⟨oldL ++ oldR, List.mem_flatMap.mpr ⟨oldL, inLeft, List.mem_map.mpr
        ⟨oldR, inRight, rfl⟩⟩, ?_⟩
      rw [pullCube_append]
      exact List.mem_flatMap.mpr ⟨newL, comesL, List.mem_map.mpr ⟨newR, comesR, rfl⟩⟩
    · rintro ⟨old, source, image⟩
      obtain ⟨oldL, inLeft, rest⟩ := List.mem_flatMap.mp source
      obtain ⟨oldR, inRight, rfl⟩ := List.mem_map.mp rest
      rw [pullCube_append] at image
      obtain ⟨newL, comesL, rest⟩ := List.mem_flatMap.mp image
      obtain ⟨newR, comesR, rfl⟩ := List.mem_map.mp rest
      exact List.mem_flatMap.mpr ⟨newL, (leftIH newL).mpr ⟨oldL, inLeft, comesL⟩,
        List.mem_map.mpr ⟨newR, (rightIH newR).mpr ⟨oldR, inRight, comesR⟩, rfl⟩⟩

theorem pullCube_compose_member (first : CubeSub d e) (next : CubeSub e f)
    (source : Profile d) (target : Profile f) :
    target ∈ pullCube (first.thenDo next) source ↔
      ∃ middle ∈ pullCube first source, target ∈ pullCube next middle := by
  change target ∈ ((profileDimension source).subst (first.thenDo next)).clauses ↔ _
  rw [← Dimension.subst_compose]
  exact Dimension.clauses_subst_member _ _ _

theorem profileDimension_liftProfile (profile : Profile d) :
    profileDimension (liftProfile profile) = (profileDimension profile).subst CubeSub.weaken := by
  induction profile with
  | nil => rfl
  | cons literal rest ih =>
    rcases literal with ⟨name, value⟩
    change Dimension.meet (.literal name.succ value) (profileDimension (liftProfile rest)) =
      Dimension.meet ((CubeSub.weaken name).signed value) ((profileDimension rest).subst CubeSub.weaken)
    rw [ih]
    cases value <;> rfl

theorem pullCube_liftProfile (sub : CubeSub d e) (profile : Profile d) :
    pullCube sub.lift (liftProfile profile) = (pullCube sub profile).map liftProfile := by
  have composite : CubeSub.weaken.thenDo sub.lift = sub.thenDo CubeSub.weaken := rfl
  have basic : CubeSub.weaken = CubeSub.fromBasic (fun name : Fin e => .name name.succ) := rfl
  have weakenPull (p : Profile e) : pull (fun name : Fin e => .name name.succ) p = some (liftProfile p) := by
    induction p with
    | nil => rfl
    | cons literal rest ih =>
      rcases literal with ⟨name, value⟩
      simp only [pull, ih, liftProfile, List.map_cons, Option.map_some]
  unfold pullCube
  rw [profileDimension_liftProfile, Dimension.subst_compose, composite,
    ← Dimension.subst_compose _ sub CubeSub.weaken, basic, Dimension.clauses_basic]
  rw [funext weakenPull, List.filterMap_eq_map']

theorem substituteCubeSide_origin {sub : CubeSub d e} {side : System v d}
    {branch : Profile e × Expr v (e+1)} (member : branch ∈ (substituteCubeSide sub side).entries) :
    ∃ old ∈ side.entries, branch.1 ∈ pullCube sub old.1 ∧
      substituteCube sub.lift old.2 = branch.2 := by
  rw [substituteCubeSide_entries, List.mem_flatMap] at member
  obtain ⟨old, inSide, member⟩ := member
  obtain ⟨clause, inPull, rfl⟩ := List.mem_map.mp member
  exact ⟨old, inSide, inPull, rfl⟩

theorem substituteCubeSide_branch (sub : CubeSub d e) {side : System v d}
    {old : Profile d × Expr v (d+1)} (member : old ∈ side.entries)
    {clause : Profile e} (inPull : clause ∈ pullCube sub old.1) :
    (clause, substituteCube sub.lift old.2) ∈ (substituteCubeSide sub side).entries := by
  rw [substituteCubeSide_entries]
  exact List.mem_flatMap.mpr ⟨old, member, List.mem_map.mpr ⟨clause, inPull, rfl⟩⟩

theorem pullCube_restrict (sub : CubeSub d e) {source inner : Profile d} {target : Profile e}
    (included : Covers source inner) (forced : ∃ p ∈ pullCube sub source, Covers target p) :
    ∃ p ∈ pullCube sub inner, Covers target p := by
  have held := (pullCube_coverage sub source target).mpr forced
  apply (pullCube_coverage sub inner target).mp
  simp only [Formula.holds, eval_subst, eval_clauseFormula] at held ⊢
  intro l member
  obtain ⟨old, inInner, rfl⟩ := List.mem_map.mp member
  exact held _ (List.mem_map.mpr ⟨old, included old inInner, rfl⟩)

theorem pullCube_inconsistent (sub : CubeSub d e) {source : Profile d} {target : Profile e}
    (invalid : ¬Consistent (signed source)) (forced : ∃ p ∈ pullCube sub source, Covers target p) :
    ¬Consistent (signed target) := by
  intro valid
  have sourceEmpty : faceImplies (clauseFormula (signed source)) .bottom = true := by
    apply (faceImplies_iff _ _).mpr
    intro atChart consistent holds
    have contained : ∀ l ∈ signed source, l ∈ atChart := by
      simpa only [Formula.holds, eval_clauseFormula, List.contains_iff_mem] using holds
    exact (invalid (fun l member oppositeMember =>
      consistent l (contained l member) (contained _ oppositeMember))).elim
  have targetEmpty := faceImplies_subst sub.erase sourceEmpty
  have held := (pullCube_coverage sub source target).mpr forced
  have contradiction := (faceImplies_iff _ _).mp targetEmpty (signed target) valid held
  cases contradiction

theorem pullCube_consistent_origin (sub : CubeSub d e) {source : Profile d} {target : Profile e}
    (branch : target ∈ pullCube sub source) (valid : Consistent (signed target)) :
    Consistent (signed source) := by
  apply Classical.byContradiction
  intro invalid
  exact pullCube_inconsistent sub invalid ⟨target, branch, fun _ member => member⟩ valid

theorem pullCube_append_coverage (sub : CubeSub d e)
    {source row : Profile d} {chart image : Profile e}
    (held : ∃ pulled ∈ pullCube sub source, Covers chart pulled)
    (hit : image ∈ pullCube sub row) :
    ∃ pulled ∈ pullCube sub (source ++ row), Covers (chart ++ image) pulled := by
  obtain ⟨pulled, member, covered⟩ := held
  refine ⟨pulled ++ image, ?_, covered.append (fun _ h => h)⟩
  rw [pullCube_append]
  exact List.mem_flatMap.mpr ⟨pulled, member, List.mem_map.mpr ⟨image, hit, rfl⟩⟩

theorem pullCube_lift_coverage (sub : CubeSub d e) {source : Profile d} {chart : Profile e}
    (held : ∃ pulled ∈ pullCube sub source, Covers chart pulled) :
    ∃ pulled ∈ pullCube sub.lift (liftProfile source), Covers (liftProfile chart) pulled := by
  obtain ⟨pulled, member, covered⟩ := held
  rw [pullCube_liftProfile]
  exact ⟨liftProfile pulled, List.mem_map.mpr ⟨pulled, member, rfl⟩, covered.lift⟩

theorem pullCube_coverage_consistent_origin (sub : CubeSub d e)
    {source : Profile d} {chart : Profile e}
    (held : ∃ pulled ∈ pullCube sub source, Covers chart pulled) (valid : Consistent (signed chart)) :
    Consistent (signed source) := by
  obtain ⟨_, member, covered⟩ := held
  exact pullCube_consistent_origin sub member (covered.consistent valid)

theorem pullCube_overlap (sub : CubeSub d e) {left right : Profile d}
    {newLeft newRight : Profile e} (leftHit : newLeft ∈ pullCube sub left)
    (rightHit : newRight ∈ pullCube sub right) :
    liftProfile (newLeft ++ newRight) ∈ pullCube sub.lift (liftProfile (left ++ right)) := by
  rw [pullCube_liftProfile, pullCube_append]
  exact List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨_, leftHit, List.mem_map.mpr ⟨_, rightHit, rfl⟩⟩, rfl⟩

private theorem pushCharts_mapLines (line : Expr v (d+1)) (tail : System v d)
    (clauses : List (Profile d)) (rewrite : Expr v (d+1) → Expr v (d+1)) :
    (pushCharts line tail clauses).mapLines rewrite =
      pushCharts (rewrite line) (tail.mapLines rewrite) clauses := by
  induction clauses with
  | nil => rfl
  | cons c rest ih => simp only [pushCharts, System.mapLines, ih]

theorem substituteCubeSide_successors (sub : CubeSub d e) (side : System v d) :
    substituteCubeSide sub (side.mapLines Expr.succ) =
      (substituteCubeSide sub side).mapLines Expr.succ := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun d side => ∀ {e} (sub : CubeSub d e),
      substituteCubeSide sub (side.mapLines Expr.succ) =
        (substituteCubeSide sub side).mapLines Expr.succ)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) ?_ ?_ side sub
  · intros; rfl
  · intro _ profile line tail _ tailIH _ sub
    simp only [System.mapLines, substituteCubeSide, substituteCube, pushCharts_mapLines, tailIH sub]

/-- An equation reindexes to any chart forcing the pulled-back source chart.
    The mutual induction also transports the typing and boundary certificates. -/
theorem Eqn.substituteCube {a b : Expr v d} {source : Profile d} (eq : Eqn source a b)
    (sub : CubeSub d e) {target : Profile e} (forced : ∃ p ∈ pullCube sub source, Covers target p) :
    Eqn target (BoundSides.substituteCube sub a) (BoundSides.substituteCube sub b) := by
  refine Eqn.rec
    (motive_1 := fun {d} term _ => ∀ {e} (sub : CubeSub d e),
      Typed (BoundSides.substituteCube sub term))
    (motive_2 := fun {d} source a b _ => ∀ {e} (sub : CubeSub d e) {target : Profile e},
      (∃ p ∈ pullCube sub source, Covers target p) →
        Eqn target (BoundSides.substituteCube sub a) (BoundSides.substituteCube sub b))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ eq sub forced
  · intros; exact .zero
  · intro _ name _ _
    exact .var name
  · intro _ _ _ ih _ next
    exact .succ (ih next)
  · intro _ _ _ ih _ next
    exact .pred (ih next)
  · intro _ _ _ _ _ _ _ _ _ capIH lineIH lowerIH upperIH lowerEq overlapEq _ next
    refine .box (capIH next) ?_ ?_ ?_ ?_ ?_
    · intro branch member
      obtain ⟨old, inSide, _, lineEq⟩ := substituteCubeSide_origin member
      rw [← lineEq]
      exact lineIH old inSide next.lift
    · intro branch member
      obtain ⟨old, inSide, _, lineEq⟩ := substituteCubeSide_origin member
      rw [← lineEq, closeAt_cube]
      exact lowerIH old inSide next
    · intro branch member
      obtain ⟨old, inSide, _, lineEq⟩ := substituteCubeSide_origin member
      rw [← lineEq, closeAt_cube]
      exact upperIH old inSide next
    · intro branch member
      obtain ⟨old, inSide, hit, lineEq⟩ := substituteCubeSide_origin member
      rw [← lineEq, closeAt_cube]
      exact lowerEq old inSide next ⟨branch.1, hit, fun _ h => h⟩
    · intro left inLeft right inRight
      obtain ⟨oldL, oldInLeft, hitL, lineEqL⟩ := substituteCubeSide_origin inLeft
      obtain ⟨oldR, oldInRight, hitR, lineEqR⟩ := substituteCubeSide_origin inRight
      rw [← lineEqL, ← lineEqR]
      exact overlapEq oldL oldInLeft oldR oldInRight next.lift
        ⟨_, pullCube_overlap next hitL hitR, fun _ h => h⟩
  · intro _ _ _ _ ih _ next _ _
    exact .refl (ih next)
  · intro _ _ _ _ _ ih _ next _ held
    exact .symm (ih next held)
  · intro _ _ _ _ _ _ _ leftIH rightIH _ next _ held
    exact .trans (leftIH next held) (rightIH next held)
  · intro _ _ _ _ _ included _ ih _ next _ held
    exact ih next (pullCube_restrict next included held)
  · intro _ _ _ _ invalid _ _ leftIH rightIH _ next _ held
    exact .empty (pullCube_inconsistent next invalid held) (leftIH next) (rightIH next)
  · intro _ _ _ _ _ ih _ next _ held
    exact .succ (ih next held)
  · intro _ _ _ _ _ ih _ next _ held
    exact .pred (ih next held)
  · intros; exact .predZero
  · intro _ _ _ _ ih _ next _ _
    exact .predSucc (ih next)
  · intro _ _ _ _ _ _ _ _ leftIH rightIH capIH _ next _ held
    exact .boxCap (leftIH next) (rightIH next) (capIH next held)
  · intro _ cap side branch source _ member included ih _ next target held
    obtain ⟨clause, inPull, covers⟩ := pullCube_restrict next included held
    have full := Eqn.full (profile := target) (ih next)
      (substituteCubeSide_branch next member inPull) covers
    rw [closeAt_cube] at full
    exact full
  · intro _ side _ _ zeroLines ih _ next _ _
    apply Eqn.zero (ih next)
    intro branch member
    obtain ⟨old, inSide, _, lineEq⟩ := substituteCubeSide_origin member
    rw [← lineEq, zeroLines old inSide]
    rfl
  · intro _ cap side _ _ _ leftIH rightIH _ next _ _
    have left := leftIH next
    simp only [BoundSides.substituteCube, substituteCubeSide_successors] at left ⊢
    exact .successor left (rightIH next)
  · intro _ _ _ a b restricted previous _ hit _ _ eqIH _ _ _ next _ held
    rw [substitute_cube_afterBasic a, substitute_cube_afterBasic b]
    apply eqIH ((CubeSub.fromBasic previous).thenDo next)
    simpa only [← pullCube_after_basic, hit, Option.toList_some, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] using held
  · intro _ _ _ _ _ _ _ _ _ forward backward _ _ leftIH rightIH capIH forwardIH backwardIH _ next _ held
    refine Eqn.boxScopedRows_of_matches (leftIH next) (rightIH next) (capIH next held) ?_ ?_
    · intro target member valid
      obtain ⟨old, inOld, hit, lineEq⟩ := substituteCubeSide_origin member
      have heldOnRow := pullCube_append_coverage next held hit
      have oldValid := pullCube_coverage_consistent_origin next heldOnRow valid
      let other := forward old inOld oldValid
      obtain ⟨face, inPull, covered⟩ := pullCube_restrict next other.covers heldOnRow
      refine ⟨⟨face, BoundSides.substituteCube next.lift other.line,
        substituteCubeSide_branch next other.member inPull, covered⟩, ?_⟩
      rw [← lineEq]
      exact forwardIH old inOld oldValid next.lift (pullCube_lift_coverage next heldOnRow)
    · intro target member valid
      obtain ⟨old, inOld, hit, lineEq⟩ := substituteCubeSide_origin member
      have heldOnRow := pullCube_append_coverage next held hit
      have oldValid := pullCube_coverage_consistent_origin next heldOnRow valid
      let other := backward old inOld oldValid
      obtain ⟨face, inPull, covered⟩ := pullCube_restrict next other.covers heldOnRow
      refine ⟨⟨face, BoundSides.substituteCube next.lift other.line,
        substituteCubeSide_branch next other.member inPull, covered⟩, ?_⟩
      rw [← lineEq]
      exact backwardIH old inOld oldValid next.lift (pullCube_lift_coverage next heldOnRow)

theorem Typed.substituteCube {term : Expr v d} (typed : Typed term) (sub : CubeSub d e) :
    Typed (BoundSides.substituteCube sub term) := by
  have forced : ∃ p ∈ pullCube sub [], Covers ([] : Profile e) p :=
    ⟨[], List.mem_cons_self, covers_empty []⟩
  exact ((Eqn.refl (profile := []) typed).substituteCube sub forced).typed.1

/-- Composition of general cube substitutions is a source equation.
    Sequential and direct DNF expansion can order rows differently. The
    two typed results have matching clauses and equal whole open lines. -/
theorem substituteCube_compose_eqn (term : Expr v d) (typed : Typed term)
    (first : CubeSub d e) (next : CubeSub e f) (profile : Profile f) :
    Eqn profile (substituteCube next (substituteCube first term))
      (substituteCube (first.thenDo next) term) := by
  refine Expr.rec
    (motive_1 := fun d term => ∀ {e f} (first : CubeSub d e) (next : CubeSub e f),
      Typed term → ∀ profile : Profile f,
      Eqn profile (substituteCube next (substituteCube first term))
        (substituteCube (first.thenDo next) term))
    (motive_2 := fun d side => ∀ branch ∈ side.entries,
      ∀ {e f} (first : CubeSub (d+1) e) (next : CubeSub e f),
        Typed branch.2 → ∀ profile : Profile f,
        Eqn profile (substituteCube next (substituteCube first branch.2))
          (substituteCube (first.thenDo next) branch.2))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ term first next typed profile
  · intros
    exact .refl .zero
  · intro _ index _ _ _ _ _ _
    exact .refl (.var index)
  · intro _ _ ih _ _ first next typed profile
    exact .succ (ih first next typed.unSucc profile)
  · intro _ _ ih _ _ first next typed profile
    cases typed with
    | pred child => exact .pred (ih first next child profile)
  · intro _ cap side capIH sideIH _ _ first next typed profile
    have lineTyped (branch : _ × _) (member : branch ∈ side.entries) : Typed branch.2 := by
      cases typed with
      | box _ lines _ _ _ _ => exact lines branch member
    have serialTyped := (typed.substituteCube first).substituteCube next
    have directTyped := typed.substituteCube (first.thenDo next)
    have capEq := capIH first next typed.cap []
    have changedCap := serialTyped.replaceCap capEq
    refine (Eqn.boxCap serialTyped changedCap (capEq.restrict (covers_empty profile))).trans ?_
    refine Eqn.boxRows_of_matches changedCap directTyped ?_ ?_
    · intro head member
      obtain ⟨middle, inMiddle, secondHit, secondLine⟩ := substituteCubeSide_origin member
      obtain ⟨origin, inSide, firstHit, firstLine⟩ := substituteCubeSide_origin inMiddle
      have mapped := (pullCube_compose_member first next origin.1 head.1).mpr
        ⟨middle.1, firstHit, secondHit⟩
      refine ⟨substituteCube (first.thenDo next).lift origin.2,
        substituteCubeSide_branch (first.thenDo next) inSide mapped, ?_⟩
      rw [← secondLine, ← firstLine, ← CubeSub.lift_compose]
      exact sideIH origin inSide first.lift next.lift (lineTyped origin inSide) _
    · intro head member
      obtain ⟨origin, inSide, hit, exactLine⟩ := substituteCubeSide_origin member
      obtain ⟨profile, firstHit, secondHit⟩ :=
        (pullCube_compose_member first next origin.1 head.1).mp hit
      have inMiddle := substituteCubeSide_branch first inSide firstHit
      refine ⟨substituteCube next.lift (substituteCube first.lift origin.2),
        substituteCubeSide_branch next inMiddle secondHit, ?_⟩
      rw [← exactLine, ← CubeSub.lift_compose]
      exact sideIH origin inSide first.lift next.lift (lineTyped origin inSide) _
  · intro _ _ impossible
    cases impossible
  · intro _ _ _ _ lineIH tailIH branch member
    rcases List.mem_cons.mp member with h | h
    · subst branch
      exact lineIH
    · exact tailIH branch h

/-- Hereditary substitution and evaluation yield judgmentally equal terms
    on every chart, even when substitution activates a dormant side. -/
theorem substituteCube_evaluate {term : Expr v d} (typed : Typed term) (sub : CubeSub d e)
    (target : Profile e) :
    Eqn target (substituteCube sub (evaluate term)) (evaluate (substituteCube sub term)) := by
  have forced : ∃ p ∈ pullCube sub [], Covers target p :=
    ⟨[], List.mem_cons_self, covers_empty target⟩
  exact .trans ((evaluate_sound term typed []).substituteCube sub forced).symm
    (evaluate_sound (substituteCube sub term) (typed.substituteCube sub) target)

theorem hereditaryCube_compose_eqn {term : Expr v d} (typed : Typed term)
    (first : CubeSub d e) (next : CubeSub e f) (profile : Profile f) :
    Eqn profile
      (evaluate (substituteCube next (evaluate (substituteCube first term))))
      (evaluate (substituteCube (first.thenDo next) term)) := by
  have firstTyped := typed.substituteCube first
  have firstEvaluation := evaluate_sound _ firstTyped []
  have nextEvaluation := firstEvaluation.substituteCube next
    (target := profile) ⟨[], List.mem_cons_self, covers_empty profile⟩
  have nestedSound := evaluate_sound _ nextEvaluation.typed.right profile
  exact nestedSound.symm.trans (nextEvaluation.symm.trans
    ((substituteCube_compose_eqn term typed first next profile).trans
      (evaluate_sound _ (typed.substituteCube (first.thenDo next)) profile)))

section CompositionExample

private def sourceProfile : Profile 2 := [(0, true), (1, true)]

private def sourceSide : System 1 2 := .cons sourceProfile (.var 0) .empty

private def sourceTerm : Expr 1 2 := .box (.var 0) sourceSide

private theorem source_typed : Typed sourceTerm :=
  Typed.singletonBox sourceProfile (.var 0) (.var 0) (.var 0) (.var 0) (.refl (.var 0))

private def firstSub : CubeSub 2 4 := fun name =>
  if name.val = 0 then .meet (.literal 0 true) (.literal 1 true)
  else .join (.literal 2 true) (.literal 3 true)

private def secondSub : CubeSub 4 5 := fun name =>
  match name.val with
  | 0 => .join (.literal 0 true) (.literal 1 true)
  | 1 => .literal 2 true
  | 2 => .literal 3 true
  | _ => .literal 4 true

-- The first map makes one join; the second puts a join in a preceding
-- factor. The resulting products use different loop order.
example : (substituteCubeSide secondSub (substituteCubeSide firstSub sourceSide)).entries.map Prod.fst ≠
    (substituteCubeSide (firstSub.thenDo secondSub) sourceSide).entries.map Prod.fst := by
  decide

example : Eqn [] (substituteCube secondSub (substituteCube firstSub sourceTerm))
    (substituteCube (firstSub.thenDo secondSub) sourceTerm) :=
  substituteCube_compose_eqn sourceTerm source_typed firstSub secondSub []

end CompositionExample

end NatCubical.BoundSides
