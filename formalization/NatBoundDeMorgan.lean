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

private theorem pull_append_bind (sub : Sub d e) (left right : Profile d) :
    pull sub (left ++ right) = (pull sub left).bind (fun p => (pull sub right).map (p ++ ·)) := by
  induction left with
  | nil => cases h : pull sub right <;> simp [pull, h]
  | cons literal rest ih =>
    rcases literal with ⟨name, positive⟩
    cases value : sub name with
    | endpoint endpoint =>
      by_cases agrees : endpoint = positive <;> simp [pull, value, agrees, ih]
    | name renamed =>
      cases leftResult : pull sub rest <;> cases rightResult : pull sub right <;>
        simp [pull, value, ih, leftResult, rightResult]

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

end NatCubical.BoundSides
