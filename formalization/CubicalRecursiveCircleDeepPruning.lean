import CubicalRecursiveCircleChartPruning

namespace NatCubical.DependentVectors.RecursiveCircle

open BoundSides (Covers CubeSub Profile Sub Image pull liftProfile signed)
open CCHMGeometry (Consistent consistentB consistentB_iff)
open SimpleFunctions (ChartImage ReductionPath)

mutual
  /-- Prune the cap on the ambient chart, and each whole open line on
      the lifted intersection with its own guard. -/
  def Expr.pruneDeep (chart : Profile d) : Expr d → Expr d
    | .atom value => .atom value
    | .hcomp cap rows => .hcomp (cap.pruneDeep chart) (rows.pruneDeep chart)

  def Rows.pruneDeep (chart : Profile d) : Rows d → Rows d
    | .empty => .empty
    | .cons face line rest =>
      let scope := chart ++ face
      if consistentB (signed scope) then
        .cons face (line.pruneDeep (liftProfile scope)) (rest.pruneDeep chart)
      else rest.pruneDeep chart
end

theorem Rows.mem_pruneDeep_iff (chart : Profile d) (rows : Rows d) (row : Profile d × Expr (d+1)) :
    row ∈ (rows.pruneDeep chart).entries ↔
      ∃ old ∈ rows.entries, Consistent (signed (chart ++ old.1)) ∧
        (old.1, old.2.pruneDeep (liftProfile (chart ++ old.1))) = row :=
  match rows with
  | .empty => by simp [Rows.pruneDeep, Rows.entries]
  | .cons face line rest => by
    have ih := Rows.mem_pruneDeep_iff chart rest row
    cases test : consistentB (signed (chart ++ face)) with
    | false =>
      simp only [Rows.pruneDeep, test, Bool.false_eq_true, ite_false, ih, Rows.entries, List.mem_cons]
      constructor
      · rintro ⟨old, member, valid, shape⟩
        exact ⟨old, .inr member, valid, shape⟩
      · rintro ⟨old, rfl | member, valid, shape⟩
        · have impossible := (consistentB_iff _).mpr valid
          rw [test] at impossible
          cases impossible
        · exact ⟨old, member, valid, shape⟩
    | true =>
      simp only [Rows.pruneDeep, test, ite_true, Rows.entries, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨old, member, valid, shape⟩)
        · exact ⟨(face, line), .inl rfl, (consistentB_iff _).mp test, rfl⟩
        · exact ⟨old, .inr member, valid, shape⟩
      · rintro ⟨old, rfl | member, valid, shape⟩
        · exact .inl shape.symm
        · exact .inr ⟨old, member, valid, shape⟩
termination_by structural rows

private theorem appCovers {target left right : Profile d}
    (first : Covers target left) (next : Covers target right) : Covers target (left ++ right) := by
  intro literal member
  rcases List.mem_append.mp member with before | after
  · exact first literal before
  · exact next literal after

private theorem coverRefl (profile : Profile d) : Covers profile profile :=
  fun _ member => member

private theorem scopeLeft (chart left right : Profile d) :
    Covers ((chart ++ left) ++ right) (chart ++ left) :=
  BoundSides.covers_append_left _ _

private theorem scopeRight (chart left right : Profile d) :
    Covers ((chart ++ left) ++ right) (chart ++ right) :=
  appCovers ((scopeLeft chart left right).trans (BoundSides.covers_append_left _ _))
    (BoundSides.covers_append_right _ _)

private theorem scopeOverlap (chart left right : Profile d) :
    Covers ((chart ++ left) ++ right) (left ++ right) :=
  appCovers ((scopeLeft chart left right).trans (BoundSides.covers_append_right _ _))
    (BoundSides.covers_append_right _ _)

theorem Rows.sameExtent_pruneDeep (chart : Profile d) (rows : Rows d) :
    SameExtent chart rows (rows.pruneDeep chart) := by
  apply (sameExtent_iff_profiles _ _ _).mpr
  intro scope valid refines
  constructor
  · rintro ⟨old, member, full⟩
    have visible := (appCovers refines full).consistent valid
    exact ⟨(old.1, old.2.pruneDeep (liftProfile (chart ++ old.1))),
      (Rows.mem_pruneDeep_iff _ _ _).mpr ⟨old, member, visible, rfl⟩, full⟩
  · rintro ⟨pruned, member, full⟩
    obtain ⟨old, oldMember, _, rfl⟩ := (Rows.mem_pruneDeep_iff _ _ _).mp member
    exact ⟨old, oldMember, full⟩

theorem SystemTyped.pruneDeep_equivalent {term : Expr d} (typed : SystemTyped term) (chart : Profile d) :
    SystemEq chart term (term.pruneDeep chart) :=
  match term with
  | .atom value => .atom (.refl value)
  | .hcomp cap rows => by
    obtain ⟨⟨capTyped, sides⟩, overlap⟩ := (systemTyped_hcomp_iff cap rows).mp typed
    refine .hcomp (capTyped.pruneDeep_equivalent chart) (Rows.sameExtent_pruneDeep chart rows) ?_
    intro left leftMember right rightMember
    obtain ⟨old, oldMember, _, rfl⟩ := (Rows.mem_pruneDeep_iff _ _ _).mp rightMember
    have lineEq := (sides old oldMember).1.1.pruneDeep_equivalent (liftProfile (chart ++ old.1))
    exact ((overlap left leftMember old oldMember).refine (scopeOverlap chart left.1 old.1).lift).trans
      (lineEq.refine (scopeRight chart left.1 old.1).lift)
termination_by term.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box oldMember

private theorem consistentTriple {first next last : Profile d}
    (ab : Consistent (signed (first ++ next))) (ac : Consistent (signed (first ++ last)))
    (bc : Consistent (signed (next ++ last))) :
    Consistent (signed ((first ++ next) ++ last)) := by
  simp only [Consistent, signed, List.map_append, List.mem_append] at ab ac bc ⊢
  intro literal hit opposite
  rcases hit with (a | b) | c <;> rcases opposite with (a' | b') | c'
  · exact ab _ (.inl a) (.inl a')
  · exact ab _ (.inl a) (.inr b')
  · exact ac _ (.inl a) (.inr c')
  · exact ab _ (.inr b) (.inl a')
  · exact ab _ (.inr b) (.inr b')
  · exact bc _ (.inl b) (.inr c')
  · exact ac _ (.inr c) (.inl a')
  · exact bc _ (.inr c) (.inl b')
  · exact ac _ (.inr c) (.inr c')

private theorem consistentLift (p : Profile d) :
    Consistent (signed (liftProfile p)) ↔ Consistent (signed p) := by
  simp only [liftProfile, signed, List.map_map, Consistent]
  constructor
  · intro good literal inOriginal inOpposite
    obtain ⟨original, originalIn, rfl⟩ := List.mem_map.mp inOriginal
    obtain ⟨other, otherIn, oppositeEq⟩ := List.mem_map.mp inOpposite
    have image := List.mem_map_of_mem (f := fun l : Fin d × Bool => (l.1.succ.val,l.2)) originalIn
    apply good _ image
    have indexEq : other.1.val = original.1.val := congrArg Prod.fst oppositeEq
    have valueEq : other.2 = !original.2 := congrArg Prod.snd oppositeEq
    apply List.mem_map.mpr
    exact ⟨other, otherIn, by simp only [Function.comp_apply, CCHMGeometry.opposite,
      Fin.val_succ, indexEq, valueEq]⟩
  · intro good literal member opposite
    obtain ⟨original, originalIn, rfl⟩ := List.mem_map.mp member
    obtain ⟨other, otherIn, oppositeEq⟩ := List.mem_map.mp opposite
    have indexEq : other.1.val = original.1.val := by
      have next := congrArg Prod.fst oppositeEq
      change other.1.val + 1 = original.1.val + 1 at next
      omega
    have valueEq : other.2 = !original.2 := congrArg Prod.snd oppositeEq
    exact good _ (List.mem_map.mpr ⟨original, originalIn, rfl⟩)
      (List.mem_map.mpr ⟨other, otherIn, Prod.ext indexEq valueEq⟩)

private theorem pruneExtent {chart q r : Profile d} {left right : Rows d}
    (old : extentIncluded chart left right) (compatible : Consistent (signed (q ++ chart)))
    (qr : Covers (q ++ chart) r) :
    extentIncluded chart (left.pruneDeep q) (right.pruneDeep r) := by
  intro input inputIn valid
  obtain ⟨source, sourceIn, sourceLive, rfl⟩ := (Rows.mem_pruneDeep_iff _ _ _).mp inputIn
  obtain ⟨selected, selectedIn, active⟩ := old source sourceIn valid
  have together := consistentTriple compatible sourceLive valid
  have covered := appCovers ((BoundSides.covers_append_left (q ++ chart) source.1).trans qr)
    ((appCovers
      ((BoundSides.covers_append_left (q ++ chart) source.1).trans (BoundSides.covers_append_right q chart))
      (BoundSides.covers_append_right (q ++ chart) source.1)).trans active)
  exact ⟨(selected.1, selected.2.pruneDeep (liftProfile (r ++ selected.1))),
    (Rows.mem_pruneDeep_iff _ _ _).mpr ⟨selected, selectedIn, covered.consistent together, rfl⟩, active⟩

/-- Two pruning profiles may differ by constraints already forced on the
    comparison chart. On a nonempty joint scope the old comparison survives. -/
theorem SystemEq.pruneDeep_congr {chart q r : Profile d} {left right : Expr d}
    (same : SystemEq chart left right) (visible : Consistent (signed (q ++ chart)))
    (qr : Covers (q ++ chart) r) (rq : Covers (r ++ chart) q) :
    SystemEq chart (left.pruneDeep q) (right.pruneDeep r) :=
  match same with
  | .empty impossible => .empty impossible
  | .atom value => .atom value
  | .hcomp caps extents cross => by
    have visibleRight : Consistent (signed (r ++ chart)) :=
      (appCovers qr (BoundSides.covers_append_right _ _)).consistent visible
    refine .hcomp (caps.pruneDeep_congr visible qr rq)
      ⟨pruneExtent extents.1 visible qr, pruneExtent extents.2 visibleRight rq⟩ ?_
    intro left leftMember right rightMember
    obtain ⟨a, aMember, aVisible, rfl⟩ := (Rows.mem_pruneDeep_iff _ _ _).mp leftMember
    obtain ⟨b, bMember, bVisible, rfl⟩ := (Rows.mem_pruneDeep_iff _ _ _).mp rightMember
    let overlap := (chart ++ a.1) ++ b.1
    by_cases consistent : Consistent (signed overlap)
    · have scopeA : Covers overlap (chart ++ a.1) := BoundSides.covers_append_left _ _
      have scopeB : Covers overlap b.1 := BoundSides.covers_append_right _ _
      have scopeChart := scopeA.trans (BoundSides.covers_append_left chart a.1)
      have scopeAOnly := scopeA.trans (BoundSides.covers_append_right chart a.1)
      have bc := (appCovers scopeChart scopeB).consistent consistent
      have newB := consistentTriple visibleRight bVisible bc
      have qWithB := (appCovers ((BoundSides.covers_append_left (r ++ chart) b.1).trans rq)
        (BoundSides.covers_append_right (r ++ chart) b.1)).consistent newB
      have newA := consistentTriple visible aVisible (scopeA.consistent consistent)
      have qAndA : Consistent (signed (q ++ (chart ++ a.1))) := by simpa only [List.append_assoc] using newA
      have allQ : Consistent (signed (q ++ overlap)) := by
        simpa only [overlap, List.append_assoc] using consistentTriple qAndA qWithB consistent
      have liftedQ : Consistent (signed (liftProfile (q ++ a.1) ++ liftProfile overlap)) := by
        have keepQ := BoundSides.covers_append_left q overlap
        have keepO := BoundSides.covers_append_right q overlap
        have joined := appCovers (appCovers keepQ (keepO.trans scopeAOnly)) keepO
        rw [show liftProfile (q ++ a.1) ++ liftProfile overlap = liftProfile ((q ++ a.1) ++ overlap) by
          simp only [liftProfile, List.map_append]]
        exact (consistentLift _).mpr (joined.consistent allQ)
      have subScopes {outer inner x y : Profile d}
          (move : Covers (outer ++ chart) inner) (subChart : Covers overlap y) :
          Covers ((outer ++ x) ++ overlap) (inner ++ y) := by
        have coversPart := (BoundSides.covers_append_left (outer ++ x) overlap).trans (BoundSides.covers_append_left outer x)
        have preserveOverlap := BoundSides.covers_append_right (outer ++ x) overlap
        exact appCovers ((appCovers coversPart (preserveOverlap.trans scopeChart)).trans move)
          (preserveOverlap.trans subChart)
      exact (cross a aMember b bMember).pruneDeep_congr liftedQ
        (by simpa only [overlap, liftProfile, List.map_append] using (subScopes (x := a.1) qr scopeB).lift)
        (by simpa only [overlap, liftProfile, List.map_append] using (subScopes (x := b.1) rq scopeAOnly).lift)
    · exact .empty (fun good => consistent ((consistentLift _).mp good))
termination_by left.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box aMember

private def InjectiveNames (sub : Sub d e) : Prop :=
  ∀ {a b name}, sub a = .name name → sub b = .name name → a = b

private theorem InjectiveNames.close (endpoint : Bool) : InjectiveNames (Sub.close endpoint : Sub (d+1) d) := by
  intro a b name
  refine Fin.cases ?_ (fun a => ?_) a
  · simp [Sub.close]
  · refine Fin.cases ?_ (fun b => ?_) b
    · simp [Sub.close]
    · intro left right
      simp only [Sub.close, Fin.cases_succ, Image.name.injEq] at left right
      exact congrArg Fin.succ (left.trans right.symm)

private theorem InjectiveNames.lift {sub : Sub d e} (injective : InjectiveNames sub) :
    InjectiveNames sub.lift := by
  intro a b name
  refine Fin.cases ?_ (fun a => ?_) a
  · refine Fin.cases ?_ (fun b => ?_) b
    · intros; rfl
    · cases hit : sub b <;> simp [Sub.lift, hit, Image.raise]
      intro fresh old
      exact (Fin.succ_ne_zero _ (old.trans fresh.symm)).elim
  · refine Fin.cases ?_ (fun b => ?_) b
    · cases hit : sub a <;> simp [Sub.lift, hit, Image.raise]
      intro old fresh
      exact (Fin.succ_ne_zero _ (old.trans fresh.symm)).elim
    · cases first : sub a <;> cases second : sub b <;> simp [Sub.lift, first, second, Image.raise]
      intro left right
      have names := Fin.succ_inj.mp (left.trans right.symm)
      cases names
      exact injective first second

private theorem pull_member_origin {sub : Sub d e} {profile : Profile d} {pulled : Profile e}
    (hit : pull sub profile = some pulled) {name : Fin e} {value : Bool}
    (member : (name, value) ∈ pulled) :
    ∃ old, sub old = .name name ∧ (old, value) ∈ profile := by
  induction profile generalizing pulled with
  | nil =>
    have none : [] = pulled := Option.some.inj hit
    subst pulled
    cases member
  | cons literal tail ih =>
    obtain ⟨old, endpoint⟩ := literal
    cases image : sub old with
    | endpoint actual =>
      by_cases accepted : actual = endpoint
      · have found : pull sub tail = some pulled := by simpa [pull, image, accepted] using hit
        obtain ⟨origin, named, inTail⟩ := ih found member
        exact ⟨origin, named, List.mem_cons_of_mem _ inTail⟩
      · simp [pull, image, accepted] at hit
    | name next =>
      cases found : pull sub tail with
      | none => simp [pull, image, found] at hit
      | some rest =>
        have equal : (next, endpoint) :: rest = pulled := by simpa [pull, image, found] using hit
        subst pulled
        rcases List.mem_cons.mp member with atHead | inTail
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj atHead
          exact ⟨old, image, List.mem_cons_self⟩
        · obtain ⟨origin, named, inTail⟩ := ih found inTail
          exact ⟨origin, named, List.mem_cons_of_mem _ inTail⟩

private theorem pull_live {sub : Sub d e} (injective : InjectiveNames sub)
    {profile : Profile d} {pulled : Profile e} (valid : Consistent (signed profile))
    (hit : pull sub profile = some pulled) : Consistent (signed pulled) := by
  intro literal here other
  obtain ⟨⟨name, value⟩, inPull, rfl⟩ := List.mem_map.mp here
  obtain ⟨⟨otherName, otherValue⟩, oppositeInPull, equal⟩ := List.mem_map.mp other
  have sameName : otherName = name := Fin.ext (congrArg Prod.fst equal)
  have sameValue : otherValue = !value := by
    have flags := congrArg Prod.snd equal
    exact flags
  subst otherName
  subst otherValue
  obtain ⟨a, ha, first⟩ := pull_member_origin hit inPull
  obtain ⟨b, hb, second⟩ := pull_member_origin hit oppositeInPull
  have same := injective ha hb
  subst b
  exact valid (a.val, value) (List.mem_map.mpr ⟨_, first, rfl⟩)
    (List.mem_map.mpr ⟨_, second, rfl⟩)

private theorem pull_iff_consistent {d e : Nat} {sub : Sub d e} (injective : InjectiveNames sub)
    {original : Profile d} {image : Profile e} (hit : pull sub original = some image) :
    Consistent (signed original) ↔ Consistent (signed image) := by
  refine ⟨fun valid => pull_live injective valid hit, fun valid => ?_⟩
  apply BoundSides.pullCube_consistent_origin (CubeSub.fromBasic sub) (target := image) ?_ valid
  rw [BoundSides.pullCube_basic, hit]
  exact List.mem_cons_self

private theorem pull_consistency_same {d e : Nat} {sub : Sub d e} (injective : InjectiveNames sub)
    {chart face : Profile d} {target projected : Profile e}
    (chartHit : pull sub chart = some target) (faceHit : pull sub face = some projected) :
    consistentB (signed (chart ++ face)) = consistentB (signed (target ++ projected)) := by
  have pulled : pull sub (chart ++ face) = some (target ++ projected) := by
    rw [BoundSides.pull_append, chartHit, faceHit]
    rfl
  have same := (consistentB_iff (signed (chart ++ face))).trans
    ((pull_iff_consistent injective pulled).trans (consistentB_iff (signed (target ++ projected))).symm)
  exact Bool.eq_iff_iff.mpr same

mutual
  private theorem Expr.pruneDeep_basic (term : Expr d) (sub : Sub d e) (injective : InjectiveNames sub)
      {chart : Profile d} {target : Profile e} (hit : pull sub chart = some target) :
      (term.pruneDeep chart).reindex (CubeSub.fromBasic sub) =
        (term.reindex (CubeSub.fromBasic sub)).pruneDeep target :=
    match term with
    | .atom _ => rfl
    | .hcomp cap rows => by
      simp only [Expr.pruneDeep, Expr.reindex]
      rw [cap.pruneDeep_basic sub injective hit, rows.pruneDeep_basic sub injective hit]
  termination_by structural term

  private theorem Rows.pruneDeep_basic (rows : Rows d) (sub : Sub d e) (injective : InjectiveNames sub)
      {chart : Profile d} {target : Profile e} (hit : pull sub chart = some target) :
      (rows.pruneDeep chart).reindex (CubeSub.fromBasic sub) =
        (rows.reindex (CubeSub.fromBasic sub)).pruneDeep target :=
    match rows with
    | .empty => rfl
    | .cons face line rest => by
      have tail := rest.pruneDeep_basic sub injective hit
      cases picked : pull sub face with
      | none =>
        cases keep : consistentB (signed (chart ++ face)) <;>
          simp [Rows.pruneDeep, Rows.reindex, BoundSides.pullCube_basic, picked, keep, Rows.withFaces, tail]
      | some projected =>
        have both : pull sub (chart ++ face) = some (target ++ projected) := by
          rw [BoundSides.pull_append, hit, picked]
          rfl
        have lifted : pull sub.lift (liftProfile (chart ++ face)) = some (liftProfile (target ++ projected)) := by
          rw [BoundSides.pull_liftProfile, both]
          rfl
        have keep := pull_consistency_same injective hit picked
        have sides := line.pruneDeep_basic sub.lift injective.lift lifted
        cases keepTarget : consistentB (signed (target ++ projected)) <;>
          simp [Rows.pruneDeep, Rows.reindex, BoundSides.pullCube_basic, picked, keep, keepTarget,
            Rows.withFaces, tail, ← CubeSub.fromBasic_lift, sides]
  termination_by structural rows
end

theorem Expr.pruneDeep_endpoint (line : Expr (d+1)) (chart : Profile d) (side : Bool) :
    (line.pruneDeep (liftProfile chart)).endpoint side = (line.endpoint side).pruneDeep chart := by
  unfold Expr.endpoint
  rw [← CubeSub.close_fromBasic]
  exact line.pruneDeep_basic _ (InjectiveNames.close side) (BoundSides.pull_close_liftProfile side chart)

/-- Pruning meets the original global typing judgment. A retained line
    still has both endpoint typings, its lower equation on its original
    guard, and every original overlap equation with surviving lines. -/
theorem SystemTyped.pruneDeep_typed {term : Expr d} (typed : SystemTyped term) (chart : Profile d) :
    SystemTyped (term.pruneDeep chart) :=
  match term with
  | .atom value => typed
  | .hcomp cap rows => by
    obtain ⟨⟨capValid, sides⟩, overlap⟩ := (systemTyped_hcomp_iff cap rows).mp typed
    apply (systemTyped_hcomp_iff (cap.pruneDeep chart) (rows.pruneDeep chart)).mpr
    refine ⟨⟨capValid.pruneDeep_typed chart, ?_⟩, ?_⟩
    · intro row member
      obtain ⟨old, oldMember, visible, rfl⟩ := (Rows.mem_pruneDeep_iff _ _ _).mp member
      have oldTyped := sides old oldMember
      have lineOk := oldTyped.1.1.pruneDeep_typed (liftProfile (chart ++ old.1))
      refine ⟨⟨lineOk, systemTyped_reindex _ lineOk _, systemTyped_reindex _ lineOk _⟩, ?_⟩
      change SystemEq old.1 (cap.pruneDeep chart) ((old.2.pruneDeep (liftProfile (chart ++ old.1))).endpoint false)
      rw [Expr.pruneDeep_endpoint]
      exact oldTyped.2.pruneDeep_congr visible (fun _ m => m)
        (BoundSides.covers_append_left (chart ++ old.1) old.1 |>.trans (BoundSides.covers_append_left _ _))
    · intro left leftMember right rightMember
      obtain ⟨a, aMember, aVisible, rfl⟩ := (Rows.mem_pruneDeep_iff _ _ _).mp leftMember
      obtain ⟨b, bMember, bVisible, rfl⟩ := (Rows.mem_pruneDeep_iff _ _ _).mp rightMember
      change SystemEq (liftProfile (a.1 ++ b.1)) (a.2.pruneDeep (liftProfile (chart ++ a.1)))
        (b.2.pruneDeep (liftProfile (chart ++ b.1)))
      by_cases consistent : Consistent (signed (a.1 ++ b.1))
      · have all := consistentTriple aVisible bVisible consistent
        have visible : Consistent (signed (liftProfile (chart ++ a.1) ++ liftProfile (a.1 ++ b.1))) := by
          rw [show liftProfile (chart ++ a.1) ++ liftProfile (a.1 ++ b.1) =
            liftProfile ((chart ++ a.1) ++ (a.1 ++ b.1)) by simp only [liftProfile, List.map_append]]
          apply (consistentLift _).mpr
          have first := BoundSides.covers_append_left (chart ++ a.1) b.1
          exact (appCovers first (appCovers (first.trans (BoundSides.covers_append_right chart a.1))
            (BoundSides.covers_append_right _ _))).consistent all
        have scopeCover {a b : Profile d} (covers : Covers (a ++ b) b) :
            Covers (liftProfile (chart ++ a) ++ liftProfile (a ++ b)) (liftProfile (chart ++ b)) := by
          have before := BoundSides.covers_append_left (chart ++ a) (a ++ b)
          have after := BoundSides.covers_append_right (chart ++ a) (a ++ b)
          simpa only [liftProfile, List.map_append] using
            (appCovers (before.trans (BoundSides.covers_append_left chart a)) (after.trans covers)).lift
        have other : Covers (liftProfile (chart ++ b.1) ++ liftProfile (a.1 ++ b.1)) (liftProfile (chart ++ a.1)) := by
          have before := BoundSides.covers_append_left (chart ++ b.1) (a.1 ++ b.1)
          have after := BoundSides.covers_append_right (chart ++ b.1) (a.1 ++ b.1)
          simpa only [liftProfile, List.map_append] using
            (appCovers (before.trans (BoundSides.covers_append_left chart b.1))
              (after.trans (BoundSides.covers_append_left a.1 b.1))).lift
        exact (overlap a aMember b bMember).pruneDeep_congr visible (scopeCover (BoundSides.covers_append_right _ _)) other
      · exact .empty (fun valid => consistent ((consistentLift _).mp valid))
termination_by term.height
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  · exact line_lt_box oldMember

mutual
  theorem Expr.pruneDeep_weight (chart : Profile d) (term : Expr d) :
      term = term.pruneDeep chart ∨ (term.pruneDeep chart).contextWeight < term.contextWeight :=
    match term with
    | .atom _ => .inl rfl
    | .hcomp cap rows => by
      have caps := cap.pruneDeep_weight chart
      have sides := rows.pruneDeep_weight chart
      simp only [Expr.pruneDeep, Expr.contextWeight]
      rcases caps with sameCap | lessCap <;> rcases sides with sameRows | lessRows
      · exact .inl ((congrArg (fun x => Expr.hcomp x rows) sameCap).trans (congrArg (Expr.hcomp (cap.pruneDeep chart)) sameRows))
      · exact .inr (by rw [← sameCap]; omega)
      · exact .inr (by rw [← sameRows]; omega)
      · exact .inr (by omega)
  termination_by structural term

  theorem Rows.pruneDeep_weight (chart : Profile d) (rows : Rows d) :
      rows = rows.pruneDeep chart ∨ (rows.pruneDeep chart).contextWeight < rows.contextWeight :=
    match rows with
    | .empty => .inl rfl
    | .cons face line rest => by
      have tails := rest.pruneDeep_weight chart
      cases test : consistentB (signed (chart ++ face)) with
      | false =>
        have head := line.contextWeight_positive
        simp only [Rows.pruneDeep, test, Bool.false_eq_true, ite_false, Rows.contextWeight]
        rcases tails with sameTail | lessTail
        · exact .inr (by rw [← sameTail]; omega)
        · exact .inr (by omega)
      | true =>
        have lines := line.pruneDeep_weight (liftProfile (chart ++ face))
        simp only [Rows.pruneDeep, test, ite_true, Rows.contextWeight]
        rcases lines with sameLine | lessLine <;> rcases tails with sameTail | lessTail
        · exact .inl ((congrArg (fun x => Rows.cons face x rest) sameLine).trans
          (congrArg (Rows.cons face (line.pruneDeep (liftProfile (chart ++ face)))) sameTail))
        · exact .inr (by rw [← sameLine]; omega)
        · exact .inr (by rw [← sameTail]; omega)
        · exact .inr (by omega)
  termination_by structural rows
end

inductive DeepChartEdit (chart : Profile d) : Expr d → Expr d → Prop
  | synchronous : TypedEdit .synchronous chart first next → DeepChartEdit chart first next
  | prune {term : Expr d} (typed : SystemTyped term) (changed : term ≠ term.pruneDeep chart) :
      DeepChartEdit chart term (term.pruneDeep chart)

theorem DeepChartEdit.decreases {chart : Profile d} {first next : Expr d}
    (step : DeepChartEdit chart first next) : next.contextWeight < first.contextWeight := by
  cases step with
  | synchronous move => exact move.decreases
  | prune _ changed => exact ((_: Expr d).pruneDeep_weight chart).resolve_left changed

theorem deepChartEdit_wellFounded (chart : Profile d) :
    WellFounded (fun next first => DeepChartEdit chart first next) :=
  Subrelation.wf (fun move => move.decreases) (measure Expr.contextWeight).wf

theorem DeepChartEdit.equation {chart : Profile d} {first next : Expr d}
    (step : DeepChartEdit chart first next) : ContextualEquation chart first next := by
  cases step with
  | synchronous move => exact move.equation
  | prune typed _ =>
    exact .root (.extensional typed (typed.pruneDeep_typed chart) (typed.pruneDeep_equivalent chart))

abbrev DeepChartEditPath (chart : Profile d) := ReductionPath (DeepChartEdit chart)

theorem systemEquation_pruneDeep_iff (chart : Profile d) {left right : Expr d}
    (leftTyped : SystemTyped left) (rightTyped : SystemTyped right) :
    SystemEquation chart (left.pruneDeep chart) (right.pruneDeep chart) ↔
      SystemEquation chart left right := by
  have first : SystemEquation chart left (left.pruneDeep chart) :=
    .extensional leftTyped (leftTyped.pruneDeep_typed chart) (leftTyped.pruneDeep_equivalent chart)
  have next : SystemEquation chart right (right.pruneDeep chart) :=
    .extensional rightTyped (rightTyped.pruneDeep_typed chart) (rightTyped.pruneDeep_equivalent chart)
  exact ⟨fun same => first.trans (same.trans next.symm), fun same => first.symm.trans (same.trans next)⟩

/-- Exact face comparison using recursively pruned representatives.
    The judgment is the typed rooted equation on every refining profile. -/
def checkDeepFaceConversion (face : BoundSides.Dimension d) (left right : Expr d) : Bool :=
  (checkSystemTyped left && checkSystemTyped right) &&
    face.clauses.all (fun chart =>
      checkHeadConversionRaw chart (left.pruneDeep chart) (right.pruneDeep chart))

theorem checkDeepFaceConversion_iff (face : BoundSides.Dimension d) (left right : Expr d) :
    checkDeepFaceConversion face left right = true ↔ FaceSystemEquation face left right := by
  simp only [checkDeepFaceConversion, FaceSystemEquation, Bool.and_eq_true, List.all_eq_true,
    checkHeadConversionRaw_iff]
  constructor
  · rintro ⟨⟨leftTyped, rightTyped⟩, checks⟩
    refine ⟨leftTyped, rightTyped, ?_⟩
    rintro profile ⟨clause, member, covered⟩
    exact ((systemEquation_pruneDeep_iff clause leftTyped rightTyped).mp
      (checks clause member)).restrictChart covered
  · rintro ⟨leftTyped, rightTyped, same⟩
    refine ⟨⟨leftTyped, rightTyped⟩, ?_⟩
    intro clause member
    exact (systemEquation_pruneDeep_iff clause leftTyped rightTyped).mpr
      (same clause ⟨clause, member, coverRefl clause⟩)

theorem checkDeepFaceConversion_reindex {face : BoundSides.Dimension d} {left right : Expr d}
    (accepted : checkDeepFaceConversion face left right = true) (sub : CubeSub d e) :
    checkDeepFaceConversion (face.subst sub) (left.reindex sub) (right.reindex sub) = true :=
  (checkDeepFaceConversion_iff _ _ _).mpr (((checkDeepFaceConversion_iff _ _ _).mp accepted).reindex sub)

private theorem Rows.pruneDeep_withFaces_equal (chart : Profile d) {left right : Expr (d+1)}
    {before after : Rows d} (tails : before.pruneDeep chart = after.pruneDeep chart) (faces : List (Profile d))
    (lines : ∀ face ∈ faces, Consistent (signed (chart ++ face)) →
      left.pruneDeep (liftProfile (chart ++ face)) = right.pruneDeep (liftProfile (chart ++ face))) :
    (Rows.withFaces left before faces).pruneDeep chart =
      (Rows.withFaces right after faces).pruneDeep chart := by
  induction faces with
  | nil => exact tails
  | cons face rest ih =>
    have restEq := ih (fun p member => lines p (List.mem_cons_of_mem _ member))
    cases test : consistentB (signed (chart ++ face)) with
    | false => simpa only [Rows.withFaces, Rows.pruneDeep, test, Bool.false_eq_true, ite_false] using restEq
    | true =>
      have linesEq := lines face List.mem_cons_self ((consistentB_iff _).mp test)
      simp only [Rows.withFaces, Rows.pruneDeep, test, ite_true, restEq, linesEq]

private theorem Rows.pruneDeep_withFaces_disjoint (chart : Profile d) (line : Expr (d+1))
    (tail : Rows d) (faces : List (Profile d))
    (disjoint : ∀ face ∈ faces, ¬ Consistent (signed (chart ++ face))) :
    (Rows.withFaces line tail faces).pruneDeep chart = tail.pruneDeep chart := by
  induction faces with
  | nil => rfl
  | cons face rest ih =>
    have rejected : consistentB (signed (chart ++ face)) = false := by
      cases test : consistentB (signed (chart ++ face)) with
      | false => rfl
      | true => exact (disjoint face List.mem_cons_self ((consistentB_iff _).mp test)).elim
    simp only [Rows.withFaces, Rows.pruneDeep, rejected, Bool.false_eq_true, ite_false]
    exact ih (fun p member => disjoint p (List.mem_cons_of_mem _ member))

mutual
  /-- Pruning before reindexing can be erased literally once the result
      is pruned on a chart of the pullback. This holds at every nesting level. -/
  theorem Expr.pruneDeep_reindex_eq (term : Expr d) (sub : CubeSub d e) {source : Profile d} {target : Profile e}
      (forced : ChartImage sub source target) :
      ((term.pruneDeep source).reindex sub).pruneDeep target = (term.reindex sub).pruneDeep target :=
    match term with
    | .atom _ => rfl
    | .hcomp cap rows => by
      simp only [Expr.pruneDeep, Expr.reindex]
      rw [cap.pruneDeep_reindex_eq sub forced, rows.pruneDeep_reindex_eq sub forced]
  termination_by structural term

  theorem Rows.pruneDeep_reindex_eq (rows : Rows d) (sub : CubeSub d e) {source : Profile d} {target : Profile e}
      (forced : ChartImage sub source target) :
      ((rows.pruneDeep source).reindex sub).pruneDeep target = (rows.reindex sub).pruneDeep target :=
    match rows with
    | .empty => rfl
    | .cons face line rest => by
      have tails := rest.pruneDeep_reindex_eq sub forced
      cases test : consistentB (signed (source ++ face)) with
      | true =>
        simp only [Rows.pruneDeep, test, ite_true, Rows.reindex]
        apply Rows.pruneDeep_withFaces_equal target tails
        intro pulled member _
        exact line.pruneDeep_reindex_eq sub.lift
          (BoundSides.pullCube_lift_coverage sub (BoundSides.pullCube_append_coverage sub forced member))
      | false =>
        have impossible : ¬ Consistent (signed (source ++ face)) := by
          intro valid
          have contradiction := (consistentB_iff _).mpr valid
          rw [test] at contradiction
          cases contradiction
        simp only [Rows.pruneDeep, test, Bool.false_eq_true, ite_false, Rows.reindex]
        rw [tails]
        symm
        apply Rows.pruneDeep_withFaces_disjoint
        intro pulled member
        exact BoundSides.pullCube_inconsistent sub impossible (BoundSides.pullCube_append_coverage sub forced member)
  termination_by structural rows
end

mutual
  /-- A finer chart can discard every decision made at a coarser chart.
      This equality includes the pruned line at every retained guard. -/
  theorem Expr.pruneDeep_refine (term : Expr d) {source target : Profile d}
      (refines : Covers target source) :
      (term.pruneDeep source).pruneDeep target = term.pruneDeep target :=
    match term with
    | .atom _ => rfl
    | .hcomp cap rows => by
      simp only [Expr.pruneDeep, cap.pruneDeep_refine refines, rows.pruneDeep_refine refines]
  termination_by structural term

  theorem Rows.pruneDeep_refine (rows : Rows d) {source target : Profile d}
      (refines : Covers target source) :
      (rows.pruneDeep source).pruneDeep target = rows.pruneDeep target :=
    match rows with
    | .empty => rfl
    | .cons face line rest => by
      have tails := rest.pruneDeep_refine refines
      have scopes := refines.append (coverRefl face)
      cases coarse : consistentB (signed (source ++ face)) with
      | false =>
        have fine : consistentB (signed (target ++ face)) = false := by
          cases tested : consistentB (signed (target ++ face)) with
          | false => rfl
          | true =>
            have impossible := (consistentB_iff _).mpr (scopes.consistent ((consistentB_iff _).mp tested))
            rw [coarse] at impossible
            cases impossible
        simp only [Rows.pruneDeep, coarse, fine, Bool.false_eq_true, ite_false, tails]
      | true =>
        have lines := line.pruneDeep_refine scopes.lift
        cases fine : consistentB (signed (target ++ face)) <;>
          simp [Rows.pruneDeep, coarse, fine, tails, lines]
  termination_by structural rows
end

theorem Expr.pruneDeep_idempotent (term : Expr d) (chart : Profile d) :
    (term.pruneDeep chart).pruneDeep chart = term.pruneDeep chart :=
  term.pruneDeep_refine (coverRefl chart)

namespace DeepPruningExamples

private def ambient : Profile 1 := [(0, false)]
private def off : Profile 1 := [(0, true)]
private def point (d : Nat) : Expr d := .atom .base
private def active (d : Nat) : Expr d := .hcomp (point d) (.cons [] (point (d+1)) .empty)
private def delayed : Expr 2 := .hcomp (point 2) (.cons [(0, false)] (point 3) .empty)
private def free : Expr 1 := .hcomp (active 1) .empty
private def blocked : Expr 1 := .hcomp (active 1) (.cons off delayed .empty)
private def freeDone : Expr 1 := .hcomp (point 1) .empty
private def wrap (term : Expr 1) : Expr 1 := .hcomp term .empty
private def source : Expr 1 :=
  wrap (.hcomp free (.cons ambient (free.reindex CubeSub.weaken) (.cons ambient (blocked.reindex CubeSub.weaken) .empty)))

private theorem movesToFree : TypedEdit .synchronous ambient source (wrap free) :=
  (mem_typedEditCandidates_iff _ _ _ _).mp (by decide +kernel)

private theorem movesToBlocked : TypedEdit .synchronous ambient source (wrap blocked) :=
  (mem_typedEditCandidates_iff _ _ _ _).mp (by decide +kernel)

private theorem finishFree : TypedEdit .synchronous ambient (wrap free) (wrap freeDone) :=
  (mem_typedEditCandidates_iff _ _ _ _).mp (by decide +kernel)

private theorem pruneBlocked : DeepChartEdit ambient (wrap blocked) (wrap free) :=
  have result : (wrap blocked).pruneDeep ambient = wrap free := by decide +kernel
  result ▸ DeepChartEdit.prune movesToBlocked.2.2 (by rw [result]; decide)

private theorem blockedNormal : TypedEditNormal .synchronous ambient (wrap blocked) := by
  intro next move
  have found := (mem_typedEditCandidates_iff _ _ _ _).mpr move
  have noMoves : typedEditCandidates .synchronous ambient (wrap blocked) = [] := by decide +kernel
  rw [noMoves] at found
  exact nomatch found

private theorem freeDoneNormal : TypedEditNormal .synchronous ambient (wrap freeDone) := by
  intro next move
  have found := (mem_typedEditCandidates_iff _ _ _ _).mpr move
  have noMoves : typedEditCandidates .synchronous ambient (wrap freeDone) = [] := by decide +kernel
  rw [noMoves] at found
  exact nomatch found

private theorem oldNormalsDiffer : ¬ SystemEq ambient (wrap freeDone) (wrap blocked) := by
  intro same
  have test := (checkSystemEq_iff _ _ _).mpr same
  have rejected : checkSystemEq ambient (wrap freeDone) (wrap blocked) = false := by decide +kernel
  rw [rejected] at test
  cases test

/-- The exposed peak remains divergent under a dormant enclosing box
    and root pruning cannot touch the blocked result. Recursive pruning
    gives both paths the same literal result. -/
theorem nested_frozen_peak_joins :
    ∃ (chart : Profile 1) (source left right : Expr 1),
      TypedEditPath .synchronous chart source left ∧ TypedEditPath .synchronous chart source right ∧
      TypedEditNormal .synchronous chart left ∧ TypedEditNormal .synchronous chart right ∧
      ¬ SystemEq chart left right ∧ right.pruneAt chart = right ∧ DeepChartEditPath chart right left :=
  ⟨ambient, source, wrap freeDone, wrap blocked, .more movesToFree (.single finishFree), .single movesToBlocked,
    freeDoneNormal, blockedNormal, oldNormalsDiffer, rfl, .more pruneBlocked (.single (.synchronous finishFree))⟩

#guard !(checkSynchronousAgreement ambient source)
#guard (wrap blocked).pruneAt ambient == wrap blocked
#guard (wrap blocked).pruneDeep ambient == wrap free
#guard checkSynchronousAgreement ambient ((wrap blocked).pruneDeep ambient)
#guard checkSystemTyped (source.pruneDeep ambient)

end DeepPruningExamples

end NatCubical.DependentVectors.RecursiveCircle
