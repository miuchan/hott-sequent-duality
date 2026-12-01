import CubicalSignatureBrownDiagramMatching

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownWellFoundedMatching

open BoundSides (CubeSub)
open BrownDenominators

universe m

/-- Occurrences in a small inverse diagram are kept separate from the
sorts they represent. Proper arrows admit well-founded recursion. Composition
records the triangle equation in the actual structural sort category. -/
structure Shape (J : SortCategory.{m,m}) where
  Node : Type m
  sort : Node → J.Obj
  Edge : Node → Node → Type m
  arrow : ∀ {a b}, Edge a b → J.Hom (sort a) (sort b)
  compose : ∀ {a b c}, Edge a b → Edge b c → Edge a c
  arrow_compose : ∀ {a b c} (first : Edge a b) (next : Edge b c),
    arrow (compose first next) = J.thenDo (arrow first) (arrow next)
  founded : WellFounded (fun earlier later => Nonempty (Edge later earlier))

def Shape.Before {J : SortCategory.{m,m}} (shape : Shape J) (earlier later : shape.Node) : Prop :=
  Nonempty (shape.Edge later earlier)

variable {J : SortCategory.{m,m}} (shape : Shape J) (X : Diagram.{m,m,m} J)

private abbrev atSort (a : shape.Node) := X.carrier (shape.sort a)

private abbrev edgeMap {a b : shape.Node} (edge : shape.Edge a b) := X.arrow (shape.arrow edge)

def LimitCube (d : Nat) :=
  { values : ∀ a, (atSort shape X a).At d //
    ∀ {a b} (edge : shape.Edge a b), (edgeMap shape X edge).apply (values a) = values b }

def limit : Presheaf.{m} where
  At := LimitCube shape X
  restrict value sub := ⟨fun a => (atSort shape X a).restrict (value.val a) sub, fun edge =>
    ((edgeMap shape X edge).natural _ sub).symm.trans
      (congrArg (fun point => (atSort shape X _).restrict point sub) (value.property edge))⟩
  identity value := Subtype.ext (funext fun a => (atSort shape X a).identity (value.val a))
  compose value first next := Subtype.ext (funext fun a => (atSort shape X a).compose (value.val a) first next)
  congruent := by
    intro d e value first next same
    exact Subtype.ext (funext fun a => (atSort shape X a).congruent (value.val a) same)

def coordinate (a : shape.Node) : Map (limit shape X) (atSort shape X a) :=
  ⟨fun value => value.val a, fun _ _ => rfl⟩

/-- An entry is indexed by a proper arrow out of the distinguished node.
An equation is imposed for each further structural projection. -/
def MatchingCube (a : shape.Node) (d : Nat) :=
  { values : ∀ {b}, shape.Edge a b → (atSort shape X b).At d //
    ∀ {b c} (edge : shape.Edge a b) (further : shape.Edge b c),
      (edgeMap shape X further).apply (values edge) = values (shape.compose edge further) }

def matching (a : shape.Node) : Presheaf.{m} where
  At := MatchingCube shape X a
  restrict value sub := ⟨fun edge => (atSort shape X _).restrict (value.val edge) sub, fun edge further =>
    ((edgeMap shape X further).natural _ sub).symm.trans
      (congrArg (fun point => (atSort shape X _).restrict point sub) (value.property edge further))⟩
  identity value := Subtype.ext (funext fun _ => funext fun edge => (atSort shape X _).identity (value.val edge))
  compose value first next := Subtype.ext
    (funext fun _ => funext fun edge => (atSort shape X _).compose (value.val edge) first next)
  congruent := by
    intro d e value first next same
    exact Subtype.ext (funext fun _ => funext fun edge => (atSort shape X _).congruent (value.val edge) same)

def matchingCone (a : shape.Node) : Map (atSort shape X a) (matching shape X a) where
  apply point := ⟨fun edge => (edgeMap shape X edge).apply point, fun edge further => by
    change (edgeMap shape X further).apply ((edgeMap shape X edge).apply point) = (edgeMap shape X (shape.compose edge further)).apply point
    unfold edgeMap
    rw [shape.arrow_compose]
    exact X.compose (shape.arrow edge) (shape.arrow further) point⟩
  natural point sub := Subtype.ext (funext fun _ => funext fun edge => (edgeMap shape X edge).natural point sub)

variable {X} {Y : Diagram.{m,m,m} J} (f : DiagramMap X Y)

private abbrev fac (a : shape.Node) := f.component (shape.sort a)

def limitMap : Map (limit shape X) (limit shape Y) where
  apply value := ⟨fun a => (fac shape f a).apply (value.val a), fun edge =>
    (f.commutes (shape.arrow edge) _).trans (congrArg (fac shape f _).apply (value.property edge))⟩
  natural value sub := Subtype.ext (funext fun a => (fac shape f a).natural (value.val a) sub)

def matchingMap (a : shape.Node) : Map (matching shape X a) (matching shape Y a) where
  apply value := ⟨fun edge => (fac shape f _).apply (value.val edge), fun edge further =>
    (f.commutes (shape.arrow further) _).trans
      (congrArg (fac shape f _).apply (value.property edge further))⟩
  natural value sub := Subtype.ext (funext fun _ => funext fun edge => (fac shape f _).natural (value.val edge) sub)

/-- The relative matching object is a literal pullback into the
compatible matching limit. -/
def relativeMatching (a : shape.Node) :
    Map (atSort shape X a) ((matchingMap shape f a).pullback (matchingCone shape Y a)) where
  apply point := ⟨((fac shape f a).apply point, (matchingCone shape X a).apply point), Subtype.ext
    (funext fun _ => funext fun edge => (f.commutes (shape.arrow edge) point).symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((fac shape f a).natural point sub)
    ((matchingCone shape X a).natural point sub))

section Filling

variable {cof : Cofibrations} {d : Nat}

structure Problem (d : Nat) where
  extent : Extent d
  allowed : cof.allows extent
  base : (limit shape Y).At d
  boundary : Partial (limit shape X) extent
  over : CubeLifting.OnCube (limitMap shape f) base boundary

variable {shape f} (p : Problem (cof := cof) shape f d)

/-- Data for a single coordinate of a fill, including its prescribed faces. -/
structure Point (a : shape.Node) where
  value : (atSort shape X a).At d
  over : (fac shape f a).apply value = p.base.val a
  agrees : ∀ {e} (sub : CubeSub d e) (active : p.extent.holds sub),
    (atSort shape X a).restrict value sub = (p.boundary.value sub active).val a

private structure Past (p : Problem (cof := cof) shape f d) (a : shape.Node) where
  point : ∀ b, shape.Before b a → Point p b
  compatible : ∀ {b c} (edge : shape.Edge a b) (next : shape.Edge b c),
    (edgeMap shape X next).apply (point b ⟨edge⟩).value =
      (point c ⟨shape.compose edge next⟩).value

private theorem Past.ext {p : Problem (cof := cof) shape f d} {a : shape.Node} {first next : Past p a}
    (same : ∀ b before, first.point b before = next.point b before) : first = next := by
  cases first with
  | mk first firstProof =>
    cases next with
    | mk next nextProof =>
      have points : first = next := funext fun b => funext (same b)
      cases points
      rfl

variable {p} {a : shape.Node} (past : Past p a)

private def Past.lower : (matching shape X a).At d where
  val edge := (past.point _ ⟨edge⟩).value
  property := past.compatible

private def Past.target : ((matchingMap shape f a).pullback (matchingCone shape Y a)).At d where
  val := (p.base.val a, past.lower)
  property := Subtype.ext (funext fun _ => funext fun edge =>
    (past.point _ ⟨edge⟩).over.trans (p.base.property edge).symm)

private def Problem.wall (p : Problem (cof := cof) shape f d) (a : shape.Node) :
    Partial (atSort shape X a) p.extent :=
  CubeLifting.mapPartial (coordinate shape X a) p.boundary

private theorem Past.wallOver :
    CubeLifting.OnCube (relativeMatching shape f a) past.target (p.wall a) := by
  intro e sub active
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun value : (limit shape Y).At e => value.val a) (p.over sub active)
  · apply Subtype.ext
    funext b edge
    change (edgeMap shape X edge).apply ((p.boundary.value sub active).val a) =
      (atSort shape X b).restrict (past.point b ⟨edge⟩).value sub
    exact ((p.boundary.value sub active).property edge).trans ((past.point b ⟨edge⟩).agrees sub active).symm

variable (lifts : ∀ a, UniformFillers (over := relativeMatching shape f a) cof)

private def Past.lift : CubeLifting.Fill (relativeMatching shape f a) past.target (p.wall a) :=
  (lifts a).lifts p.extent p.allowed past.target (p.wall a) past.wallOver

private def Past.added : Point p a :=
  ⟨(past.lift lifts).value, congrArg (fun value => value.val.1) (past.lift lifts).over, (past.lift lifts).agrees⟩

private theorem Past.added_edge {b : shape.Node} (edge : shape.Edge a b) :
    (edgeMap shape X edge).apply (past.added lifts).value = (past.point b ⟨edge⟩).value :=
  congrArg (fun value => value.val.2.val edge) (past.lift lifts).over

private abbrev Prior (p : Problem (cof := cof) shape f d) (a : shape.Node) :=
  ∀ b, shape.Before b a → Option (Point p b)

private def Fits (prior : Prior p a) (past : Past p a) : Prop :=
  ∀ b before, prior b before = some (past.point b before)

variable (p) in
/-- This preliminary recursion returns a value once the earlier
checked outputs form an actual compatible matching cube. -/
private noncomputable def step (a : shape.Node) (prior : Prior p a) : Option (Point p a) := by
  classical
  exact if ready : ∃ input : Past p a, Fits prior input then some ((Classical.choose ready).added lifts) else none

variable (p) in
private noncomputable def build (a : shape.Node) : Option (Point p a) :=
  shape.founded.fix (step p lifts) a

variable (p) in
private theorem build_eq (a : shape.Node) :
    build p lifts a = step p lifts a (fun b _ => build p lifts b) :=
  WellFounded.fix_eq shape.founded _ a

private theorem build_matches (past : Past p a) (fits : Fits (fun b _ => build p lifts b) past) :
    build p lifts a = some (past.added lifts) := by
  classical
  have ready : ∃ input : Past p a, Fits (fun b _ => build p lifts b) input := ⟨past, fits⟩
  have same : Classical.choose ready = past := Past.ext fun b before =>
    Option.some.inj (((Classical.choose_spec ready) b before).symm.trans (fits b before))
  rw [build_eq p lifts a]
  unfold step
  rw [dite_eq_left ready, same]

private theorem build_projects {a b : shape.Node} {out : Point p a}
    (solved : build p lifts a = some out) (edge : shape.Edge a b) :
    ∃ lower : Point p b, build p lifts b = some lower ∧
      (edgeMap shape X edge).apply out.value = lower.value := by
  classical
  rw [build_eq p lifts a] at solved
  unfold step at solved
  split at solved
  · rename_i ready
    have same := Option.some.inj solved
    exact ⟨(Classical.choose ready).point b ⟨edge⟩, (Classical.choose_spec ready) b ⟨edge⟩,
      same ▸ (Classical.choose ready).added_edge lifts edge⟩
  · contradiction

variable (p) in
/-- Induction shows that each step is ready. Compatibility of its
inputs follows from the exact projections of the earlier fills. -/
private theorem build_total (a : shape.Node) : ∃ point, build p lifts a = some point := by
  induction a using shape.founded.induction with
  | h a earlier =>
    let point (b : shape.Node) (before : shape.Before b a) := Classical.choose (earlier b before)
    have reads (b : shape.Node) (before : shape.Before b a) : build p lifts b = some (point b before) :=
      Classical.choose_spec (earlier b before)
    let past : Past p a := ⟨point, fun {b c} edge next => by
      obtain ⟨lower, found, projects⟩ := build_projects lifts (reads b ⟨edge⟩) next
      have same := Option.some.inj (found.symm.trans (reads c ⟨shape.compose edge next⟩))
      exact projects.trans (congrArg Point.value same)⟩
    exact ⟨past.added lifts, build_matches lifts past reads⟩

variable (p) in
private noncomputable def chosen (a : shape.Node) : Point p a :=
  Classical.choose (build_total p lifts a)

variable (p) in
private theorem chosen_eq (a : shape.Node) : build p lifts a = some (chosen p lifts a) :=
  Classical.choose_spec (build_total p lifts a)

variable (p) in
private theorem chosen_projects {a b : shape.Node} (edge : shape.Edge a b) :
    (edgeMap shape X edge).apply (chosen p lifts a).value = (chosen p lifts b).value := by
  obtain ⟨lower, found, equation⟩ := build_projects lifts (chosen_eq p lifts a) edge
  exact equation.trans (congrArg Point.value (Option.some.inj (found.symm.trans (chosen_eq p lifts b))))

variable (p) in
private noncomputable def chosenPast (a : shape.Node) : Past p a where
  point b _ := chosen p lifts b
  compatible _edge next := chosen_projects p lifts next

variable (p) in
private theorem chosen_step (a : shape.Node) : chosen p lifts a = (chosenPast p lifts a).added lifts :=
  Option.some.inj ((chosen_eq p lifts a).symm.trans
    (build_matches lifts (chosenPast p lifts a) (fun b _ => chosen_eq p lifts b)))

variable (p) in
/-- The value contains the exact compatibility for every structural
arrow and all of the original boundary agreements. -/
noncomputable def limitFill : CubeLifting.Fill (limitMap shape f) p.base p.boundary :=
  ⟨⟨fun a => (chosen p lifts a).value, fun edge => chosen_projects p lifts edge⟩,
    Subtype.ext (funext fun a => (chosen p lifts a).over),
    fun sub active => Subtype.ext (funext fun a => (chosen p lifts a).agrees sub active)⟩

private def Problem.pull (p : Problem (cof := cof) shape f d) {e : Nat} (move : CubeSub d e) :
    Problem (cof := cof) shape f e where
  extent := p.extent.pull move
  allowed := cof.pull p.allowed move
  base := (limit shape Y).restrict p.base move
  boundary := p.boundary.pull move
  over next active := (p.over (move.thenDo next) active).trans ((limit shape Y).compose p.base move next).symm

private theorem fill_congr {A B : Presheaf.{m}} {over : Map A B}
    (uniform : UniformFillers (over := over) cof) {e : Nat} {extent : Extent e}
    {first next : B.At e} {old new : Partial A extent}
    (baseEq : first = next) (wallEq : old = new) (allowed : cof.allows extent)
    (firstOver : CubeLifting.OnCube over first old) (nextOver : CubeLifting.OnCube over next new) :
    (uniform.lifts extent allowed first old firstOver).value = (uniform.lifts extent allowed next new nextOver).value := by
  cases baseEq
  cases wallEq
  rfl

private theorem Past.added_natural
    {p : Problem (cof := cof) shape f d} {e : Nat} (move : CubeSub d e)
    {a : shape.Node} (prior : Past p a) (newPrior : Past (p.pull move) a)
    (lifts : ∀ a, UniformFillers (over := relativeMatching shape f a) cof)
    (priorNatural : ∀ (b : shape.Node) (earlier : shape.Before b a),
      (atSort shape X b).restrict (prior.point b earlier).value move = (newPrior.point b earlier).value) :
    (atSort shape X a).restrict (prior.added lifts).value move = (newPrior.added lifts).value := by
  let target := prior.target
  let nextTarget := newPrior.target
  let wall := p.wall a
  let nextWall := (p.pull move).wall a
  let R := (matchingMap shape f a).pullback (matchingCone shape Y a)
  have targetEq : R.restrict target move = nextTarget :=
    Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun _ => funext fun edge => priorNatural _ ⟨edge⟩)))
  have wallEq : wall.pull move = nextWall :=
    eq_of_heq (Partial.values_heq rfl fun _ _ _ => rfl)
  have restrictedOver : CubeLifting.OnCube (relativeMatching shape f a) (R.restrict target move) (wall.pull move) :=
    fun next active => (prior.wallOver (move.thenDo next) active).trans (R.compose target move next).symm
  exact ((lifts a).natural p.allowed target wall prior.wallOver move restrictedOver).trans
    (fill_congr (lifts a) targetEq wallEq _ restrictedOver newPrior.wallOver)

private theorem chosen_natural (p : Problem (cof := cof) shape f d)
    (lifts : ∀ a, UniformFillers (over := relativeMatching shape f a) cof)
    {e : Nat} (move : CubeSub d e) (a : shape.Node) :
    (atSort shape X a).restrict (chosen p lifts a).value move = (chosen (p.pull move) lifts a).value := by
  induction a using shape.founded.induction with
  | h a earlier =>
    rw [chosen_step p lifts a, chosen_step (p.pull move) lifts a]
    exact Past.added_natural move (chosenPast p lifts a) (chosenPast (p.pull move) lifts a) lifts earlier

/-- Uniform lifting on actual relative matching maps glues to uniform
lifting over the entire compatible inverse limit. -/
noncomputable def limitUniform (lifts : ∀ a, UniformFillers (over := relativeMatching shape f a) cof) :
    UniformFillers (over := limitMap shape f) cof where
  lifts extent allowed base boundary over := limitFill ⟨extent, allowed, base, boundary, over⟩ lifts
  natural extentAllowed base boundary over move _restricted := by
    let problem : Problem (cof := cof) shape f _ := ⟨_, extentAllowed, base, boundary, over⟩
    change (limit shape X).restrict (limitFill problem lifts).value move =
      (limitFill (problem.pull move) lifts).value
    exact Subtype.ext (funext fun a => chosen_natural problem lifts move a)

end Filling

section Rooted

/-- A rooted chart uses actual structural arrows from a fixed sort,
including an identity at the chosen root and commuting triangles. -/
structure Root (shape : Shape J) where
  node : shape.Node
  projection : ∀ a, J.Hom (shape.sort node) (shape.sort a)
  root : projection node = J.id (shape.sort node)
  commutes : ∀ {a b} (edge : shape.Edge a b),
    J.thenDo (projection a) (shape.arrow edge) = projection b

namespace Root

variable {shape} (root : Root shape)

/-- A cube at the root supplies every projection in its checked chart. -/
def cone (X : Diagram.{m,m,m} J) : Map (atSort shape X root.node) (limit shape X) where
  apply point := ⟨fun a => (X.arrow (root.projection a)).apply point, fun edge =>
    (X.compose (root.projection _) (shape.arrow edge) point).trans
      (congrArg (fun arrow => (X.arrow arrow).apply point) (root.commutes edge))⟩
  natural point move := Subtype.ext (funext fun a => (X.arrow (root.projection a)).natural point move)

theorem cone_coordinate (X : Diagram.{m,m,m} J) {d : Nat} (point : (atSort shape X root.node).At d) :
    (coordinate shape X root.node).apply ((root.cone X).apply point) = point := by
  change (X.arrow (root.projection root.node)).apply point = point
  rw [root.root]
  exact X.identity point

/-- The actual total map at the root is a retract in the category of
arrows of the compatible limit map. This transfers uniform lifts
without changing any chosen structural projection. -/
noncomputable def rootUniform {cof : Cofibrations} (lifts : ∀ a, UniformFillers (over := relativeMatching shape f a) cof) :
    UniformFillers (over := fac shape f root.node) cof :=
  UniformFillers.retract
    ⟨root.cone X, coordinate shape X root.node, root.cone Y, coordinate shape Y root.node,
      fun point => Subtype.ext (funext fun a => (f.commutes (root.projection a) point).symm),
      fun _ => rfl, root.cone_coordinate X, root.cone_coordinate Y⟩
    (limitUniform lifts)

end Root

structure RootedChart (J : SortCategory.{m,m}) (result : J.Obj) where
  shape : Shape J
  root : Root shape
  result_eq : shape.sort root.node = result

variable {cof : Cofibrations}
  (charts : ∀ result, RootedChart J result)
  (matched : ∀ result (node : (charts result).shape.Node),
    UniformFillers (over := relativeMatching (charts result).shape f node) cof)

/-- The supplied compatible matching diagrams recover uniform
denominators at all sorts of the actual strict carrier map. -/
noncomputable def chartsUniformLeg : UniformLeg f cof :=
  fun result => (charts result).result_eq ▸ (charts result).root.rootUniform f (matched result)

noncomputable def chartsLeftLeg : LeftLeg cof f := fun result => (chartsUniformLeg f charts matched result).lifts

end Rooted

section RankedComparison

def Shape.ofRanked (ranked : BrownDiagramMatching.Shape J) : Shape J where
  Node := ranked.Node
  sort := ranked.sort
  Edge := ranked.Edge
  arrow := ranked.arrow
  compose := ranked.compose
  arrow_compose := ranked.arrow_compose
  founded := Subrelation.wf (fun ⟨edge⟩ => ranked.descends edge) (measure ranked.rank).wf

/-- The general construction uses exactly the same presheaf of
compatible cubes on the original ranked diagrams. -/
theorem ranked_limit (ranked : BrownDiagramMatching.Shape J) :
    limit (Shape.ofRanked ranked) X = BrownDiagramMatching.limit ranked X :=
  rfl

theorem ranked_matching (ranked : BrownDiagramMatching.Shape J) (a : ranked.Node) :
    matching (Shape.ofRanked ranked) X a = BrownDiagramMatching.matching ranked X a :=
  rfl

theorem ranked_relativeMatching (ranked : BrownDiagramMatching.Shape J) (a : ranked.Node) :
    relativeMatching (Shape.ofRanked ranked) f a = BrownDiagramMatching.relativeMatching ranked f a :=
  rfl

end RankedComparison

section IdentityExample

variable {cof : Cofibrations}

/-- The relative matching arrow of an identity is split by its
first projection, including the literal matching-coordinate equation. -/
def identityMatchingLifts (a : shape.Node) :
    UniformFillers (over := relativeMatching shape (CoverModels.identity X) a) cof := by
  let indices := matchingMap shape (CoverModels.identity X) a
  let cone := matchingCone shape X a
  let over := relativeMatching shape (CoverModels.identity X) a
  let back := indices.pullbackProjection cone
  let target := indices.pullback cone
  exact UniformFillers.retract
    ⟨over, back, Map.identityMap target, Map.identityMap target,
      fun _ => rfl, fun value => Subtype.ext (Prod.ext rfl value.property.symm),
      fun _ => rfl, fun _ => rfl⟩
    (UniformFillers.identity target cof)

end IdentityExample

namespace UnboundedHeight

private def Earlier : Option Nat → Option Nat → Prop
  | some below, some above => below < above
  | some _, none => True
  | none, _ => False

private theorem earlier_trans {base middle top : Option Nat}
    (lower : Earlier base middle) (upper : Earlier middle top) : Earlier base top := by
  cases base with
  | none => exact (show False from lower).elim
  | some base =>
    cases middle with
    | none => exact (show False from upper).elim
    | some middle =>
      cases top with
      | none => trivial
      | some top => exact Nat.lt_trans lower upper

private theorem finite_accessible (n : Nat) : Acc Earlier (some n) :=
  .intro _ fun
    | some earlier, _below => finite_accessible earlier
    | none, below => (show False from below).elim
termination_by n
decreasing_by exact _below

private theorem earlier_founded : WellFounded Earlier :=
  ⟨fun a => match a with
    | some n => finite_accessible n
    | none => .intro _ fun
      | some n, _ => finite_accessible n
      | none, impossible => (show False from impossible).elim⟩

/-- The extra top node has predecessor chains of every finite length.
All arrows can be interpreted at any one actual structural sort. -/
def unboundedShape {J : SortCategory.{0,0}} (sort : J.Obj) : Shape J where
  Node := Option Nat
  sort := fun _ => sort
  Edge := fun a b => { _token : Unit // Earlier b a }
  arrow _ := J.id sort
  compose first next := ⟨(), earlier_trans next.property first.property⟩
  arrow_compose _ _ := (J.id_then (J.id sort)).symm
  founded := Subrelation.wf (fun ⟨edge⟩ => edge.property) earlier_founded

theorem no_natural_rank {J : SortCategory.{0,0}} (sort : J.Obj)
    (rank : (unboundedShape sort).Node → Nat)
    (dec : ∀ {a b} (_edge : (unboundedShape sort).Edge a b), rank b < rank a) : False := by
  have grows : ∀ n : Nat, n ≤ rank (some n) := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n step =>
      have strict := dec (a := some (n+1)) (b := some n) ⟨(), Nat.lt_succ_self n⟩
      exact Nat.lt_of_le_of_lt step strict
  have capped := dec (a := none) (b := some (rank none)) ⟨(), True.intro⟩
  exact (Nat.not_lt_of_le (grows (rank none))) capped

/-- The confirmed unbounded shape can be supplied with actual matching
operations and passed to the general limit filler. -/
noncomputable def identityLimit {J : SortCategory.{0,0}} (sort : J.Obj) (diagram : Diagram.{0,0,0} J) :
    UniformFillers (over := limitMap (unboundedShape sort) (CoverModels.identity diagram)) Cofibrations.original :=
  limitUniform (identityMatchingLifts (unboundedShape sort))

end UnboundedHeight

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownWellFoundedMatching
