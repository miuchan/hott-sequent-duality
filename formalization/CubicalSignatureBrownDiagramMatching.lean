import CubicalSignatureBrownMultiMatching

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDiagramMatching

open BoundSides (CubeSub)
open BrownDenominators

universe m

/-- Occurrences in a small inverse diagram are kept separate from the
sorts they represent. Every proper arrow lowers the rank. Composition
records the triangle equation in the actual structural sort category. -/
structure Shape (J : SortCategory.{m,m}) where
  Node : Type m
  sort : Node → J.Obj
  rank : Node → Nat
  Edge : Node → Node → Type m
  arrow : ∀ {a b}, Edge a b → J.Hom (sort a) (sort b)
  compose : ∀ {a b c}, Edge a b → Edge b c → Edge a c
  arrow_compose : ∀ {a b c} (first : Edge a b) (next : Edge b c),
    arrow (compose first next) = J.thenDo (arrow first) (arrow next)
  descends : ∀ {a b}, Edge a b → rank b < rank a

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

structure Prefix (n : Nat) where
  point : ∀ a, shape.rank a < n → Point p a
  compatible : ∀ {a b} (edge : shape.Edge a b) (atA : shape.rank a < n) (atB : shape.rank b < n),
    (edgeMap shape X edge).apply (point a atA).value = (point b atB).value

variable {p} {n : Nat} (lowerLevels : Prefix p n) {a : shape.Node} (ready : shape.rank a ≤ n)

private def Prefix.lower : (matching shape X a).At d where
  val edge := (lowerLevels.point _ (Nat.lt_of_lt_of_le (shape.descends edge) ready)).value
  property _edge further := lowerLevels.compatible further _ _

private def Prefix.target : ((matchingMap shape f a).pullback (matchingCone shape Y a)).At d where
  val := (p.base.val a, lowerLevels.lower ready)
  property := Subtype.ext (funext fun _ => funext fun edge =>
    (lowerLevels.point _ (Nat.lt_of_lt_of_le (shape.descends edge) ready)).over.trans (p.base.property edge).symm)

private def Problem.wall (p : Problem (cof := cof) shape f d) (a : shape.Node) :
    Partial (atSort shape X a) p.extent :=
  CubeLifting.mapPartial (coordinate shape X a) p.boundary

private theorem Prefix.wallOver :
    CubeLifting.OnCube (relativeMatching shape f a) (lowerLevels.target ready) (p.wall a) := by
  intro e sub active
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun value : (limit shape Y).At e => value.val a) (p.over sub active)
  · apply Subtype.ext
    funext b edge
    change (edgeMap shape X edge).apply ((p.boundary.value sub active).val a) =
      (atSort shape X b).restrict (lowerLevels.point b (Nat.lt_of_lt_of_le (shape.descends edge) ready)).value sub
    exact ((p.boundary.value sub active).property edge).trans
      ((lowerLevels.point b (Nat.lt_of_lt_of_le (shape.descends edge) ready)).agrees sub active).symm

variable (lifts : ∀ a, UniformFillers (over := relativeMatching shape f a) cof)

private def Prefix.lift : CubeLifting.Fill (relativeMatching shape f a) (lowerLevels.target ready) (p.wall a) :=
  (lifts a).lifts p.extent p.allowed (lowerLevels.target ready) (p.wall a) (lowerLevels.wallOver ready)

private def Prefix.added : Point p a :=
  ⟨(lowerLevels.lift ready lifts).value, congrArg (fun value => value.val.1) (lowerLevels.lift ready lifts).over,
    (lowerLevels.lift ready lifts).agrees⟩

private theorem Prefix.added_edge {b : shape.Node} (edge : shape.Edge a b) :
    (edgeMap shape X edge).apply (lowerLevels.added ready lifts).value =
      (lowerLevels.point b (Nat.lt_of_lt_of_le (shape.descends edge) ready)).value :=
  congrArg (fun value => value.val.2.val edge) (lowerLevels.lift ready lifts).over

private def Prefix.nextPoint (a : shape.Node) (atA : shape.rank a < n+1) : Point p a :=
  if old : shape.rank a < n then lowerLevels.point a old
  else lowerLevels.added (Nat.lt_succ_iff.mp atA) lifts

private theorem Prefix.next_old (a : shape.Node) (old : shape.rank a < n) (atA : shape.rank a < n+1) :
    lowerLevels.nextPoint lifts a atA = lowerLevels.point a old := dite_eq_left old

private theorem Prefix.next_new (a : shape.Node) (new : ¬ shape.rank a < n) (atA : shape.rank a < n+1) :
    lowerLevels.nextPoint lifts a atA = lowerLevels.added (Nat.lt_succ_iff.mp atA) lifts := dite_eq_right new

private def Prefix.extend : Prefix p (n+1) where
  point := lowerLevels.nextPoint lifts
  compatible := by
    intro a b edge atA atB
    have earlier : shape.rank b < n := Nat.lt_of_lt_of_le (shape.descends edge) (Nat.lt_succ_iff.mp atA)
    rw [lowerLevels.next_old lifts b earlier atB]
    by_cases old : shape.rank a < n
    · rw [lowerLevels.next_old lifts a old atA]
      exact lowerLevels.compatible edge old earlier
    · rw [lowerLevels.next_new lifts a old atA]
      exact lowerLevels.added_edge (Nat.lt_succ_iff.mp atA) lifts edge

def Prefix.build (p : Problem (cof := cof) shape f d)
    (lifts : ∀ a, UniformFillers (over := relativeMatching shape f a) cof) :
    (n : Nat) → Prefix p n
  | 0 => ⟨fun _ impossible => (Nat.not_lt_zero _ impossible).elim,
      fun _ impossible _ => (Nat.not_lt_zero _ impossible).elim⟩
  | n+1 => (Prefix.build p lifts n).extend lifts

private theorem Prefix.keeps (p : Problem (cof := cof) shape f d)
    (lifts : ∀ a, UniformFillers (over := relativeMatching shape f a) cof) (a : shape.Node)
    {first next : Nat} (earlier : first ≤ next) (inFirst : shape.rank a < first) :
    (Prefix.build p lifts next).point a (Nat.lt_of_lt_of_le inFirst earlier) =
      (Prefix.build p lifts first).point a inFirst := by
  induction earlier with
  | refl => rfl
  | @step n before recursive =>
    exact ((Prefix.build p lifts n).next_old lifts a (Nat.lt_of_lt_of_le inFirst before) (Nat.lt_of_lt_of_le inFirst (Nat.le.step before))).trans recursive

private def chosen (p : Problem (cof := cof) shape f d)
    (lifts : ∀ a, UniformFillers (over := relativeMatching shape f a) cof) (a : shape.Node) : Point p a :=
  (Prefix.build p lifts (shape.rank a+1)).point a (Nat.lt_succ_self _)

/-- The assembled point has all the literal edge equations of the
limit, including equations involving identified composites. -/
def limitFill (p : Problem (cof := cof) shape f d)
    (lifts : ∀ a, UniformFillers (over := relativeMatching shape f a) cof) :
    CubeLifting.Fill (limitMap shape f) p.base p.boundary := by
  let value : (limit shape X).At d :=
    ⟨fun a => (chosen p lifts a).value, fun {a b} edge => by
      let upto := Prefix.build p lifts (shape.rank a+1)
      let earlier := Nat.lt_of_lt_of_le (shape.descends edge) (Nat.le_succ (shape.rank a))
      exact (upto.compatible edge (Nat.lt_succ_self _) earlier).trans
        (congrArg Point.value (Prefix.keeps p lifts b (Nat.succ_le_succ (Nat.le_of_lt (shape.descends edge))) (Nat.lt_succ_self _)))⟩
  exact ⟨value, Subtype.ext (funext fun a => (chosen p lifts a).over),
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

private theorem Prefix.added_natural
    {p : Problem (cof := cof) shape f d} {e n : Nat} (move : CubeSub d e)
    (prior : Prefix p n) (newPrior : Prefix (p.pull move) n)
    (lifts : ∀ a, UniformFillers (over := relativeMatching shape f a) cof)
    (priorNatural : ∀ (b : shape.Node) (earlier : shape.rank b < n),
      (atSort shape X b).restrict (prior.point b earlier).value move = (newPrior.point b earlier).value)
    (a : shape.Node) (ready : shape.rank a ≤ n) :
    (atSort shape X a).restrict (prior.added ready lifts).value move = (newPrior.added ready lifts).value := by
  let target := prior.target (a := a) ready
  let nextTarget := newPrior.target (a := a) ready
  let wall := p.wall a
  let nextWall := (p.pull move).wall a
  let R := (matchingMap shape f a).pullback (matchingCone shape Y a)
  have targetEq : R.restrict target move = nextTarget :=
    Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun _ => funext fun edge =>
      priorNatural _ (Nat.lt_of_lt_of_le (shape.descends edge) ready))))
  have wallEq : wall.pull move = nextWall :=
    eq_of_heq (Partial.values_heq rfl fun _ _ _ => rfl)
  have restrictedOver : CubeLifting.OnCube (relativeMatching shape f a) (R.restrict target move) (wall.pull move) :=
    fun next active => ((prior.wallOver ready) (move.thenDo next) active).trans (R.compose target move next).symm
  exact ((lifts a).natural p.allowed target wall (prior.wallOver ready) move restrictedOver).trans
    (fill_congr (lifts a) targetEq wallEq _ restrictedOver (newPrior.wallOver ready))

private theorem Prefix.build_natural (p : Problem (cof := cof) shape f d)
    (lifts : ∀ a, UniformFillers (over := relativeMatching shape f a) cof)
    {e : Nat} (move : CubeSub d e) (n : Nat) (a : shape.Node) (earlier : shape.rank a < n) :
    (atSort shape X a).restrict ((Prefix.build p lifts n).point a earlier).value move =
      ((Prefix.build (p.pull move) lifts n).point a earlier).value := by
  induction n generalizing a with
  | zero => exact (Nat.not_lt_zero _ earlier).elim
  | succ n recursive =>
    let old := Prefix.build p lifts n
    let new := Prefix.build (p.pull move) lifts n
    change (atSort shape X a).restrict (old.nextPoint lifts a earlier).value move =
      (new.nextPoint lifts a earlier).value
    by_cases inOld : shape.rank a < n
    · rw [old.next_old lifts a inOld earlier, new.next_old lifts a inOld earlier]
      exact recursive a inOld
    · rw [old.next_new lifts a inOld earlier, new.next_new lifts a inOld earlier]
      exact Prefix.added_natural move old new lifts recursive
        a (Nat.lt_succ_iff.mp earlier)

/-- Relative matching lifts glue to a uniform lifting operation on the
whole inverse limit. All choices before a rank are reused literally. -/
def limitUniform (lifts : ∀ a, UniformFillers (over := relativeMatching shape f a) cof) :
    UniformFillers (over := limitMap shape f) cof where
  lifts extent allowed base boundary over := limitFill ⟨extent, allowed, base, boundary, over⟩ lifts
  natural extentAllowed base boundary over move restricted := by
    let problem : Problem (cof := cof) shape f _ := ⟨_, extentAllowed, base, boundary, over⟩
    change (limit shape X).restrict (limitFill problem lifts).value move =
      (limitFill (problem.pull move) lifts).value
    exact Subtype.ext (funext fun a =>
      Prefix.build_natural problem lifts move (shape.rank a+1) a (Nat.lt_succ_self _))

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
def rootUniform {cof : Cofibrations} (lifts : ∀ a, UniformFillers (over := relativeMatching shape f a) cof) :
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
def chartsUniformLeg : UniformLeg f cof :=
  fun result => (charts result).result_eq ▸ (charts result).root.rootUniform f (matched result)

def chartsLeftLeg : LeftLeg cof f := fun result => (chartsUniformLeg f charts matched result).lifts

end Rooted

namespace Diamond

inductive Node : Type m
  | top | left | right | bottom

inductive Edge : Node.{m} → Node.{m} → Type m
  | topLeft : Edge .top .left
  | topRight : Edge .top .right
  | leftBottom : Edge .left .bottom
  | rightBottom : Edge .right .bottom
  | topBottom : Edge .top .bottom

/-- The two paths across this chart denote the same structural map. -/
structure Chart (J : SortCategory.{m,m}) where
  sort : Node.{m} → J.Obj
  left : J.Hom (sort .top) (sort .left)
  right : J.Hom (sort .top) (sort .right)
  leftBottom : J.Hom (sort .left) (sort .bottom)
  rightBottom : J.Hom (sort .right) (sort .bottom)
  commutes : J.thenDo left leftBottom = J.thenDo right rightBottom

variable (chart : Chart J)

def diagramShape : Shape J where
  Node := Node
  sort := chart.sort
  rank := fun node => match node with
    | .top => 2
    | .bottom => 0
    | .left | .right => 1
  Edge := Edge
  arrow edge := match edge with
    | .topLeft => chart.left
    | .topRight => chart.right
    | .leftBottom => chart.leftBottom
    | .rightBottom => chart.rightBottom
    | .topBottom => J.thenDo chart.left chart.leftBottom
  compose first next := by
    cases first <;> cases next <;> exact .topBottom
  arrow_compose first next := by
    cases first <;> cases next
    · rfl
    · exact chart.commutes
  descends edge := by cases edge <;> decide

def root : Root (diagramShape chart) where
  node := .top
  projection a := match a with
    | .top => J.id (chart.sort .top)
    | .left => chart.left
    | .right => chart.right
    | .bottom => J.thenDo chart.left chart.leftBottom
  root := rfl
  commutes edge := by
    cases edge
    · exact J.id_then chart.left
    · exact J.id_then chart.right
    · rfl
    · exact chart.commutes.symm
    · exact J.id_then _

variable (X : Diagram.{m,m,m} J)

abbrev pair := (X.arrow chart.rightBottom).pullback (X.arrow chart.leftBottom)

/-- At the diamond apex the matching cube is the actual compatible
pair over the shared lower value. -/
def readPair : Map (matching (diagramShape chart) X Node.top) (pair chart X) where
  apply value := ⟨(value.val Edge.topLeft, value.val Edge.topRight),
    (value.property Edge.topRight Edge.rightBottom).trans
      (value.property Edge.topLeft Edge.leftBottom).symm⟩
  natural _ _ := rfl

def buildPair : Map (pair chart X) (matching (diagramShape chart) X Node.top) where
  apply value := ⟨fun edge => match edge with
      | .topLeft => value.val.1
      | .topRight => value.val.2
      | .topBottom => (X.arrow chart.leftBottom).apply value.val.1,
    fun edge further => by
      cases edge <;> cases further
      · rfl
      · exact value.property⟩
  natural value move := by
    apply Subtype.ext
    funext b edge
    cases edge
    · rfl
    · rfl
    · exact (X.arrow chart.leftBottom).natural value.val.1 move

theorem build_read {d : Nat} (value : (pair chart X).At d) :
    (readPair chart X).apply ((buildPair chart X).apply value) = value :=
  rfl

theorem read_build {d : Nat} (value : (matching (diagramShape chart) X Node.top).At d) :
    (buildPair chart X).apply ((readPair chart X).apply value) = value := by
  apply Subtype.ext
  funext b edge
  cases edge
  · rfl
  · rfl
  · exact value.property Edge.topLeft Edge.leftBottom

end Diamond

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDiagramMatching
