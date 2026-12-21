import CubicalSignatureSimplicialRealization
import CubicalSignatureSimplicialOrdinalFactorization

namespace NatCubical.Glue.Sections.SignatureBisimplicialCoend

open SignatureSimplicialRealization (Simplicial Bisimplicial)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve

universe u

variable (X : Bisimplicial.{u})

/-- A simplex of the simplicial realization before taking the coend.
    The chosen outer simplex may have any dimension. -/
structure Cell (n : Nat) where
  degree : Nat
  route : OrdinalMap n degree
  value : (X.row degree).grade n

inductive Move (n : Nat) : Cell X n → Cell X n → Prop where
  | slide {p q : Nat} (route : OrdinalMap n p) (a : OrdinalMap p q) (x : (X.row q).grade n) :
      Move n ⟨p, route, (X.restrict a).apply x⟩ ⟨q, route.comp a, x⟩

abbrev Grade (n : Nat) := Quot (Move X n)

def restrictCell {m n : Nat} (a : OrdinalMap m n) (x : Cell X n) : Cell X m :=
  ⟨x.degree, a.comp x.route, (X.row x.degree).restrict a x.value⟩

private theorem restrict_move {m n : Nat} (a : OrdinalMap m n) {x y : Cell X n} (move : Move X n x y) :
    Quot.mk (Move X m) (restrictCell X a x) = Quot.mk (Move X m) (restrictCell X a y) := by
  cases move with
  | @slide p q route change x =>
    change Quot.mk _ (Cell.mk p (a.comp route) ((X.row p).restrict a ((X.restrict change).apply x))) =
      Quot.mk _ (Cell.mk q (a.comp (route.comp change)) ((X.row q).restrict a x))
    exact (congrArg (fun y => Quot.mk (Move X m) (Cell.mk p (a.comp route) y)) ((X.restrict change).natural a x).symm).trans
      (Quot.sound (Move.slide (a.comp route) change ((X.row q).restrict a x)))

def restrict {m n : Nat} (a : OrdinalMap m n) : Grade X n → Grade X m :=
  Quot.lift (fun x => Quot.mk _ (restrictCell X a x)) (fun _ _ step => restrict_move X a step)

def coend : Simplicial.{u} where
  grade := Grade X
  restrict := restrict X
  ident x := Quot.inductionOn x (fun y =>
    congrArg (fun value => Quot.mk _ (Cell.mk y.degree y.route value)) ((X.row y.degree).ident y.value))
  comp a b x := Quot.inductionOn x (fun y =>
    congrArg (fun value => Quot.mk _ (Cell.mk y.degree ((a.comp b).comp y.route) value))
      ((X.row y.degree).comp a b y.value))

def readCell {n : Nat} (x : Cell X n) : X.diagonal.grade n := (X.restrict x.route).apply x.value

private theorem read_move {n : Nat} {x y : Cell X n} (move : Move X n x y) : readCell X x = readCell X y := by
  cases move with
  | @slide p q route a x =>
    exact congrArg (fun f : Simplicial.Map (X.row q) (X.row n) => f.apply (n := n) x) (X.comp route a)

def read : Simplicial.Map (coend X) X.diagonal where
  apply x := Quot.lift (readCell X) (fun _ _ step => read_move X step) x
  natural {m n} a x := Quot.inductionOn x fun cell => by
    change (X.restrict (a.comp cell.route)).apply ((X.row cell.degree).restrict a cell.value) =
      (X.row m).restrict a ((X.restrict a).apply ((X.restrict cell.route).apply cell.value))
    exact ((X.restrict (a.comp cell.route)).natural a cell.value).trans
      (congrArg (fun f : Simplicial.Map (X.row cell.degree) (X.row m) => (X.row m).restrict a (f.apply (n := n) cell.value))
        (X.comp a cell.route).symm)

def includeDiagonal {n : Nat} (x : X.diagonal.grade n) : (coend X).grade n :=
  Quot.mk _ ⟨n, OrdinalMap.identity n, x⟩

theorem read_include {n : Nat} (x : X.diagonal.grade n) : (read X).apply (includeDiagonal X x) = x :=
  congrArg (fun f : Simplicial.Map (X.row n) (X.row n) => f.apply x) (X.ident n)

theorem include_read {n : Nat} (x : (coend X).grade n) : includeDiagonal X ((read X).apply x) = x :=
  Quot.inductionOn x (fun cell => Quot.sound (Move.slide (OrdinalMap.identity n) cell.route cell.value))

/-- The coend of the actual rows weighted by the standard simplices is
    strictly isomorphic to the diagonal, with no topological realization
    or homotopical comparison used by this construction. -/
def insert : Simplicial.Map X.diagonal (coend X) where
  apply := includeDiagonal X
  natural a x := by
    have same := (read_include X (X.diagonal.restrict a x)).trans
      (((read X).natural a (includeDiagonal X x)).trans (congrArg (X.diagonal.restrict a) (read_include X x))).symm
    exact (include_read X _).symm.trans ((congrArg (includeDiagonal X) same).trans (include_read X _))

theorem read_then_insert : (read X).thenMap (insert X) = Simplicial.Map.identity (coend X) :=
  Simplicial.Map.ext (include_read X)

theorem insert_then_read : (insert X).thenMap (read X) = Simplicial.Map.identity X.diagonal :=
  Simplicial.Map.ext (read_include X)

variable {X} {Y : Bisimplicial.{u}} (f : Bisimplicial.Map X Y)

def mapCell {n : Nat} (cell : Cell X n) : Cell Y n :=
  ⟨cell.degree, cell.route, (f.row cell.degree).apply cell.value⟩

private theorem map_move {n : Nat} {x y : Cell X n} (move : Move X n x y) :
    Quot.mk (Move Y n) (mapCell f x) = Quot.mk (Move Y n) (mapCell f y) := by
  cases move with
  | @slide p q route change x =>
    change Quot.mk _ (Cell.mk p route ((f.row p).apply ((X.restrict change).apply x))) =
      Quot.mk _ (Cell.mk q (route.comp change) ((f.row q).apply x))
    exact (congrArg (fun g : Simplicial.Map (X.row q) (Y.row p) => Quot.mk (Move Y n) (Cell.mk p route (g.apply (n := n) x)))
      (f.natural change)).trans (Quot.sound (Move.slide route change ((f.row q).apply x)))

def map : Simplicial.Map (coend X) (coend Y) where
  apply x := Quot.lift (fun cell => Quot.mk _ (mapCell f cell)) (fun _ _ step => map_move f step) x
  natural a x := Quot.inductionOn x (fun cell =>
    congrArg (fun value => Quot.mk _ (Cell.mk cell.degree (a.comp cell.route) value))
      ((f.row cell.degree).natural a cell.value))

theorem read_natural : (map f).thenMap (read Y) = (read X).thenMap f.diagonal := by
  apply Simplicial.Map.ext
  intro n x
  exact Quot.inductionOn x (fun cell =>
    (congrArg (fun g : Simplicial.Map (X.row cell.degree) (Y.row n) => g.apply (n := n) cell.value)
      (f.natural cell.route)).symm)

end NatCubical.Glue.Sections.SignatureBisimplicialCoend
