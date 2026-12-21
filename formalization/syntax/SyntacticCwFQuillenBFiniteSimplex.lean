import CubicalSignatureSimplicialDependentSections
import CubicalSignatureCocycleNerveInitiality
import CubicalSignatureGuardedCarrierReflection

namespace SyntacticCwF.QuillenB

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)

universe u v w

variable {A B J : SortCategory.{u,u}} (F : Functor A B) (G : Functor J B)
local infixr:70 " ≫ " => B.thenDo

/-- The actual comma resolution over a chosen base diagram. -/
structure Object where
  base : J.Obj
  source : A.Obj
  route : B.Hom (F.obj source) (G.obj base)

variable {F G}

structure Move (first next : Object F G) where
  base : J.Hom first.base next.base
  source : A.Hom first.source next.source
  square : F.map source ≫ next.route = first.route ≫ G.map base

namespace Move

theorem ext {first next : Object F G} {a b : Move first next}
    (base : a.base = b.base) (source : a.source = b.source) : a = b := by
  cases a
  cases b
  cases base
  cases source
  rfl

theorem heq {first next first' next' : Object F G} {a : Move first next} {b : Move first' next'}
    (sources : first = first') (targets : next = next') (base : HEq a.base b.base) (source : HEq a.source b.source) :
    HEq a b := by
  cases sources
  cases targets
  exact heq_of_eq (ext (eq_of_heq base) (eq_of_heq source))

end Move

variable (F G)

def total : SortCategory.{u,u} where
  Obj := Object F G
  Hom := Move
  id point := ⟨J.id point.base, A.id point.source, by
    rw [F.map_id, G.map_id]
    exact (B.id_then _).trans (B.then_id _).symm⟩
  thenDo {first next last} f g := ⟨J.thenDo f.base g.base, A.thenDo f.source g.source, by
    calc
      _ = (F.map f.source ≫ F.map g.source) ≫ last.route := congrArg (· ≫ last.route) (F.map_comp _ _)
      _ = F.map f.source ≫ (F.map g.source ≫ last.route) := B.assoc _ _ _
      _ = F.map f.source ≫ (next.route ≫ G.map g.base) := congrArg (F.map f.source ≫ ·) g.square
      _ = (F.map f.source ≫ next.route) ≫ G.map g.base := (B.assoc _ _ _).symm
      _ = (first.route ≫ G.map f.base) ≫ G.map g.base := congrArg (· ≫ G.map g.base) f.square
      _ = first.route ≫ G.map f.base ≫ G.map g.base := B.assoc _ _ _
      _ = first.route ≫ G.map (J.thenDo f.base g.base) := congrArg (first.route ≫ ·) (G.map_comp _ _).symm⟩
  id_then _ := Move.ext (J.id_then _) (A.id_then _)
  then_id _ := Move.ext (J.then_id _) (A.then_id _)
  assoc _ _ _ := Move.ext (J.assoc _ _ _) (A.assoc _ _ _)

def base : Functor (total F G) J where
  obj p := p.base
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

def source : Functor (total F G) A where
  obj p := p.source
  map f := f.source
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The exact comparison from the original source to its original
    target base, using the route in each comma object. -/
def route : Transformation ((source F G).comp F) ((base F G).comp G) where
  component p := p.route
  natural f := f.square

variable {G} {K : SortCategory.{u,u}} (change : Functor K J)

def reindex : Functor (total F (change.comp G)) (total F G) where
  obj p := ⟨change.obj p.base, p.source, p.route⟩
  map f := ⟨change.map f.base, f.source, f.square⟩
  map_id p := Move.ext (change.map_id p.base) rfl
  map_comp f g := Move.ext (change.map_comp f.base g.base) rfl

section Global

abbrev resolution := total F (Nerve.identity B)

def graph : Functor A (resolution F) where
  obj point := ⟨F.obj point, point, B.id (F.obj point)⟩
  map f := ⟨F.map f, f, (B.then_id _).trans (B.id_then _).symm⟩
  map_id p := Move.ext (F.map_id p) rfl
  map_comp f g := Move.ext (F.map_comp f g) rfl

def graphCompare :
    Transformation ((source F (Nerve.identity B)).comp (graph F)) (Nerve.identity (resolution F)) where
  component point := ⟨point.route, A.id point.source,
    ((congrArg (· ≫ point.route) (F.map_id _)).trans (B.id_then _)).trans (B.id_then _).symm⟩
  natural f := Move.ext f.square ((A.then_id _).trans (A.id_then _).symm)

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

/-- The global comma resolution realizes as the actual source,
    with a strict graph section and a genuine all-degree contraction. -/
def realizedResolution :
    Inverse (eval.functor.map (Simplicial.nerveMap (source F (Nerve.identity B)))) := by
  let q := source F (Nerve.identity B)
  let s := graph F
  let r := eval.nerveFunctor
  exact ⟨r.map s,
    (r.map_comp q s).symm.trans
      ((eval.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (graphCompare F)))).trans (r.map_id _)),
    (r.map_comp s q).symm.trans (r.map_id _)⟩

end Global

section Fibre

variable (b : B.Obj)

/-- The actual strict over-comma of F at b. -/
structure FibreObject where
  source : A.Obj
  route : B.Hom (F.obj source) b

variable {F b}

structure FibreMove (first next : FibreObject F b) where
  source : A.Hom first.source next.source
  square : F.map source ≫ next.route = first.route

theorem FibreMove.ext {first next : FibreObject F b} {a b' : FibreMove first next}
    (source : a.source = b'.source) : a = b' := by
  cases a
  cases b'
  cases source
  rfl

variable (F b)

def fibre : SortCategory.{u,u} where
  Obj := FibreObject F b
  Hom := FibreMove
  id p := ⟨A.id p.source, (congrArg (· ≫ p.route) (F.map_id _)).trans (B.id_then _)⟩
  thenDo {_a _ c} f g := ⟨A.thenDo f.source g.source,
    (congrArg (· ≫ c.route) (F.map_comp _ _)).trans
      ((B.assoc _ _ _).trans ((congrArg (F.map f.source ≫ ·) g.square).trans f.square))⟩
  id_then _ := FibreMove.ext (A.id_then _)
  then_id _ := FibreMove.ext (A.then_id _)
  assoc _ _ _ := FibreMove.ext (A.assoc _ _ _)

variable {b} {b' : B.Obj} (edge : B.Hom b b')

/-- The actual pushforward of in-fibre routes along a base edge. -/
def transport : Functor (fibre F b) (fibre F b') where
  obj p := ⟨p.source, p.route ≫ edge⟩
  map f := ⟨f.source, (B.assoc _ _ _).symm.trans (congrArg (· ≫ edge) f.square)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (G) (vertex : J.Obj)

def atVertex : Functor (fibre F (G.obj vertex)) (total F G) where
  obj p := ⟨vertex, p.source, p.route⟩
  map {a _b} f := ⟨J.id vertex, f.source, f.square.trans
    (((congrArg (a.route ≫ ·) (G.map_id vertex)).trans (B.then_id _)).symm)⟩
  map_id _ := rfl
  map_comp _ _ := Move.ext (J.id_then _).symm rfl

variable (final : J.Obj) (toFinal : ∀ j, J.Hom j final)
  (unique : ∀ {j} (first next : J.Hom j final), first = next)

include unique in
private theorem terminalRoute {a b : J.Obj} (f : J.Hom a b) :
    G.map f ≫ G.map (toFinal b) = G.map (toFinal a) :=
  (G.map_comp f (toFinal b)).symm.trans (congrArg G.map (unique _ _))

include unique in
/-- Reindex the full finite diagram to its terminal vertex, retaining
    all source arrows. -/
def toLast : Functor (total F G) (fibre F (G.obj final)) where
  obj p := ⟨p.source, p.route ≫ G.map (toFinal p.base)⟩
  map {p q} f := ⟨f.source, (B.assoc _ _ _).symm.trans
    ((congrArg (· ≫ G.map (toFinal q.base)) f.square).trans
      ((B.assoc _ _ _).trans (congrArg (p.route ≫ ·) (terminalRoute G final toFinal unique f.base))))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The actual comparison to the terminal vertex is a strict
    transformation over the interval, with identity source coordinate. -/
def lastCompare :
    Transformation (Nerve.identity (total F G)) ((toLast F G final toFinal unique).comp (atVertex F G final)) where
  component point := ⟨toFinal point.base, A.id point.source,
    (congrArg (· ≫ (point.route ≫ G.map (toFinal point.base))) (F.map_id point.source)).trans (B.id_then _)⟩
  natural _ := Move.ext (unique _ _) ((A.then_id _).trans (A.id_then _).symm)

theorem vertex_transport :
    (atVertex F G vertex).comp (toLast F G final toFinal unique) = transport F (G.map (toFinal vertex)) := rfl

theorem last_atLast :
    (atVertex F G final).comp (toLast F G final toFinal unique) = Nerve.identity (fibre F (G.obj final)) := by
  have unit : G.map (toFinal final) = B.id (G.obj final) :=
    (congrArg G.map (unique _ (J.id final))).trans (G.map_id _)
  have reads (p : FibreObject F (G.obj final)) :
      (transport F (G.map (toFinal final))).obj p = p := by
    have changes : p.route ≫ G.map (toFinal final) = p.route :=
      (congrArg (p.route ≫ ·) unit).trans (B.then_id _)
    cases p
    exact congrArg (FibreObject.mk _) changes
  apply Functor.ext_pointwise reads
  intro first next move
  have ext {a b a' b' : FibreObject F (G.obj final)} {f : FibreMove a b} {g : FibreMove a' b'}
      (source : a = a') (target : b = b') (same : HEq f.source g.source) : HEq f g := by
    cases source
    cases target
    exact heq_of_eq (FibreMove.ext (eq_of_heq same))
  exact ext (reads first) (reads next) HEq.rfl

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

def realizedToLast : Inverse (eval.functor.map (Simplicial.nerveMap (toLast F G final toFinal unique))) := by
  let r := eval.nerveFunctor
  let down := toLast F G final toFinal unique
  let up := atVertex F G final
  exact ⟨r.map up,
    (r.map_comp down up).symm.trans
      ((eval.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (lastCompare F G final toFinal unique)))).symm.trans
        (r.map_id _)),
    (r.map_comp up down).symm.trans ((congrArg r.map (last_atLast F G final toFinal unique)).trans (r.map_id _))⟩

/-- Realization of the actual fibre inclusion over a finite base
    simplex is inverted once the original terminal-segment transition
    is inverted. This is the finite-simplex step of Quillen B. -/
def realizedVertex
    (changeInv : Inverse (eval.functor.map (Simplicial.nerveMap (transport F (G.map (toFinal vertex)))))) :
    Inverse (eval.functor.map (Simplicial.nerveMap (atVertex F G vertex))) := by
  let r := eval.nerveFunctor
  let transport := SyntacticCwF.QuillenB.transport F (G.map (toFinal vertex))
  let read := toLast F G final toFinal unique
  let includeVertex := atVertex F G vertex
  have square : T.thenDo (r.map includeVertex) (r.map read) = T.thenDo (r.map transport) (T.id _) :=
    (r.map_comp includeVertex read).symm.trans
      ((congrArg r.map (vertex_transport F G vertex final toFinal unique)).trans (T.then_id _).symm)
  exact InvertibleSquare.top square changeInv (realizedToLast F G final toFinal unique eval)
    ⟨_, T.id_then _, T.id_then _⟩

end Fibre

/-- The terminal vertex arrow of the actual finite ordinal. -/
def lastArrow (n : Nat) (i : Fin (n+1)) : (Nerve.ordinal n).Hom i (Fin.last n) :=
  ⟨Nat.le_of_lt_succ i.isLt⟩

/-- A selected original base simplex can be resolved relative to each
    of its vertices using only its original weak-equivalence transitions. -/
def realizedSimplexVertex {A B : SortCategory.{0,0}} (F : Functor A B)
    {T : SortCategory.{v,w}} (eval : Realization.{0,v,w} T) {n : Nat}
    (simplex : Nerve.Simplex B n) (i : Fin (n+1))
    (changeInv : Inverse (eval.functor.map (Simplicial.nerveMap (transport F (simplex.map (lastArrow n i)))))) :
    Inverse (eval.functor.map (Simplicial.nerveMap (atVertex F simplex i))) :=
  realizedVertex F simplex i (Fin.last n) (lastArrow n) (fun _ _ => Subsingleton.elim _ _) eval changeInv

end SyntacticCwF.QuillenB
