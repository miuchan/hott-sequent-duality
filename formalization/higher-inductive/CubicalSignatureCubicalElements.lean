import CubicalSignatureBrownDenominatorComparison
import CubicalSignatureSimplicialRealization

namespace NatCubical.Glue.Sections.SignatureCubicalElements

open BoundSides (CubeSub)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (ContractedFibres)
open RoofLocalization (Functor Inverse Transformation)
open RoofNerves
open SignatureCocycleNerveInitiality (Contraction constant)
open SignatureSimplicialRealization (Realization Simplicial)

universe u v w

/-- Use the original De Morgan quotient of cube substitutions. -/
abbrev Substitution (d e : Nat) := Quot (@CubeEquivalent d e)

namespace Substitution

def id (d : Nat) : Substitution d d := Quot.mk _ CubeSub.identity

def thenDo {d e f : Nat} (first : Substitution d e) (next : Substitution e f) : Substitution d f :=
  Quot.liftOn first
    (fun first => Quot.liftOn next (fun next => Quot.mk _ (first.thenDo next))
      (fun _ _ same => Quot.sound (same.before first)))
    (fun _ _ same => Quot.inductionOn next (fun next => Quot.sound (same.after next)))

theorem id_then {d e : Nat} (sub : Substitution d e) : thenDo (id d) sub = sub :=
  Quot.inductionOn sub fun raw => congrArg (Quot.mk _) (cube_left_identity raw)

theorem then_id {d e : Nat} (sub : Substitution d e) : thenDo sub (id e) = sub :=
  Quot.inductionOn sub fun raw => congrArg (Quot.mk _) (cube_right_identity raw)

theorem assoc {d e f g : Nat} (first : Substitution d e) (next : Substitution e f) (last : Substitution f g) :
    thenDo (thenDo first next) last = thenDo first (thenDo next last) :=
  Quot.inductionOn first fun a => Quot.inductionOn next fun b => Quot.inductionOn last fun c =>
    congrArg (Quot.mk _) (cube_compose a b c)

def lift {d e : Nat} (sub : Substitution d e) : Substitution (d+1) (e+1) :=
  Quot.liftOn sub (fun raw => Quot.mk _ raw.lift) (fun _ _ same => Quot.sound same.lift)

def close (d : Nat) (side : Bool) : Substitution (d+1) d := Quot.mk _ (CubeSub.close side)

theorem lift_id (d : Nat) : lift (id d) = id (d+1) := congrArg (Quot.mk _) (cube_lift_identity d)

theorem lift_comp {d e f : Nat} (first : Substitution d e) (next : Substitution e f) :
    lift (thenDo first next) = thenDo (lift first) (lift next) :=
  Quot.inductionOn first fun a => Quot.inductionOn next fun b =>
    congrArg (Quot.mk _) (CubeSub.lift_compose a b).symm

theorem lift_close {d e : Nat} (sub : Substitution d e) (side : Bool) :
    thenDo (lift sub) (close e side) = thenDo (close d side) sub :=
  Quot.inductionOn sub fun raw => congrArg (Quot.mk _) (CubeSub.lift_close raw side)

theorem fromZero (d : Nat) (first next : Substitution 0 d) : first = next :=
  Quot.inductionOn first fun _a => Quot.inductionOn next fun _b => congrArg (Quot.mk _) (funext fun i => i.elim0)

end Substitution

variable (P : Presheaf.{u})

/-- The actual restriction depends only on the original cube equality. -/
def restrict {d e : Nat} (value : P.At d) (sub : Substitution d e) : P.At e :=
  Quot.liftOn sub (P.restrict value) (fun _ _ same => P.congruent value same)

theorem restrict_id {d : Nat} (value : P.At d) : restrict P value (Substitution.id d) = value := P.identity value

theorem restrict_comp {d e f : Nat} (value : P.At d) (first : Substitution d e) (next : Substitution e f) :
    restrict P (restrict P value first) next = restrict P value (first.thenDo next) :=
  Quot.inductionOn first fun a => Quot.inductionOn next fun b => P.compose value a b

abbrev Element := Σ degree : Nat, P.At degree

/-- An arrow keeps its actual cube substitution and its exact read of
    the value, with the cube substitution quotiented by De Morgan equality. -/
structure Arrow (a b : Element P) : Type u where
  sub : Substitution a.1 b.1
  reads : restrict P a.2 sub = b.2

namespace Arrow

variable {P} {a b c d : Element P}

theorem ext {first next : Arrow P a b} (same : first.sub = next.sub) : first = next := by
  cases first
  cases next
  cases same
  rfl

theorem heq_of_sub {a' b' : Element P} (source : a = a') (target : b = b')
    {first : Arrow P a b} {next : Arrow P a' b'} (same : HEq first.sub next.sub) : HEq first next := by
  cases source
  cases target
  exact heq_of_eq (ext (eq_of_heq same))

def id (a : Element P) : Arrow P a a := ⟨Substitution.id a.1, restrict_id P a.2⟩

def thenDo (first : Arrow P a b) (next : Arrow P b c) : Arrow P a c :=
  ⟨first.sub.thenDo next.sub, (restrict_comp P a.2 first.sub next.sub).symm.trans
    ((congrArg (restrict P · next.sub) first.reads).trans next.reads)⟩

end Arrow

/-- The category of elements, oriented from a cube to any of its
    generalized restrictions. -/
def category : SortCategory.{u,u} where
  Obj := Element P
  Hom := Arrow P
  id := Arrow.id
  thenDo := Arrow.thenDo
  id_then f := Arrow.ext (Substitution.id_then f.sub)
  then_id f := Arrow.ext (Substitution.then_id f.sub)
  assoc f g h := Arrow.ext (Substitution.assoc f.sub g.sub h.sub)

variable {P} {Q R : Presheaf.{u}}

theorem map_restrict (f : Map P Q) {d e : Nat} (value : P.At d) (sub : Substitution d e) :
    restrict Q (f.apply value) sub = f.apply (restrict P value sub) :=
  Quot.inductionOn sub (f.natural value)

def map (f : Map P Q) : Functor (category P) (category Q) where
  obj value := ⟨value.1, f.apply value.2⟩
  map {a _b} arrow := ⟨arrow.sub, (map_restrict f a.2 arrow.sub).trans (congrArg f.apply arrow.reads)⟩
  map_id _ := Arrow.ext rfl
  map_comp _ _ := Arrow.ext rfl

theorem map_id (P : Presheaf.{u}) : map (Map.identityMap P) = Nerve.identity (category P) :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

theorem map_comp (first : Map P Q) (next : Map Q R) : map (first.thenMap next) = (map first).comp (map next) := rfl

def presheaves : SortCategory.{u+1,u} where
  Obj := Presheaf.{u}
  Hom := Map
  id := Map.identityMap
  thenDo := Map.thenMap
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

def smallCategories : SortCategory.{u+1,u} where
  Obj := SortCategory.{u,u}
  Hom := Functor
  id := Nerve.identity
  thenDo := Functor.comp
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

def functor : Functor presheaves.{u} smallCategories.{u} where
  obj := category
  map := map
  map_id := map_id
  map_comp := map_comp

/-- Simplicial realization of the genuine category of cubical elements. -/
def realize {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) : Functor presheaves.{u} T :=
  functor.comp eval.nerveFunctor

section Fibre

variable (projection : Map P Q) (chosen : ContractedFibres projection)

private theorem line_restrict {d e : Nat} (value : P.At d) (sub : Substitution d e) :
    restrict P (chosen.line value) sub.lift = chosen.line (restrict P value sub) :=
  Quot.inductionOn sub (chosen.natural value)

/-- The actual contracting line gives a functor; on cube substitutions
    it leaves the new line dimension independent of the old change. -/
def lineFunctor : Functor (category P) (category P) where
  obj element := ⟨element.1 + 1, chosen.line element.2⟩
  map {a _b} arrow := ⟨arrow.sub.lift, (line_restrict projection chosen a.2 arrow.sub).trans
    (congrArg (fun item => chosen.line item) arrow.reads)⟩
  map_id a := Arrow.ext (Substitution.lift_id a.1)
  map_comp f g := Arrow.ext (Substitution.lift_comp f.sub g.sub)

/-- The lower endpoint of the actual line is the centre at its projection. -/
def lineLower : Transformation (lineFunctor projection chosen) ((map projection).comp (map chosen.centre)) where
  component a := ⟨Substitution.close a.1 false, chosen.lower a.2⟩
  natural f := Arrow.ext (Substitution.lift_close f.sub false)

/-- The upper endpoint of the actual line is the original element. -/
def lineUpper : Transformation (lineFunctor projection chosen) (Nerve.identity (category P)) where
  component a := ⟨Substitution.close a.1 true, chosen.upper a.2⟩
  natural f := Arrow.ext (Substitution.lift_close f.sub true)

theorem centre_split : (map chosen.centre).comp (map projection) = Nerve.identity (category Q) := by
  have objects (value : (category Q).Obj) : ((map chosen.centre).comp (map projection)).obj value = value :=
    Sigma.ext rfl (heq_of_eq (chosen.sectionAt value.2))
  exact Functor.ext_pointwise objects (fun {a b} _ => Arrow.heq_of_sub (objects a) (objects b) HEq.rfl)

/-- A cubically contracted projection is inverted by simplicial
    realization of cubical elements, with the chosen centre as inverse. -/
def inverse {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) : Inverse ((realize eval).map projection) where
  inv := (realize eval).map chosen.centre
  forward_inv := ((realize eval).map_comp projection chosen.centre).symm.trans
    ((eval.nerveZigzag (.trans (.reverse (.step (Nerve.transformationHomotopy (lineLower projection chosen))))
      (.step (Nerve.transformationHomotopy (lineUpper projection chosen))))).trans (eval.functor.map_id _))
  inv_forward := ((realize eval).map_comp chosen.centre projection).symm.trans
    ((congrArg (fun map => eval.functor.map (Simplicial.nerveMap map)) (centre_split projection chosen)).trans (eval.functor.map_id _))

end Fibre

section Constant

/-- A cubical presheaf with a fixed value at every dimension. -/
def constantCube (I : Type u) : Presheaf.{u} where
  At _ := I
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

def constantCubeMap {I J : Type u} (f : I → J) : Map (constantCube I) (constantCube J) :=
  ⟨f, fun _ _ => rfl⟩

variable {I : Type u}

private theorem restrict_constant {d e : Nat} (value : I) (sub : Substitution d e) :
    restrict (constantCube I) value sub = value :=
  Quot.inductionOn sub fun _ => rfl

theorem constant_reads {a b : Element (constantCube I)} (f : Arrow (constantCube I) a b) : a.2 = b.2 :=
  (restrict_constant a.2 f.sub).symm.trans f.reads

abbrev zero (value : I) : Element (constantCube I) := ⟨0, value⟩

private def fromZero {a : Element (constantCube I)} (value : I) (agrees : value = a.2) :
    Arrow (constantCube I) (zero value) a :=
  ⟨Quot.mk _ (fun axis => axis.elim0), agrees⟩

/-- In each label component, the dimension-zero cube is initial. -/
def zeroInitial : GuardedDerivedInitiality.Initial (D := category (constantCube PUnit.{u+1})) (zero PUnit.unit) where
  arrow object := fromZero PUnit.unit (Subsingleton.elim (α := PUnit.{u+1}) _ object.2)
  unique object other := Arrow.ext (Substitution.fromZero object.1 other.sub _)

private def reset (I : Type u) : Functor (category (constantCube I)) (category (constantCube I)) where
  obj a := zero a.2
  map {a b} arrow := ⟨Substitution.id 0, constant_reads (a := a) (b := b) arrow⟩
  map_id _ := Arrow.ext rfl
  map_comp _ _ := Arrow.ext (Substitution.fromZero 0 _ _)

private def resetComparison (I : Type u) : Transformation (reset I) (Nerve.identity (category (constantCube I))) where
  component object := fromZero object.2 rfl
  natural {_first next} _ := Arrow.ext (Substitution.fromZero next.1 _ _)

/-- Read the label of a simplex of cubical elements. All of its
    vertices have that label, including after any ordinal restriction. -/
def constantLabel (I : Type u) : Simplicial.Map (Simplicial.nerve (category (constantCube I))) (Simplicial.constant I) where
  apply simplex := (simplex.obj 0).2
  natural shape simplex :=
    (constant_reads (simplex.map (⟨Nat.zero_le (shape.value 0).val⟩ : (Nerve.ordinal _).Hom 0 (shape.value 0)))).symm

/-- Select the dimension-zero cube at each label and its constant nerve simplex. -/
def constantVertex (I : Type u) : Simplicial.Map (Simplicial.constant I) (Simplicial.nerve (category (constantCube I))) where
  apply {n} value := constant (Nerve.ordinal n) (category (constantCube I)) (zero value)
  natural _ _ := rfl

theorem constantVertex_label (I : Type u) : (constantVertex I).thenMap (constantLabel I) =
    Simplicial.Map.identity (Simplicial.constant I) := rfl

private theorem resetReads (I : Type u) : Simplicial.nerveMap (reset I) = (constantLabel I).thenMap (constantVertex I) := by
  apply Simplicial.Map.ext
  intro n simplex
  have objects (i : Fin (n+1)) : ((Simplicial.nerveMap (reset I)).apply simplex).obj i =
      (((constantLabel I).thenMap (constantVertex I)).apply simplex).obj i :=
    congrArg zero (constant_reads (simplex.map (⟨Nat.zero_le i.val⟩ : (Nerve.ordinal n).Hom 0 i))).symm
  exact Functor.ext_pointwise objects (fun {i j} _ => Arrow.heq_of_sub (objects i) (objects j) HEq.rfl)

/-- The chosen zero-dimensional section is a realization inverse of
    label projection for an arbitrary constant cubical presheaf. -/
def constantLabel_inverse {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) (I : Type u) :
    Inverse (eval.functor.map (constantLabel I)) where
  inv := eval.functor.map (constantVertex I)
  forward_inv := (eval.functor.map_comp (constantLabel I) (constantVertex I)).symm.trans
    ((congrArg eval.functor.map (resetReads I).symm).trans
      ((eval.homotopy (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (resetComparison I)))).trans
        (eval.functor.map_id _)))
  inv_forward := (eval.functor.map_comp (constantVertex I) (constantLabel I)).symm.trans
    ((congrArg eval.functor.map (constantVertex_label I)).trans (eval.functor.map_id _))

def constantLabelsMap {J : Type u} (f : I → J) : Simplicial.Map (Simplicial.constant I) (Simplicial.constant J) :=
  ⟨f, fun _ _ => rfl⟩

theorem constantLabel_natural {J : Type u} (f : I → J) :
    (Simplicial.nerveMap (map (constantCubeMap f))).thenMap (constantLabel J) =
      (constantLabel I).thenMap (constantLabelsMap f) := rfl

theorem constantVertex_natural {J : Type u} (f : I → J) :
    (constantVertex I).thenMap (Simplicial.nerveMap (map (constantCubeMap f))) =
      (constantLabelsMap f).thenMap (constantVertex J) :=
  Simplicial.Map.ext fun _ => Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

end Constant

end NatCubical.Glue.Sections.SignatureCubicalElements
