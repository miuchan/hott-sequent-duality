import CubicalSignatureQuillenDoubleNerveFibres
import CubicalSignatureQuillenDoubleRealization
import SyntacticCwFQuillenBFiniteSimplex

namespace NatCubical.Glue.Sections.SignatureQuillenOverDoubleRealization

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection.MarkedComma (category)
open RoofNerves
open SignatureQuillenDoubleNerve (edge edge_comp edge_id firstEdge firstEdge_id firstEdge_comp lastEdge lastEdge_id lastEdge_comp)
open SignatureCocycleNerveInitiality (Contraction)
open SignatureSimplicialRealization (Simplicial Bisimplicial Realization)
open SyntacticCwF.QuillenB (fibre FibreObject FibreMove)

universe u v w

variable {A B : SortCategory.{u,u}} (F : Functor A B)
local infixr:70 " ≫ " => B.thenDo

/-- An over-oriented double simplex has a route from the last source
    vertex to the first base vertex. Both complete chains are retained. -/
structure Resolution (p q : Nat) where
  base : Nerve.Simplex B p
  source : Nerve.Simplex A q
  route : B.Hom (F.obj (source.obj (Fin.last q))) (base.obj 0)

variable {F} {p q p' q' p'' q'' : Nat}

theorem Resolution.ext {first next : Resolution F p q} (base : first.base = next.base)
    (source : first.source = next.source) (route : HEq first.route next.route) : first = next := by
  cases first
  cases next
  cases base
  cases source
  cases route
  rfl

def restrictBase (x : Resolution F p q) (shape : Nerve.OrdinalMap p' p) : Resolution F p' q :=
  ⟨Nerve.restrict x.base shape, x.source, x.route ≫ firstEdge x.base shape⟩

def restrictSource (x : Resolution F p q) (shape : Nerve.OrdinalMap q' q) : Resolution F p q' :=
  ⟨x.base, Nerve.restrict x.source shape, F.map (lastEdge x.source shape) ≫ x.route⟩

private theorem source_id (x : Resolution F p q) :
    restrictSource x (Nerve.OrdinalMap.identity q) = x :=
  Resolution.ext rfl rfl (heq_of_eq
    ((congrArg (· ≫ x.route) ((congrArg F.map (lastEdge_id x.source)).trans (F.map_id _))).trans (B.id_then _)))

private theorem base_id (x : Resolution F p q) :
    restrictBase x (Nerve.OrdinalMap.identity p) = x :=
  Resolution.ext rfl rfl (heq_of_eq ((congrArg (B.thenDo x.route) (firstEdge_id x.base)).trans (B.then_id _)))

private theorem source_comp (x : Resolution F p q) (one : Nerve.OrdinalMap q' q) (next : Nerve.OrdinalMap q'' q') :
    restrictSource (restrictSource x one) next = restrictSource x (next.comp one) :=
  Resolution.ext rfl rfl (heq_of_eq ((B.assoc _ _ _).symm.trans
    (congrArg (· ≫ x.route) ((F.map_comp _ _).symm.trans (congrArg F.map (lastEdge_comp x.source one next))))))

private theorem base_comp (x : Resolution F p q) (one : Nerve.OrdinalMap p' p) (next : Nerve.OrdinalMap p'' p') :
    restrictBase (restrictBase x one) next = restrictBase x (next.comp one) :=
  Resolution.ext rfl rfl (heq_of_eq ((B.assoc _ _ _).trans (congrArg (B.thenDo x.route) (firstEdge_comp x.base one next))))

private theorem both_comp (x : Resolution F p q) (a : Nerve.OrdinalMap p' p) (b : Nerve.OrdinalMap q' q) :
    restrictSource (restrictBase x a) b = restrictBase (restrictSource x b) a :=
  Resolution.ext rfl rfl (heq_of_eq (B.assoc _ _ _).symm)

variable (F)

def double : Bisimplicial.{u} where
  row p := ⟨Resolution F p, fun shape x => restrictSource x shape, source_id,
    fun a b x => source_comp x b a⟩
  restrict shape := ⟨fun x => restrictBase x shape, fun a x => (both_comp x shape a).symm⟩
  ident _ := Simplicial.Map.ext base_id
  comp a b := Simplicial.Map.ext fun x => base_comp x b a

def sourceAugmentation : Bisimplicial.Map (double F) (.inner (Simplicial.nerve A)) where
  row _ := ⟨Resolution.source, fun _ _ => rfl⟩
  natural _ := Simplicial.Map.ext fun _ => rfl

private def fibreForget (b : B.Obj) : Functor (fibre F b) A :=
  ⟨FibreObject.source, FibreMove.source, fun _ => rfl, fun _ _ => rfl⟩

private def underForget (b : B.Obj) : Functor (category (Nerve.identity B) b) B :=
  ⟨GuardedCarrierReflection.MarkedComma.Object.model, Subtype.val, fun _ => rfl, fun _ _ => rfl⟩

variable {F}

private def routeAtSource (x : Resolution F p q) (i : Fin (q+1)) :
    B.Hom (F.obj (x.source.obj i)) (x.base.obj 0) :=
  F.map (edge x.source (i := i) (j := Fin.last q) (Nat.le_of_lt_succ i.isLt)) ≫ x.route

/-- The row over a chosen base chain is the entire original
    over-comma nerve at its first vertex. -/
def sourceInFibre (x : Resolution F p q) : Nerve.Simplex (fibre F (x.base.obj 0)) q where
  obj i := ⟨x.source.obj i, routeAtSource x i⟩
  map {_i j} f := ⟨x.source.map f, (B.assoc _ _ _).symm.trans
    (congrArg (· ≫ x.route) ((F.map_comp _ _).symm.trans
      (congrArg F.map (edge_comp x.source f.down (Nat.le_of_lt_succ j.isLt)))))⟩
  map_id i := FibreMove.ext (x.source.map_id i)
  map_comp f g := FibreMove.ext (x.source.map_comp f g)

private theorem fibreObject_eq {b : B.Obj} {a c : FibreObject F b}
    (source : a.source = c.source) (route : HEq a.route c.route) : a = c := by
  cases a
  cases c
  cases source
  cases route
  rfl

private theorem fibreMove_heq {b : B.Obj} {a c a' c' : FibreObject F b}
    (first : a = a') (next : c = c') {f : FibreMove a c} {g : FibreMove a' c'}
    (same : HEq f.source g.source) : HEq f g := by
  cases first
  cases next
  exact heq_of_eq (FibreMove.ext (eq_of_heq same))

private theorem sourceInFibre_restrict (x : Resolution F p q) (shape : Nerve.OrdinalMap q' q) :
    sourceInFibre (restrictSource x shape) = Nerve.restrict (sourceInFibre x) shape := by
  have objects (i : Fin (q'+1)) :
      (sourceInFibre (restrictSource x shape)).obj i = (Nerve.restrict (sourceInFibre x) shape).obj i :=
    fibreObject_eq rfl (heq_of_eq ((B.assoc _ _ _).symm.trans
      (congrArg (· ≫ x.route) ((F.map_comp _ _).symm.trans (congrArg F.map
        (edge_comp x.source (shape.mono (Nat.le_of_lt_succ i.isLt)) (Nat.le_of_lt_succ (shape.value (Fin.last q')).isLt)))))))
  exact Functor.ext_pointwise objects (fun {i j} _ => fibreMove_heq (objects i) (objects j) HEq.rfl)

variable (F)

private abbrev baseSum (p : Nat) :=
  Simplicial.sum (fun σ : Nerve.Simplex B p => Simplicial.nerve (fibre F (σ.obj 0)))

def baseChart (p : Nat) : Simplicial.Map ((double F).row p) (baseSum F p) :=
  ⟨fun x => ⟨x.base, sourceInFibre x⟩, fun a x => congrArg (Sigma.mk x.base) (sourceInFibre_restrict x a)⟩

def baseChartBack (p : Nat) : Simplicial.Map (baseSum F p) ((double F).row p) where
  apply {n} x := ⟨x.1, Nerve.map (fibreForget F (x.1.obj 0)) x.2, (x.2.obj (Fin.last n)).route⟩
  natural {m n} a x := Resolution.ext rfl rfl (heq_of_eq
    (x.2.map (⟨Nat.le_of_lt_succ (a.value (Fin.last m)).isLt⟩ : (Nerve.ordinal n).Hom (a.value (Fin.last m)) (Fin.last n))).square.symm)

def baseChartInverse (p : Nat) : Inverse (E := Simplicial.category) (baseChart F p) := by
  refine ⟨baseChartBack F p, ?_, ?_⟩
  · apply Simplicial.Map.ext
    intro n x
    exact Resolution.ext rfl rfl (heq_of_eq
      ((congrArg (· ≫ x.route) ((congrArg F.map (edge_id x.source (Fin.last n))).trans (F.map_id _))).trans (B.id_then _)))
  · apply Simplicial.Map.ext
    intro n x
    apply congrArg (Sigma.mk x.1)
    have objects (i : Fin (n+1)) :
        (sourceInFibre ((baseChartBack F p).apply x)).obj i = x.2.obj i :=
      fibreObject_eq rfl (heq_of_eq
        ((x.2.map (⟨Nat.le_of_lt_succ i.isLt⟩ : (Nerve.ordinal n).Hom i (Fin.last n))).square))
    exact Functor.ext_pointwise objects (fun {i j} _ => fibreMove_heq (objects i) (objects j) HEq.rfl)

variable {F}

private def routeAtBase (x : Resolution F p q) (i : Fin (p+1)) :
    B.Hom (F.obj (x.source.obj (Fin.last q))) (x.base.obj i) :=
  x.route ≫ edge x.base (i := 0) (j := i) (Nat.zero_le i.val)

private def baseUnder (x : Resolution F p q) :
    Nerve.Simplex (category (Nerve.identity B) (F.obj (x.source.obj (Fin.last q)))) p where
  obj i := ⟨x.base.obj i, routeAtBase x i⟩
  map {i _j} f := ⟨x.base.map f, (B.assoc _ _ _).trans
    (congrArg (B.thenDo x.route) (edge_comp x.base (Nat.zero_le i.val) f.down))⟩
  map_id i := Subtype.ext (x.base.map_id i)
  map_comp f g := Subtype.ext (x.base.map_comp f g)

private theorem underObject_eq {b : B.Obj}
    {a c : GuardedCarrierReflection.MarkedComma.Object (Nerve.identity B) b}
    (model : a.model = c.model) (route : HEq a.route c.route) : a = c := by
  cases a
  cases c
  cases model
  cases route
  rfl

private theorem underMove_heq {b : B.Obj}
    {a c a' c' : GuardedCarrierReflection.MarkedComma.Object (Nerve.identity B) b}
    (first : a = a') (next : c = c')
    {f : GuardedCarrierReflection.MarkedComma.Arrow a c} {g : GuardedCarrierReflection.MarkedComma.Arrow a' c'}
    (same : HEq f.val g.val) : HEq f g := by
  cases first
  cases next
  exact heq_of_eq (Subtype.ext (eq_of_heq same))

private theorem baseUnder_restrict (x : Resolution F p q) (shape : Nerve.OrdinalMap p' p) :
    baseUnder (restrictBase x shape) = Nerve.restrict (baseUnder x) shape := by
  have objects (i : Fin (p'+1)) : (baseUnder (restrictBase x shape)).obj i = (Nerve.restrict (baseUnder x) shape).obj i :=
    underObject_eq rfl (heq_of_eq ((B.assoc _ _ _).trans (congrArg (B.thenDo x.route)
      (edge_comp x.base (Nat.zero_le (shape.value 0).val) (shape.mono (Nat.zero_le i.val))))))
  exact Functor.ext_pointwise objects (fun {i j} _ => underMove_heq (objects i) (objects j) HEq.rfl)

variable (F)

private abbrev sourceSum (q : Nat) :=
  Simplicial.sum (fun s : Nerve.Simplex A q => Simplicial.nerve (category (Nerve.identity B) (F.obj (s.obj (Fin.last q)))))

def sourceChart (q : Nat) : Simplicial.Map ((double F).col q) (sourceSum F q) :=
  ⟨fun x => ⟨x.source, baseUnder x⟩, fun a x => congrArg (Sigma.mk x.source) (baseUnder_restrict x a)⟩

private def sourceBackValue {p q : Nat} (data : (sourceSum F q).grade p) : Resolution F p q :=
  ⟨Nerve.map (underForget (F.obj (data.1.obj (Fin.last q)))) data.2, data.1, (data.2.obj 0).route⟩

private theorem source_read {p q : Nat} (data : (sourceSum F q).grade p) :
    (sourceChart F q).apply (sourceBackValue F data) = data := by
  apply congrArg (Sigma.mk data.1)
  have objects (i : Fin (p+1)) : (baseUnder (sourceBackValue F data)).obj i = data.2.obj i :=
    underObject_eq rfl (heq_of_eq (data.2.map (⟨Nat.zero_le i.val⟩ : (Nerve.ordinal p).Hom 0 i)).property)
  exact Functor.ext_pointwise objects (fun {i j} _ => underMove_heq (objects i) (objects j) HEq.rfl)

private theorem source_name {p q : Nat} (x : Resolution F p q) :
    sourceBackValue F ((sourceChart F q).apply x) = x :=
  Resolution.ext rfl rfl (heq_of_eq ((congrArg (B.thenDo x.route) (edge_id x.base 0)).trans (B.then_id _)))

private def sourceChartBack (q : Nat) : Simplicial.Map (sourceSum F q) ((double F).col q) where
  apply := sourceBackValue F
  natural a x := by
    apply Resolution.ext
    · rfl
    · rfl
    · exact heq_of_eq ((x.2.map (⟨Nat.zero_le (a.value 0).val⟩ : (Nerve.ordinal _).Hom 0 (a.value 0))).property).symm

private def underInitial (b : B.Obj) : Contraction (category (Nerve.identity B) b) :=
  ⟨⟨b, B.id b⟩, .reverse (.step (Nerve.transformationHomotopy {
    component x := ⟨x.route, B.id_then _⟩
    natural move := Subtype.ext ((B.id_then _).trans move.property.symm) }))⟩

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

/-- The over-oriented double nerve has the same realized source as
    the original nerve. Each column is the coproduct of nerves of
    pointed undercategories with their original initial routes. -/
def sourceInverse : Inverse (eval.functor.map (sourceAugmentation F).diagonal) :=
  eval.columns (sourceAugmentation F) fun q => by
    change Inverse (eval.functor.map ((sourceChart F q).thenMap (Simplicial.sumIndex _)))
    exact eval.composed
      (eval.strictInverse (sourceChart F q) (sourceChartBack F q) (Simplicial.Map.ext (source_name F))
        (Simplicial.Map.ext (source_read F)))
      (eval.contractedSum (fun s : Nerve.Simplex A q => underInitial (F.obj (s.obj (Fin.last q)))))

end NatCubical.Glue.Sections.SignatureQuillenOverDoubleRealization
