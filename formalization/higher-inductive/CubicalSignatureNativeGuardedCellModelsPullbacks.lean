import CubicalSignatureNativeDependentSortPullbacks
import CubicalSignatureNativeGuardedCellModels

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCellModelsPullbacks

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (matchingMap)
open SignatureNativeGuardedCellModels (Rule Model Arrow category Marked)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback HypercoverSystem)

universe u v x y

noncomputable section

/-- Two coordinate maps detect equality of every actual cube. -/
def JointlyMonic {P X Y : Presheaf.{u}} (left : Map P X) (right : Map P Y) : Prop :=
  ∀ {d : Nat} {x y : P.At d}, left.apply x = left.apply y → right.apply x = right.apply y → x = y

theorem JointlyMonic.hom_ext {P X Y : Presheaf.{u}} {l : Map P X} {r : Map P Y} (joint : JointlyMonic l r)
    {S : Presheaf.{v}} {first next : Map S P}
    (left : first.thenMap l = next.thenMap l) (right : first.thenMap r = next.thenMap r) : first = next :=
  Map.equal_of_apply_eq fun point =>
    joint (congrArg (fun map => map.apply point) left) (congrArg (fun map => map.apply point) right)

/-- The selected maps form an actual presheaf pullback. The inverse to the
    literal pairing map also controls probes outside the prefix category. -/
structure TotalPullback {P X Y Z : Presheaf.{u}} (a : Map X Z) (b : Map Y Z) (l : Map P X) (r : Map P Y) where
  square : l.thenMap a = r.thenMap b
  unpack : Map (b.pullback a) P
  unpack_left : unpack.thenMap l = b.pullbackProjection a
  unpack_right : unpack.thenMap r = b.pullbackForget a
  unpack_pair : ∀ {d} (point : P.At d),
    unpack.apply ⟨(l.apply point, r.apply point), (congrArg (fun map => map.apply point) square).symm⟩ = point

namespace TotalPullback

variable {P X Y Z : Presheaf.{u}} {a : Map X Z} {b : Map Y Z} {l : Map P X} {r : Map P Y}

def pair {S : Presheaf.{v}} (left : Map S X) (right : Map S Y) (agrees : left.thenMap a = right.thenMap b) :
    Map S (b.pullback a) where
  apply point := ⟨(left.apply point, right.apply point), (congrArg (fun map => map.apply point) agrees).symm⟩
  natural point sub := Subtype.ext (Prod.ext (left.natural point sub) (right.natural point sub))

variable (pb : TotalPullback a b l r)

def lift {S : Presheaf.{v}} (left : Map S X) (right : Map S Y) (agrees : left.thenMap a = right.thenMap b) :
    Map S P :=
  (pair left right agrees).thenMap pb.unpack

theorem lift_left {S : Presheaf.{v}} (left : Map S X) (right : Map S Y) (agrees : left.thenMap a = right.thenMap b) :
    (pb.lift left right agrees).thenMap l = left :=
  Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply ((pair left right agrees).apply point)) pb.unpack_left

theorem lift_right {S : Presheaf.{v}} (left : Map S X) (right : Map S Y) (agrees : left.thenMap a = right.thenMap b) :
    (pb.lift left right agrees).thenMap r = right :=
  Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply ((pair left right agrees).apply point)) pb.unpack_right

include pb in
theorem ext_at {d : Nat} {x y : P.At d} (left : l.apply x = l.apply y) (right : r.apply x = r.apply y) : x = y :=
  (pb.unpack_pair x).symm.trans
    ((congrArg pb.unpack.apply (Subtype.ext (Prod.ext left right))).trans (pb.unpack_pair y))

include pb in
theorem jointlyMonic : JointlyMonic l r := pb.ext_at

include pb in
theorem hom_ext {S : Presheaf.{v}} {first next : Map S P}
    (left : first.thenMap l = next.thenMap l) (right : first.thenMap r = next.thenMap r) : first = next :=
  JointlyMonic.hom_ext pb.jointlyMonic left right

theorem lift_unique {S : Presheaf.{v}} (left : Map S X) (right : Map S Y) (agrees : left.thenMap a = right.thenMap b)
    (candidate : Map S P) (readLeft : candidate.thenMap l = left) (readRight : candidate.thenMap r = right) :
    candidate = pb.lift left right agrees :=
  pb.hom_ext (readLeft.trans (pb.lift_left left right agrees).symm)
    (readRight.trans (pb.lift_right left right agrees).symm)

end TotalPullback

section Native

variable {B : Context.{u}} {X Y Z : SignatureNativeUniverseRoofs.Model B}
  (a : SignatureNativeUniverseRoofs.Arrow X Z) (b : SignatureNativeUniverseRoofs.Arrow Y Z)
  (witness : UniformFillers (over := b.value) Cofibrations.original)

/-- The chosen small native pullback has the universal property on all probes. -/
def universeTotalPullback :
    TotalPullback a.value b.value (SignatureNativeUniverseRoofs.chosenPullback a b witness).left.value
      (SignatureNativeUniverseRoofs.chosenPullback a b witness).right.value where
  square := congrArg FamilyMap.value (SignatureNativeUniverseRoofs.chosenPullback a b witness).square
  unpack := SignatureNativeUniverseRoofs.unpack a b
  unpack_left := Map.equal_of_apply_eq fun point =>
    congrArg (fun data => data.val.1) (SignatureNativeUniverseRoofs.pack_unpack a b point)
  unpack_right := Map.equal_of_apply_eq fun point =>
    congrArg (fun data => data.val.2) (SignatureNativeUniverseRoofs.pack_unpack a b point)
  unpack_pair := SignatureNativeUniverseRoofs.unpack_pack a b

end Native

section Dependent

variable {B : Context.{u}} {X Y Z : SignatureNativeDependentSorts.Model B}
  (a : SignatureNativeDependentSorts.Arrow X Z) (b : SignatureNativeDependentSorts.Arrow Y Z)
  (indexWitness : UniformFillers (over := b.index.value) Cofibrations.original)
  (matchingWitness : UniformFillers (over := matchingMap b) Cofibrations.original)

def nativeIndexPullback :
    TotalPullback a.index.value b.index.value
      (SignatureNativeDependentSortPullbacks.chosenPullback a b indexWitness matchingWitness).left.index.value
      (SignatureNativeDependentSortPullbacks.chosenPullback a b indexWitness matchingWitness).right.index.value :=
  universeTotalPullback a.index b.index indexWitness

def nativeTotalPullback :
    TotalPullback a.total.value b.total.value
      (SignatureNativeDependentSortPullbacks.chosenPullback a b indexWitness matchingWitness).left.total.value
      (SignatureNativeDependentSortPullbacks.chosenPullback a b indexWitness matchingWitness).right.total.value :=
  universeTotalPullback a.total b.total (SignatureNativeDependentSortPullbacks.totalWitness b indexWitness matchingWitness)

end Dependent

section Guarded

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)}

/-- What the selected carrier must preserve at one chosen prefix pullback.
    The total square supplies the value on arbitrary arities, and the
    index square detects equality of its prescribed result index. -/
structure Preserved {X Y Z : C.Obj} {a : C.Hom X Z} {b : C.Hom Y Z} (pb : Pullback a b) where
  index : JointlyMonic (carrier.map pb.left).index.value (carrier.map pb.right).index.value
  total : TotalPullback (carrier.map a).total.value (carrier.map b).total.value
    (carrier.map pb.left).total.value (carrier.map pb.right).total.value

variable {rule : Rule carrier} {X Y Z : Model rule}
  (a : Arrow X Z) (b : Arrow Y Z) (pb : Pullback a.old b.old) (selected : Preserved (carrier := carrier) pb)

private def leftValue : Map (rule.arity.space pb.apex) (carrier.obj X.old).total.family.total :=
  (rule.arity.change pb.left).thenMap X.value

private def rightValue : Map (rule.arity.space pb.apex) (carrier.obj Y.old).total.family.total :=
  (rule.arity.change pb.right).thenMap Y.value

private theorem values_agree :
    (leftValue a b pb).thenMap (carrier.map a.old).total.value =
      (rightValue a b pb).thenMap (carrier.map b.old).total.value := by
  have aritySquare := ((rule.arity.change_comp pb.left a.old).symm.trans
    (congrArg (fun move => rule.arity.change move) pb.square)).trans (rule.arity.change_comp pb.right b.old)
  apply Map.equal_of_apply_eq
  intro d point
  exact ((a.preserves_at ((rule.arity.change pb.left).apply point)).trans
    (congrArg Z.value.apply (congrArg (fun move => move.apply point) aritySquare))).trans
      (b.preserves_at ((rule.arity.change pb.right).apply point)).symm

/-- The value on the guarded pullback is the original pointwise pairing, at
    the actual arity of the new prefix object. -/
def value : Map (rule.arity.space pb.apex) (carrier.obj pb.apex).total.family.total :=
  selected.total.lift (leftValue a b pb) (rightValue a b pb) (values_agree a b pb)

theorem value_left :
    (value a b pb selected).thenMap (carrier.map pb.left).total.value = leftValue a b pb :=
  selected.total.lift_left _ _ _

theorem value_right :
    (value a b pb selected).thenMap (carrier.map pb.right).total.value = rightValue a b pb :=
  selected.total.lift_right _ _ _

theorem value_over :
    (value a b pb selected).thenMap (carrier.obj pb.apex).projection.value = rule.index pb.apex := by
  apply JointlyMonic.hom_ext selected.index
  · apply Map.equal_of_apply_eq
    intro d point
    exact ((carrier.map pb.left).commutes_at ((value a b pb selected).apply point)).trans
      ((congrArg (carrier.obj X.old).projection.value.apply
          (congrArg (fun move => move.apply point) (value_left a b pb selected))).trans
        ((congrArg (fun move => move.apply ((rule.arity.change pb.left).apply point)) X.over).trans
          (congrArg (fun move => move.apply point) (rule.index_natural pb.left)).symm))
  · apply Map.equal_of_apply_eq
    intro d point
    exact ((carrier.map pb.right).commutes_at ((value a b pb selected).apply point)).trans
      ((congrArg (carrier.obj Y.old).projection.value.apply
          (congrArg (fun move => move.apply point) (value_right a b pb selected))).trans
        ((congrArg (fun move => move.apply ((rule.arity.change pb.right).apply point)) Y.over).trans
          (congrArg (fun move => move.apply point) (rule.index_natural pb.right)).symm))

theorem value_boundary :
    (inclusion (rule.arity.face pb.apex)).thenMap (value a b pb selected) = rule.boundary pb.apex := by
  apply selected.total.hom_ext
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun move => move.apply point.val) (value_left a b pb selected)).trans
      ((congrArg (fun move => move.apply ((rule.arity.guardMap pb.left).apply point)) X.onBoundary).trans
        (congrArg (fun move => move.apply point) (rule.boundary_natural pb.left)).symm)
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun move => move.apply point.val) (value_right a b pb selected)).trans
      ((congrArg (fun move => move.apply ((rule.arity.guardMap pb.right).apply point)) Y.onBoundary).trans
        (congrArg (fun move => move.apply point) (rule.boundary_natural pb.right)).symm)

/-- The paired value has the original prescribed index and boundary. -/
def model : Model rule :=
  ⟨pb.apex, value a b pb selected, value_over a b pb selected, value_boundary a b pb selected⟩

def left : Arrow (model a b pb selected) X := ⟨pb.left, value_left a b pb selected⟩
def right : Arrow (model a b pb selected) Y := ⟨pb.right, value_right a b pb selected⟩

section Universal

variable {T : Model rule} (p : Arrow T X) (q : Arrow T Y) (agrees : p.thenMap a = q.thenMap b)

include agrees in
private theorem old_agrees : C.thenDo p.old a.old = C.thenDo q.old b.old :=
  congrArg Arrow.old agrees

private theorem preservesProjection {V : Model rule} (p : Arrow T V) (leg : C.Hom pb.apex V.old)
    (old : C.Hom T.old pb.apex) (onOld : C.thenDo old leg = p.old)
    (retains : (value a b pb selected).thenMap (carrier.map leg).total.value =
      (rule.arity.change leg).thenMap V.value) :
    (T.value.thenMap (carrier.map old).total.value).thenMap (carrier.map leg).total.value =
      ((rule.arity.change old).thenMap (value a b pb selected)).thenMap (carrier.map leg).total.value := by
  calc
    _ = T.value.thenMap (carrier.map (C.thenDo old leg)).total.value := by
      rw [carrier.map_comp]
      rfl
    _ = T.value.thenMap (carrier.map p.old).total.value := by rw [onOld]
    _ = (rule.arity.change p.old).thenMap V.value := p.preserves
    _ = (rule.arity.change (C.thenDo old leg)).thenMap V.value := by rw [onOld]
    _ = (rule.arity.change old).thenMap ((rule.arity.change leg).thenMap V.value) := by
      rw [rule.arity.change_comp]
      rfl
    _ = _ := by rw [← retains]; rfl

def lift : Arrow T (model a b pb selected) where
  old := pb.lift p.old q.old (old_agrees a b p q agrees)
  preserves := selected.total.hom_ext
    (preservesProjection a b pb selected p pb.left _
      (pb.lift_left p.old q.old (old_agrees a b p q agrees)) (value_left a b pb selected))
    (preservesProjection a b pb selected q pb.right _
      (pb.lift_right p.old q.old (old_agrees a b p q agrees)) (value_right a b pb selected))

theorem lift_left : (lift a b pb selected p q agrees).thenMap (left a b pb selected) = p :=
  Arrow.ext (pb.lift_left p.old q.old (old_agrees a b p q agrees))

theorem lift_right : (lift a b pb selected p q agrees).thenMap (right a b pb selected) = q :=
  Arrow.ext (pb.lift_right p.old q.old (old_agrees a b p q agrees))

theorem lift_unique (other : Arrow T (model a b pb selected))
    (namedLeft : other.thenMap (left a b pb selected) = p)
    (namedRight : other.thenMap (right a b pb selected) = q) :
    other = lift a b pb selected p q agrees :=
  Arrow.ext (pb.unique p.old q.old (old_agrees a b p q agrees) other.old
    (congrArg Arrow.old namedLeft) (congrArg Arrow.old namedRight))

end Universal

/-- Pullbacks of guarded models are created by the chosen prefix pullbacks
    satisfying the selected carrier condition. -/
def chosenPullback : Pullback (D := category rule) a b where
  apex := model a b pb selected
  left := left a b pb selected
  right := right a b pb selected
  square := Arrow.ext pb.square
  lift := lift a b pb selected
  lift_left := lift_left a b pb selected
  lift_right := lift_right a b pb selected
  unique := lift_unique a b pb selected

/-- Another carrier pulled back from the prefix keeps its original preservation
    witness when a guarded value is adjoined. -/
def preservesFurther {nextCarrier : Functor C (SignatureNativeDependentSorts.category B)}
    (additional : Preserved (carrier := nextCarrier) pb) :
    Preserved (carrier := (SignatureNativeGuardedCellModels.forget rule).comp nextCarrier)
      (chosenPullback a b pb selected) :=
  ⟨additional.index, additional.total⟩

variable (rule) {W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
  (covers : HypercoverSystem W)
  (preserves : ∀ {X Y Z : C.Obj} (a : C.Hom X Z) (b : C.Hom Y Z) (covered : W b),
    Preserved (carrier := carrier) (covers.baseChange a b covered).val)

/-- If the specified marked prefix pullbacks are preserved at the selected
    carrier, then the inherited marks give actual guarded hypercovers. -/
def hypercovers : HypercoverSystem (D := category rule) (Marked rule W) where
  identities X := covers.identities X.old
  composition first next := covers.composition first next
  isomorphisms found := found.elim fun inverse =>
    covers.isomorphisms ⟨⟨inverse.inv.old, congrArg Arrow.old inverse.forward_inv,
      congrArg Arrow.old inverse.inv_forward⟩⟩
  baseChange a b covered :=
    let old := covers.baseChange a.old b.old covered
    ⟨chosenPullback a b old.val (preserves a.old b.old covered), old.property⟩

end Guarded

section NativeGuarded

def nativeCarrier (B : Context.{u}) :
    Functor (SignatureNativeDependentSorts.category B) (SignatureNativeDependentSorts.category B) where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

variable {B : Context.{u}} {X Y Z : SignatureNativeDependentSorts.Model B}
  (a : SignatureNativeDependentSorts.Arrow X Z) (b : SignatureNativeDependentSorts.Arrow Y Z)
  (indexWitness : UniformFillers (over := b.index.value) Cofibrations.original)
  (matchingWitness : UniformFillers (over := matchingMap b) Cofibrations.original)

def nativePreserved : Preserved (carrier := nativeCarrier B)
    (SignatureNativeDependentSortPullbacks.chosenPullback a b indexWitness matchingWitness) :=
  ⟨(nativeIndexPullback a b indexWitness matchingWitness).jointlyMonic,
    nativeTotalPullback a b indexWitness matchingWitness⟩

/-- The guarded extension of the actual two-sort model category inherits
    chosen marked pullbacks for every original-face arity and guard rule. -/
def nativeHypercovers (rule : Rule (nativeCarrier B)) :
    HypercoverSystem (D := category rule) (Marked rule SignatureNativeDependentSorts.Marked) :=
  hypercovers rule (SignatureNativeDependentSortPullbacks.hypercovers B) fun a b covered =>
    nativePreserved a b (Classical.choice covered.1) (Classical.choice covered.2)

end NativeGuarded

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCellModelsPullbacks
