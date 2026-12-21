import CubicalSignatureNativePrefixUniverseModels
import CubicalSignatureNativePrefixExternalBindings
import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativePrefixUniversePullbacks

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow category matchingTarget matchingMap)
open SignatureNativePrefixExternalBindings (reindexIso)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (pullbackKan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u x y v

noncomputable section

private def thenIso {A D E : Presheaf.{v}} (first : Iso A D) (next : Iso D E) : Iso A E where
  forward := first.forward.thenMap next.forward
  backward := next.backward.thenMap first.backward
  backward_forward point :=
    (congrArg first.backward.apply (next.backward_forward (first.forward.apply point))).trans (first.backward_forward point)
  forward_backward point :=
    (congrArg next.forward.apply (first.forward_backward (next.backward.apply point))).trans (next.forward_backward point)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {arity : Shape P}

section Matching

variable {Y Z : Model arity} (b : Arrow Y Z)

private abbrev MatchFibre {d : Nat} (point : (matchingTarget b).At d) :=
  {member : Y.family.family.fibre point.val.2 // b.value.value.apply ⟨point.val.2, member⟩ = point.val.1}

private theorem fibre_heq {d : Nat} {s t : (matchingTarget b).At d} (same : s = t)
    {first : MatchFibre b s} {next : MatchFibre b t} (values : HEq first.val next.val) : HEq first next := by
  cases same
  exact heq_of_eq (Subtype.ext (eq_of_heq values))

/-- The matching map of a small family has a small displayed fibre at every actual request. -/
def matchingDisplay : Displayed.{u+1,u} (matchingTarget b) where
  fibre := MatchFibre b
  restrict {_ _ point} value sub := ⟨Y.family.family.restrict value.val sub,
    (b.value.value.natural ⟨point.val.2, value.val⟩ sub).symm.trans
      (congrArg (fun result => Z.total.restrict result sub) value.property)⟩
  identity {_ point} value := fibre_heq b ((matchingTarget b).identity point) (Y.family.family.identity value.val)
  compose {_ _ _ point} value first next := fibre_heq b ((matchingTarget b).compose point first next)
    (Y.family.family.compose value.val first next)
  congruent {_ _ point} value _ _ same := fibre_heq b ((matchingTarget b).congruent point same)
    (Y.family.family.congruent value.val same)

/-- Packing this matching display retains the actual source member, with no change of code. -/
def matchingIso : Iso (matchingDisplay b).total Y.total where
  forward := ⟨fun point => ⟨point.1.val.2, point.2.val⟩, fun _ _ => rfl⟩
  backward := ⟨fun point => ⟨(matchingMap b).apply point, ⟨point.2, rfl⟩⟩,
    fun point sub => Sigma.ext ((matchingMap b).natural point sub)
      (fibre_heq b ((matchingMap b).natural point sub) HEq.rfl)⟩
  backward_forward point := by
    have request : (matchingMap b).apply ⟨point.1.val.2, point.2.val⟩ = point.1 :=
      Subtype.ext (Prod.ext point.2.property rfl)
    exact Sigma.ext request (fibre_heq b request HEq.rfl)
  forward_backward _ := rfl

theorem matchingIso_projects :
    (matchingIso b).forward.thenMap (matchingMap b) = (matchingDisplay b).projection :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext point.2.property rfl)

def matchingFamily (chosen : Kan Cofibrations.original (matchingMap b)) : Fibrant.{u+1,u} (matchingTarget b) :=
  ⟨matchingDisplay b, (matchingIso b).readKan (matchingDisplay b).projection chosen⟩

end Matching

section Build

variable {X Y Z : Model arity} (a : Arrow X Z) (b : Arrow Y Z)
  (old : Pullback (D := C) a.old b.old) (chosen : Kan Cofibrations.original (matchingMap b))

abbrev SourceFamily := X.family.reindex (arity.change old.left)

abbrev LeftTarget := (arity.change old.left).pullback X.projection

private def swapLeft : Iso (X.projection.pullback (arity.change old.left)) (LeftTarget a b old) where
  forward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩
  backward := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

def sourceIso : Iso (SourceFamily a b old).family.total (LeftTarget a b old) :=
  thenIso (reindexIso X.family (arity.change old.left)).symm (swapLeft a b old)

/-- The left matching constraint is obtained by restricting the original one
    to the two chosen projections in the old prefix. -/
def request : Map (LeftTarget a b old) (matchingTarget b) where
  apply point := ⟨(a.value.value.apply point.val.1, (arity.change old.right).apply point.val.2),
    ((congrArg (fun map => map.apply point.val.2) (arity.change_comp old.right b.old)).symm.trans
      ((congrArg (fun move => (arity.change move).apply point.val.2) old.square).symm.trans
        ((congrArg (fun map => map.apply point.val.2) (arity.change_comp old.left a.old)).trans
          ((congrArg (arity.change a.old).apply point.property).trans (a.value.over point.val.1).symm))))⟩
  natural point sub := Subtype.ext (Prod.ext (a.value.value.natural point.val.1 sub)
    ((arity.change old.right).natural point.val.2 sub))

abbrev overSource := (sourceIso a b old).forward.thenMap (request a b old)
abbrev SecondFamily := (matchingFamily b chosen).reindex (overSource a b old)

/-- The new small family is a dependent sum over the actual old pullback arity,
    taking the original matching fibre after base change. -/
def model : Model arity :=
  ⟨old.apex, (SourceFamily a b old).sigma (SecondFamily a b old chosen)⟩

private def sigmaIso : Iso (model a b old chosen).total (SecondFamily a b old chosen).family.total where
  forward := ((SourceFamily a b old).family.sigmaNested (SecondFamily a b old chosen).family).value
  backward := ⟨fun point => ⟨point.1.1, ⟨point.1.2, point.2⟩⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

abbrev Literal := (matchingMap b).pullback (request a b old)

private def pullIso : Iso
    ((matchingFamily b chosen).family.projection.pullback (overSource a b old)) (Literal a b old) where
  forward := ⟨fun point => ⟨((sourceIso a b old).forward.apply point.val.1, (matchingIso b).forward.apply point.val.2),
    (congrArg (fun map => map.apply point.val.2) (matchingIso_projects b)).trans point.property⟩,
    fun point sub => Subtype.ext (Prod.ext ((sourceIso a b old).forward.natural point.val.1 sub)
      ((matchingIso b).forward.natural point.val.2 sub))⟩
  backward := ⟨fun point => ⟨((sourceIso a b old).backward.apply point.val.1, (matchingIso b).backward.apply point.val.2),
    point.property.trans
      (congrArg (request a b old).apply ((sourceIso a b old).forward_backward point.val.1)).symm⟩,
    fun point sub => Subtype.ext (Prod.ext ((sourceIso a b old).backward.natural point.val.1 sub)
      ((matchingIso b).backward.natural point.val.2 sub))⟩
  backward_forward point := Subtype.ext (Prod.ext ((sourceIso a b old).backward_forward point.val.1)
    ((matchingIso b).backward_forward point.val.2))
  forward_backward point := Subtype.ext (Prod.ext ((sourceIso a b old).forward_backward point.val.1)
    ((matchingIso b).forward_backward point.val.2))

/-- The chosen small model has exactly the literal relative matching pullback of whole cubes. -/
def literalIso : Iso (model a b old chosen).total (Literal a b old) :=
  thenIso (thenIso (sigmaIso a b old chosen)
    (reindexIso (matchingFamily b chosen) (overSource a b old)).symm) (pullIso a b old chosen)

theorem literal_index {d : Nat} (point : (model a b old chosen).total.At d) :
    ((literalIso a b old chosen).forward.apply point).val.1.val.2 = point.1 :=
  rfl

def left : Arrow (model a b old chosen) X where
  old := old.left
  value := ⟨⟨fun point => ((literalIso a b old chosen).forward.apply point).val.1.val.1,
    fun point sub => congrArg (fun data => data.val.1.val.1) ((literalIso a b old chosen).forward.natural point sub)⟩,
    fun point => ((literalIso a b old chosen).forward.apply point).val.1.property.symm⟩

def right : Arrow (model a b old chosen) Y where
  old := old.right
  value := ⟨((literalIso a b old chosen).forward.thenMap ((matchingMap b).pullbackForget (request a b old))),
    fun point => congrArg (fun data => data.val.2) ((literalIso a b old chosen).forward.apply point).property⟩

theorem left_matching :
    (literalIso a b old chosen).over (matchingMap (left a b old chosen)) =
      (matchingMap b).pullbackProjection (request a b old) :=
  Map.equal_of_apply_eq fun point => congrArg (fun data => data.val.1)
    ((literalIso a b old chosen).forward_backward point)

/-- The chosen left relative matching operation is the original pullback Kan operation. -/
def leftKan : Kan Cofibrations.original (matchingMap (left a b old chosen)) :=
  (literalIso a b old chosen).readKan (matchingMap (left a b old chosen))
    (cast (congrArg (Kan Cofibrations.original) (left_matching a b old chosen).symm)
      (pullbackKan (matchingMap b) (request a b old) chosen))

def leftUniform (marked : UniformFillers (over := matchingMap b) Cofibrations.original) :
    UniformFillers (over := matchingMap (left a b old chosen)) Cofibrations.original :=
  UniformFillers.retract (larger := (matchingMap b).pullbackProjection (request a b old)) {
    intoDomain := (literalIso a b old chosen).forward
    backDomain := (literalIso a b old chosen).backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := fun point => congrArg (fun map => map.apply point) (left_matching a b old chosen)
    domainCancel := (literalIso a b old chosen).backward_forward
    baseCancel _ := rfl } (marked.pullback (request a b old))

theorem square : (left a b old chosen).thenMap a = (right a b old chosen).thenMap b :=
  Arrow.ext old.square (Map.equal_of_apply_eq fun point =>
    (congrArg (fun data => data.val.1) ((literalIso a b old chosen).forward.apply point).property).symm)

section Probe

/-- An actual probe of the new family consists of the named old arity
    and the two compatible total values over its projections. -/
structure Components (Q : Presheaf.{v}) where
  index : Map Q (arity.space old.apex)
  first : Map Q X.total
  next : Map Q Y.total
  first_over : first.thenMap X.projection = index.thenMap (arity.change old.left)
  next_over : next.thenMap Y.projection = index.thenMap (arity.change old.right)
  agrees : first.thenMap a.value.value = next.thenMap b.value.value

variable {Q : Presheaf.{v}} (inputs : Components a b old Q)

private def nameLiteral : Map Q (Literal a b old) where
  apply point := ⟨(⟨(inputs.first.apply point, inputs.index.apply point),
      (congrArg (fun map => map.apply point) inputs.first_over).symm⟩, inputs.next.apply point),
    Subtype.ext (Prod.ext (congrArg (fun map => map.apply point) inputs.agrees).symm
      (congrArg (fun map => map.apply point) inputs.next_over))⟩
  natural point sub := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext (inputs.first.natural point sub) (inputs.index.natural point sub))) (inputs.next.natural point sub))

def assemble : Map Q (model a b old chosen).total :=
  (nameLiteral a b old inputs).thenMap (literalIso a b old chosen).backward

theorem assemble_index : (assemble a b old chosen inputs).thenMap (model a b old chosen).projection = inputs.index :=
  Map.equal_of_apply_eq fun point => congrArg (fun data => data.val.1.val.2)
    ((literalIso a b old chosen).forward_backward ((nameLiteral a b old inputs).apply point))

theorem assemble_left : (assemble a b old chosen inputs).thenMap (left a b old chosen).value.value = inputs.first :=
  Map.equal_of_apply_eq fun point => congrArg (fun data => data.val.1.val.1)
    ((literalIso a b old chosen).forward_backward ((nameLiteral a b old inputs).apply point))

theorem assemble_right : (assemble a b old chosen inputs).thenMap (right a b old chosen).value.value = inputs.next :=
  Map.equal_of_apply_eq fun point => congrArg (fun data => data.val.2)
    ((literalIso a b old chosen).forward_backward ((nameLiteral a b old inputs).apply point))

theorem ext_at {d : Nat} {first next : (model a b old chosen).total.At d}
    (atIndex : first.1 = next.1)
    (atLeft : (left a b old chosen).value.value.apply first = (left a b old chosen).value.value.apply next)
    (atRight : (right a b old chosen).value.value.apply first = (right a b old chosen).value.value.apply next) : first = next :=
  ((literalIso a b old chosen).backward_forward first).symm.trans
    ((congrArg (literalIso a b old chosen).backward.apply
        (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext atLeft atIndex)) atRight))).trans
      ((literalIso a b old chosen).backward_forward next))

end Probe

section Universal

variable {T : Model arity} (p : Arrow T X) (q : Arrow T Y) (agrees : p.thenMap a = q.thenMap b)

private abbrev old_agrees : C.thenDo p.old a.old = C.thenDo q.old b.old := congrArg Arrow.old agrees

private abbrev oldLift := old.lift p.old q.old (old_agrees a b p q agrees)

private def cone : Components a b old T.total where
  index := T.projection.thenMap (arity.change (oldLift a b old p q agrees))
  first := p.value.value
  next := q.value.value
  first_over := Map.equal_of_apply_eq fun point => (p.value.over point).trans
    (congrArg (fun map => map.apply (T.projection.apply point))
      ((congrArg (fun move => arity.change move) (old.lift_left p.old q.old (old_agrees a b p q agrees)).symm).trans
        (arity.change_comp (oldLift a b old p q agrees) old.left)))
  next_over := Map.equal_of_apply_eq fun point => (q.value.over point).trans
    (congrArg (fun map => map.apply (T.projection.apply point))
      ((congrArg (fun move => arity.change move) (old.lift_right p.old q.old (old_agrees a b p q agrees)).symm).trans
        (arity.change_comp (oldLift a b old p q agrees) old.right)))
  agrees := congrArg (fun arrow : Arrow T Z => arrow.value.value) agrees

def lift : Arrow T (model a b old chosen) :=
  ⟨oldLift a b old p q agrees, ⟨assemble a b old chosen (cone a b old p q agrees), fun point =>
    congrArg (fun map => map.apply point) (assemble_index a b old chosen (cone a b old p q agrees))⟩⟩

theorem lift_left : (lift a b old chosen p q agrees).thenMap (left a b old chosen) = p :=
  Arrow.ext (old.lift_left p.old q.old (old_agrees a b p q agrees)) (assemble_left a b old chosen (cone a b old p q agrees))

theorem lift_right : (lift a b old chosen p q agrees).thenMap (right a b old chosen) = q :=
  Arrow.ext (old.lift_right p.old q.old (old_agrees a b p q agrees)) (assemble_right a b old chosen (cone a b old p q agrees))

theorem lift_unique (other : Arrow T (model a b old chosen))
    (readsLeft : other.thenMap (left a b old chosen) = p) (readsRight : other.thenMap (right a b old chosen) = q) :
    other = lift a b old chosen p q agrees := by
  have oldSame := old.unique p.old q.old (old_agrees a b p q agrees) other.old
    (congrArg Arrow.old readsLeft) (congrArg Arrow.old readsRight)
  apply Arrow.ext oldSame
  apply Map.equal_of_apply_eq
  intro d point
  exact ext_at a b old chosen
    ((other.value.over point).trans ((congrArg (fun arrow => (arity.change arrow).apply (T.projection.apply point)) oldSame).trans
      ((lift a b old chosen p q agrees).value.over point).symm))
    (congrArg (fun arrow : Arrow T X => arrow.value.value.apply point) (readsLeft.trans (lift_left a b old chosen p q agrees).symm))
    (congrArg (fun arrow : Arrow T Y => arrow.value.value.apply point) (readsRight.trans (lift_right a b old chosen p q agrees).symm))

end Universal

/-- The chosen old cone is retained by the categorical pullback. -/
def chosenPullback : Pullback (D := category arity) a b where
  apex := model a b old chosen
  left := left a b old chosen
  right := right a b old chosen
  square := square a b old chosen
  lift := lift a b old chosen
  lift_left := lift_left a b old chosen
  lift_right := lift_right a b old chosen
  unique := lift_unique a b old chosen

section Absolute

variable (arityPb : TotalPullback (arity.change a.old) (arity.change b.old)
  (arity.change old.left) (arity.change old.right))

abbrev LiteralTotals := b.value.value.pullback a.value.value

private abbrev firstRawBase := (b.value.value.pullbackProjection a.value.value).thenMap X.projection
private abbrev nextRawBase := (b.value.value.pullbackForget a.value.value).thenMap Y.projection

private theorem absolute_agrees :
    (firstRawBase a b).thenMap (arity.change a.old) = (nextRawBase a b).thenMap (arity.change b.old) :=
  Map.equal_of_apply_eq fun point => (a.value.over point.val.1).symm.trans
    ((congrArg Z.projection.apply point.property.symm).trans (b.value.over point.val.2))

private def absoluteInputs : Components a b old (LiteralTotals a b) where
  index := arityPb.lift (firstRawBase a b) (nextRawBase a b) (absolute_agrees a b)
  first := b.value.value.pullbackProjection a.value.value
  next := b.value.value.pullbackForget a.value.value
  first_over := (arityPb.lift_left (firstRawBase a b) (nextRawBase a b) (absolute_agrees a b)).symm
  next_over := (arityPb.lift_right (firstRawBase a b) (nextRawBase a b) (absolute_agrees a b)).symm
  agrees := Map.equal_of_apply_eq fun point => point.property.symm

/-- When the earlier arity cone is literal, the new total cone is a
    genuine presheaf pullback at every generalized probe. -/
def presheafTotal : TotalPullback a.value.value b.value.value
    (left a b old chosen).value.value (right a b old chosen).value.value where
  square := congrArg (fun move : Arrow (model a b old chosen) Z => move.value.value) (square a b old chosen)
  unpack := assemble a b old chosen (absoluteInputs a b old arityPb)
  unpack_left := assemble_left a b old chosen (absoluteInputs a b old arityPb)
  unpack_right := assemble_right a b old chosen (absoluteInputs a b old arityPb)
  unpack_pair point := by
    let pair : (LiteralTotals a b).At _ := ⟨((left a b old chosen).value.value.apply point,
      (right a b old chosen).value.value.apply point),
      (congrArg (fun move : Arrow (model a b old chosen) Z => move.value.value.apply point) (square a b old chosen)).symm⟩
    let inputs := absoluteInputs a b old arityPb
    have projected := congrArg (fun move => move.apply pair) (assemble_index a b old chosen inputs)
    refine ext_at a b old chosen ?_
      (congrArg (fun move => move.apply pair) (assemble_left a b old chosen inputs))
      (congrArg (fun move => move.apply pair) (assemble_right a b old chosen inputs))
    apply arityPb.ext_at
    · exact (congrArg (arity.change old.left).apply projected).trans
        ((congrArg (fun move => move.apply pair)
          (arityPb.lift_left (firstRawBase a b) (nextRawBase a b) (absolute_agrees a b))).trans
          ((left a b old chosen).value.over point))
    · exact (congrArg (arity.change old.right).apply projected).trans
        ((congrArg (fun move => move.apply pair)
          (arityPb.lift_right (firstRawBase a b) (nextRawBase a b) (absolute_agrees a b))).trans
          ((right a b old chosen).value.over point))

end Absolute

end Build

end
end NatCubical.Glue.Sections.SignatureNativePrefixUniversePullbacks
