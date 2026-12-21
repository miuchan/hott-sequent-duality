import CubicalSignatureNativePrefixTables
import CubicalPresheafLineExtension

namespace NatCubical.Glue.Sections.SignatureNativeGuardTabulationUnits

open BoundSides (CubeSub)
open DependentProduct (Section evaluate evaluate_natural)
open FibreAxes (specialize lift_specialize_exterior)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixTables (tabulate)
open SignatureNativeArityMotionTables (Tables)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B K Q : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (q : Map Q K) (mono : ∀ {d}, Function.Injective (q.apply (d := d)))
  (coordinate : Morphism S (external P Q))

/-- Along a monic external profile, the table of a given value is made
of its literal restrictions. Each generalized slot must be the same
generalized coordinate as that of the restricted value. -/
def nameSection (X : C.Obj) {d : Nat} (point : (S.space X).At d) :
    Section q (coordinate.map X) (q.apply ((coordinate.map X).apply point)) where
  apply sub _ _ := (S.space X).restrict point sub
  atArgument sub _ named := mono ((congrArg q.apply ((coordinate.map X).natural point sub)).symm.trans
    ((q.natural ((coordinate.map X).apply point) sub).symm.trans named.symm))
  natural sub _ _ next _ := (S.space X).compose point sub next
  congruent same _ _ _ := (S.space X).congruent point same

private def nameMap (X : C.Obj) : Map (S.space X) ((tabulate q coordinate).space X) where
  apply point := ⟨q.apply ((coordinate.map X).apply point), nameSection q (@mono) coordinate X point⟩
  natural point sub := by
    have same := (q.natural ((coordinate.map X).apply point) sub).trans
      (congrArg q.apply ((coordinate.map X).natural point sub))
    exact Sigma.ext same (Section.dependent_ext same fun probe _ _ _ => ((S.space X).compose point sub probe).symm)

/-- The table of a value moves using the full motion of that value. -/
def name : Morphism S (tabulate q coordinate) where
  map := nameMap q (@mono) coordinate
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    have same := congrArg (fun map => q.apply (map.apply point)) (coordinate.natural f)
    refine Sigma.ext same (Section.dependent_ext same ?_)
    intro e probe _ _ _
    exact ((S.change f).natural point probe).symm
  preserves {_ Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    have same : K.restrict (q.apply ((coordinate.map (P f).apex).apply point)) CubeSub.weaken =
        q.apply ((coordinate.map Y).apply ((S.motion f).apply point)) :=
      (q.natural ((coordinate.map (P f).apex).apply point) CubeSub.weaken).trans
        (congrArg (fun map => q.apply (map.apply point)) (coordinate.preserves f))
    refine Sigma.ext same (Section.dependent_ext same ?_)
    intro e sub position before after
    let line := (S.motion f).apply point
    let old := exteriorMap sub
    let tick := specialize (sub 0)
    change (S.space Y).restrict ((S.motion f).apply ((S.space (P f).apex).restrict point old)) tick =
      (S.space Y).restrict line sub
    exact (congrArg (fun value => (S.space Y).restrict value tick) ((S.motion f).natural point old).symm).trans
      (((S.space Y).compose line old.lift tick).trans
        (congrArg ((S.space Y).restrict line) (lift_specialize_exterior sub)))

theorem named_reads (X : C.Obj) {d : Nat} (point : (S.space X).At d) (position : Q.At d)
    (fit : q.apply position = (((name q (@mono) coordinate).map X).apply point).1) :
    evaluate (((name q (@mono) coordinate).map X).apply point) position fit = point :=
  (S.space X).identity point

private theorem identity_equivalent {d e : Nat} (sub : CubeSub d e) :
    CubeEquivalent (sub.thenDo CubeSub.identity) sub :=
  fun axis valuation => congrArg (fun (map : CubeSub d e) => (map axis).erase.eval valuation) (cube_right_identity sub)

/-- Once the root external slot is present, its value determines the
whole table, by naturality and monicity at every restricted slot. -/
theorem name_evaluation (X : C.Obj) {d : Nat} (table : ((tabulate q coordinate).space X).At d)
    (position : Q.At d) (fit : q.apply position = table.1) :
    ((name q (@mono) coordinate).map X).apply (evaluate table position fit) = table := by
  let value := evaluate table position fit
  have atSlot : (coordinate.map X).apply value = position := DependentProduct.evaluate_at table position fit
  have same : q.apply ((coordinate.map X).apply value) = table.1 := (congrArg q.apply atSlot).trans fit
  refine Sigma.ext same (Section.dependent_ext same ?_)
  intro e sub indexed _ present
  have restricted : q.apply (Q.restrict position sub) = K.restrict table.1 sub :=
    (q.natural position sub).symm.trans (congrArg (fun cube => K.restrict cube sub) fit)
  have one := evaluate_natural table position fit sub restricted
  have two : Q.restrict position sub = indexed := mono (restricted.trans present.symm)
  exact one.trans ((DependentProduct.evaluate_eq rfl two restricted present).trans
    (table.2.congruent (identity_equivalent sub) indexed _ present))

end
end NatCubical.Glue.Sections.SignatureNativeGuardTabulationUnits
