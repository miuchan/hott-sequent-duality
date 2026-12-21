import CubicalSignatureNativePrefixExactExpressions
import CubicalSignatureNativePrefixRecursiveCellStep

namespace NatCubical.Glue.Sections.SignatureNativePrefixArityMonomorphisms

open SignatureIdentityCompiler (Context)
open BoundSides (CubeSub)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism indices totals external)
open SignatureNativePrefixArityLimits (pathShape product pullback)
open SignatureNativePrefixTables (tabulate)
open SignatureNativeArityMotionTables (Tables mapTables)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixRecursiveCellStep (ExactOverlap exact_of_pullback)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativeGuardedCellFilling (faceContext pullFace inclusion)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

section Presheaf

variable {A B : Context.{u}}

namespace FaceChange

def forget (face : Face A) : Map face.context A := ⟨Subtype.val, fun _ _ => rfl⟩

theorem forget_mono (face : Face A) : Mono (forget face) :=
  fun _ _ _ same => Subtype.ext same

variable (before : Face A) (after : Face B) (move : Map A B)
  (preserves : ∀ {d : Nat} (point : A.At d), before.holds point → after.holds (move.apply point))

/-- A comparison preserving the original face restricts to the literal
    inclusion of guarded probes over its actual ambient map. -/
def restrict : Map before.context after.context where
  apply point := ⟨move.apply point.val, preserves point.val point.property⟩
  natural point sub := Subtype.ext (move.natural point.val sub)

theorem square :
    (restrict before after move preserves).thenMap (forget after) = (forget before).thenMap move :=
  rfl

theorem restrict_mono (mono : Mono move) : Mono (restrict before after move preserves) :=
  fun d _ _ same => Subtype.ext (mono d (congrArg Subtype.val same))

variable (reflects : ∀ {d : Nat} (point : A.At d), after.holds (move.apply point) → before.holds point)

include reflects in
private def retain : Map (move.pullback (forget after)) before.context where
  apply point := ⟨point.val.2, reflects point.val.2 (point.property.symm ▸ point.val.1.property)⟩
  natural _ _ := Subtype.ext rfl

/-- Reflection of actual face membership gives the full presheaf pullback
    of the guard square, whether or not the ambient comparison is monic. -/
def cartesian : TotalPullback (forget after) move (restrict before after move preserves) (forget before) where
  square := square before after move preserves
  unpack := retain before after move reflects
  unpack_left := Map.equal_of_apply_eq fun point => Subtype.ext point.property
  unpack_right := rfl
  unpack_pair _ := rfl

/-- Reflection is precisely the missing condition if the guard varies.
    Forward preservation alone need not give an overlap pullback. -/
theorem cartesian_iff :
    Nonempty (TotalPullback (forget after) move (restrict before after move preserves) (forget before)) ↔
      ∀ {d : Nat} (point : A.At d), after.holds (move.apply point) → before.holds point := by
  constructor
  · rintro ⟨pull⟩ d point marked
    let edges : (move.pullback (forget after)).At d := ⟨(⟨move.apply point, marked⟩, point), rfl⟩
    have same : (pull.unpack.apply edges).val = point :=
      congrArg (fun map => map.apply edges) pull.unpack_right
    exact same ▸ (pull.unpack.apply edges).property
  · intro reflects
    exact ⟨cartesian before after move preserves reflects⟩

end FaceChange

section Table

variable {K Q : Context.{u}} (q : Map Q K) {before : Map A Q} {after : Map B Q}
  (move : Map A B) (over : move.thenMap after = before)

private theorem slot_eq {d e : Nat} {first next : (Tables q after).At d}
    (same : first = next) (sub : CubeSub d e) (slot : Q.At e)
    (before : q.apply slot = K.restrict first.1 sub) (after : q.apply slot = K.restrict next.1 sub) :
    first.2.apply sub slot before = next.2.apply sub slot after := by
  subst next
  rfl

/-- Postcomposition with a degreewise mono is monic on actual dependent
    tables. Each probe is compared at its original fixed external slot. -/
theorem mapTables_mono (mono : Mono move) : Mono (mapTables q move over) := by
  intro d first next same
  rcases first with ⟨firstParam, firstTable⟩
  rcases next with ⟨nextParam, nextTable⟩
  have equalParam : firstParam = nextParam := congrArg Sigma.fst same
  subst nextParam
  exact Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext fun {e} sub slot fits =>
    mono e (slot_eq q same sub slot fits fits)))

end Table
end Presheaf

section Native

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {X Y : C.Obj} (f : C.Hom X Y)

theorem fixed_mono (K : Context.{u}) : Mono ((external P K).change f) :=
  fun _ _ _ same => same

theorem path_mono {A : Shape P} (mono : Mono (A.change f)) : Mono ((pathShape A).change f) :=
  fun d _ _ same => mono (d + 1) same

theorem product_mono {J : Type u} (part : J → Shape P) (mono : ∀ j, Mono ((part j).change f)) :
    Mono ((product part).change f) :=
  fun d _ _ same => funext fun j => mono j d (congrFun same j)

theorem pullback_mono {L R T : Shape P} (left : Morphism L T) (right : Morphism R T)
    (monoLeft : Mono (L.change f)) (monoRight : Mono (R.change f)) : Mono ((pullback left right).change f) := by
  intro d before after named
  exact Subtype.ext (Prod.ext (monoLeft d (congrArg (fun point => point.val.1) named))
    (monoRight d (congrArg (fun point => point.val.2) named)))

theorem table_mono {Q : Context.{u}} (q : Map Q K) {A : Shape P} (coordinate : Morphism A (external P Q))
    (mono : Mono (A.change f)) : Mono ((tabulate q coordinate).change f) :=
  mapTables_mono q (A.change f) (coordinate.natural f).symm mono

theorem guard_mono {A : Shape P} (parameter : Morphism A (external P K))
    (face : CofibrantParameterFace Cofibrations.original K) (mono : Mono (A.change f)) :
    Mono ((guardShape A parameter face).change f) :=
  fun d _ _ same => Subtype.ext (mono d (congrArg Subtype.val same))

/-- Every actual generated arity preserves an incoming mono on both
    active carriers. Finiteness is unnecessary, including for tables. -/
theorem generated_mono {A : Shape P} (tree : Generated P A)
    (indexMono : Mono ((indices P).change f)) (totalMono : Mono ((totals P).change f)) : Mono (A.change f) := by
  induction tree with
  | index => exact indexMono
  | total => exact totalMono
  | fixed K => exact fixed_mono (P := P) f K
  | paths _ ih => exact path_mono f ih
  | products part _ ih => exact product_mono f part ih
  | compatible left right _ _ _ ihL ihR _ => exact pullback_mono f left right ihL ihR
  | table q coordinate _ ih => exact table_mono f q coordinate ih
  | guard parameter face _ ih => exact guard_mono f parameter face ih

section FixedGuard

variable {A : Shape P} (parameter : Morphism A (external P K))
   (face : CofibrantParameterFace Cofibrations.original K)

private def sourceFace := SignatureNativeGuardedCellFilling.support (pullFace face (parameter.map X))
private def targetFace := SignatureNativeGuardedCellFilling.support (pullFace face (parameter.map Y))

/-- The actual pulled face extent is unchanged on a strict carrier map,
    and hence so is membership after every cubical substitution. -/
theorem extent_exact {d : Nat} (point : (A.space X).At d) :
    (pullFace face (parameter.map Y)).extent ((A.change f).apply point) =
      (pullFace face (parameter.map X)).extent point :=
  (congrArg (fun (map : Map (A.space X) K) => face.extent (map.apply point)) (parameter.natural f)).symm

private theorem guard_prop {d : Nat} (point : (A.space X).At d) :
    (sourceFace (X := X) parameter face).holds point ↔
      (targetFace (Y := Y) parameter face).holds ((A.change f).apply point) :=
  Iff.of_eq (congrArg (fun extent => extent.holds CubeSub.identity) (extent_exact f parameter face point).symm)

/-- The actual guard included in a generated input has a Cartesian
    comparison over any old-model arrow. -/
def guardCartesian :
    TotalPullback ((guardInclusion A parameter face).map Y) (A.change f)
      ((guardShape A parameter face).change f) ((guardInclusion A parameter face).map X) :=
  FaceChange.cartesian (sourceFace (X := X) parameter face) (targetFace (Y := Y) parameter face) (A.change f)
    (fun point => (guard_prop f parameter face point).mp) (fun point => (guard_prop f parameter face point).mpr)

theorem guardExactOverlap :
    ExactOverlap ((guardInclusion A parameter face).map Y) (A.change f)
      ((guardShape A parameter face).change f) ((guardInclusion A parameter face).map X) :=
  exact_of_pullback _ _ _ _ (guardCartesian f parameter face)

end FixedGuard
end Native
end
end NatCubical.Glue.Sections.SignatureNativePrefixArityMonomorphisms
