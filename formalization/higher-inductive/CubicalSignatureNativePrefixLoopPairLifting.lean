import CubicalSignatureNativePrefixRelativeMapSpaces
import CubicalSignatureNativePrefixLoopAttachment
import CubicalSignatureBrownDenominatorComparison

namespace NatCubical.Glue.Sections.SignatureNativePrefixLoopPairLifting

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRelativeMapSpaces (Product fst tensor Space restrict curry uncurry curry_uncurry curry_restrict curry_parameter)

universe u

noncomputable section

def Mono {S T : Context.{u}} (map : Map S T) : Prop := ∀ d, Function.Injective (@map.apply d)

/-- The parameter-side lifting property for all literal degreewise monos. -/
def LiftsMonos {S T : Context.{u}} (over : Map S T) : Prop :=
  ∀ {K L : Context.{u}} (includeMap : Map K L), Mono includeMap → ∀ (partialMap : Map K S) (base : Map L T),
    partialMap.thenMap over = includeMap.thenMap base →
    ∃ extension : Map L S, includeMap.thenMap extension = partialMap ∧ extension.thenMap over = base

section Union

variable {X Y K L : Context.{u}} (horizontal : Map X Y) (parameter : Map K L)

/-- The actual subpresheaf `(X × L) ∪ (Y × K)` of `Y × L`, retaining
    the ambient coordinates and either image witness. -/
def face : Face (Product Y L) where
  holds point := (∃ x, horizontal.apply x = point.1) ∨ (∃ k, parameter.apply k = point.2)
  stable covers sub := by
    rcases covers with ⟨x, read⟩ | ⟨k, read⟩
    · exact .inl ⟨X.restrict x sub, ((horizontal.natural x sub).symm.trans
        (congrArg (fun point => Y.restrict point sub) read))⟩
    · exact .inr ⟨K.restrict k sub, ((parameter.natural k sub).symm.trans
        (congrArg (fun point => L.restrict point sub) read))⟩

abbrev Union := (face horizontal parameter).context

def inclusion : Map (Union horizontal parameter) (Product Y L) := ⟨Subtype.val, fun _ _ => rfl⟩

theorem inclusionMono : Mono (inclusion horizontal parameter) := by
  intro _ _ _ same
  exact Subtype.ext same

def fromX : Map (Product X L) (Union horizontal parameter) where
  apply point := ⟨(horizontal.apply point.1, point.2), .inl ⟨point.1, rfl⟩⟩
  natural point sub := Subtype.ext (Prod.ext (horizontal.natural point.1 sub) rfl)

def fromK : Map (Product Y K) (Union horizontal parameter) where
  apply point := ⟨(point.1, parameter.apply point.2), .inr ⟨point.2, rfl⟩⟩
  natural point sub := Subtype.ext (Prod.ext rfl (parameter.natural point.2 sub))

variable {E : Context.{u}} (left : Map (Product X L) E) (right : Map (Product Y K) E)
  (fits : (tensor (Map.identityMap X) parameter).thenMap left = (tensor horizontal (Map.identityMap K)).thenMap right)
  (horizontalMono : Mono horizontal) (parameterMono : Mono parameter)

private def together {d : Nat} (point : (Union horizontal parameter).At d) : E.At d := by
  classical
  exact if has : ∃ x, horizontal.apply x = point.val.1 then left.apply (Classical.choose has, point.val.2)
    else right.apply (point.val.1, Classical.choose (point.property.resolve_left has))

include horizontalMono in
private theorem together_left {d : Nat} (point : (Union horizontal parameter).At d) {x : X.At d}
    (same : horizontal.apply x = point.val.1) : together horizontal parameter left right point = left.apply (x, point.val.2) := by
  have has : ∃ x, horizontal.apply x = point.val.1 := ⟨x, same⟩
  unfold together
  rw [dite_eq_left has]
  exact congrArg (fun x => left.apply (x, point.val.2)) (horizontalMono d ((Classical.choose_spec has).trans same.symm))

include parameterMono fits in
private theorem together_right {d : Nat} (point : (Union horizontal parameter).At d) {k : K.At d}
    (same : parameter.apply k = point.val.2) : together horizontal parameter left right point = right.apply (point.val.1, k) := by
  classical
  unfold together
  split
  · rename_i has
    let x := Classical.choose has
    have named : horizontal.apply x = point.val.1 := Classical.choose_spec has
    exact (congrArg (fun key => left.apply (x, key)) same.symm).trans
      ((congrArg (fun map => map.apply (x, k)) fits).trans
        (congrArg (fun site => right.apply (site, k)) named))
  · rename_i missing
    exact congrArg (fun k => right.apply (point.val.1, k))
      (parameterMono d ((Classical.choose_spec (point.property.resolve_left missing)).trans same.symm))

/-- The compatible maps on the two branch products determine one map
    on the literal pushout-product domain, including all mixed restrictions. -/
def glue : Map (Union horizontal parameter) E where
  apply := together horizontal parameter left right
  natural point sub := by
    rcases point.property with ⟨x, eq⟩ | ⟨k, eq⟩
    · have restricted := (horizontal.natural x sub).symm.trans (congrArg (fun a => Y.restrict a sub) eq)
      exact (congrArg (fun value => E.restrict value sub) (together_left horizontal parameter left right horizontalMono point eq)).trans
        ((left.natural (x, point.val.2) sub).trans
          (together_left horizontal parameter left right horizontalMono ((Union horizontal parameter).restrict point sub) restricted).symm)
    · have restricted := (parameter.natural k sub).symm.trans (congrArg (fun a => L.restrict a sub) eq)
      exact (congrArg (fun value => E.restrict value sub) (together_right horizontal parameter left right fits parameterMono point eq)).trans
        ((right.natural (point.val.1, k) sub).trans
          (together_right horizontal parameter left right fits parameterMono ((Union horizontal parameter).restrict point sub) restricted).symm)

theorem glue_left : (fromX horizontal parameter).thenMap (glue horizontal parameter left right fits horizontalMono parameterMono) = left :=
  Map.equal_of_apply_eq fun point => together_left horizontal parameter left right horizontalMono
    ((fromX horizontal parameter).apply point) rfl

theorem glue_right : (fromK horizontal parameter).thenMap (glue horizontal parameter left right fits horizontalMono parameterMono) = right :=
  Map.equal_of_apply_eq fun point => together_right horizontal parameter left right fits parameterMono
    ((fromK horizontal parameter).apply point) rfl

end Union

section Slices

variable {A X Y E : Context.{u}} (overX : Map X A) (overY : Map Y A) (overE : Map E A)
  (replacement : Map X Y) (onBase : replacement.thenMap overY = overX)

/-- The target projection lifts the actual corner of the replacement with
    every parameter mono in the slice over `A`. This is a lifting test
    on products of the original presheaves. -/
def PairLifts : Prop :=
  ∀ {K L : Context.{u}} (parameter : Map K L), Mono parameter →
    ∀ assigned : Map (Union replacement parameter) E,
      assigned.thenMap overE = ((inclusion replacement parameter).thenMap (fst Y L)).thenMap overY →
    ∃ completed : Map (Product Y L) E,
      (inclusion replacement parameter).thenMap completed = assigned ∧ completed.thenMap overE = (fst Y L).thenMap overY

theorem PairLifts.ofMonoLifts (target : LiftsMonos overE) : PairLifts overY overE replacement := by
  intro K L parameter _ assigned square
  exact target (inclusion replacement parameter) (inclusionMono replacement parameter)
    assigned ((fst Y L).thenMap overY) square

/-- Transpose a single lifting square for relative mapping restriction
    to the actual product union, then transpose its extension back. -/
theorem restrictionLift {K L : Context.{u}} (parameter : Map K L)
    (mono : Mono replacement) (parameterMono : Mono parameter)
    (lifts : ∀ assigned : Map (Union replacement parameter) E,
      assigned.thenMap overE = ((inclusion replacement parameter).thenMap (fst Y L)).thenMap overY →
      ∃ completed : Map (Product Y L) E,
      (inclusion replacement parameter).thenMap completed = assigned ∧ completed.thenMap overE = (fst Y L).thenMap overY)
    (specified : Map K (Space overY overE)) (requested : Map L (Space overX overE))
    (commutes : specified.thenMap (restrict overX overE overY replacement onBase) = parameter.thenMap requested) :
    ∃ extension : Map L (Space overY overE), parameter.thenMap extension = specified ∧
      extension.thenMap (restrict overX overE overY replacement onBase) = requested := by
  let old := uncurry overX overE requested
  let wall := uncurry overY overE specified
  have fits : (tensor (Map.identityMap X) parameter).thenMap old.val =
      (tensor replacement (Map.identityMap K)).thenMap wall.val := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun cube : (Space overX overE).At d => cube.val.apply (point.1, genericCube d))
      (congrArg (fun map => map.apply point.2) commutes)).symm
  let assigned := glue replacement parameter old.val wall.val fits mono parameterMono
  have onSlice : assigned.thenMap overE = ((inclusion replacement parameter).thenMap (fst Y L)).thenMap overY := by
    apply Map.equal_of_apply_eq
    intro d site
    rcases site.property with ⟨x, equation⟩ | ⟨k, equation⟩
    · exact (congrArg overE.apply (together_left replacement parameter old.val wall.val mono site equation)).trans
        ((congrArg (fun map => map.apply (x, site.val.2)) old.property).trans
          ((congrArg (fun map => map.apply x) onBase).symm.trans (congrArg overY.apply equation)))
    · exact (congrArg overE.apply (together_right replacement parameter old.val wall.val fits parameterMono site equation)).trans
        (congrArg (fun map => map.apply (site.val.1, k)) wall.property)
  obtain ⟨chosen, onUnion, projection⟩ := lifts assigned onSlice
  let extension : SignatureNativePrefixRelativeMapSpaces.ParameterMap (K := L) overY overE := ⟨chosen, projection⟩
  refine ⟨curry overY overE extension, ?_, ?_⟩
  · have actual : (tensor (Map.identityMap Y) parameter).thenMap chosen = wall.val :=
      (congrArg (fromK replacement parameter).thenMap onUnion).trans
        (glue_right replacement parameter old.val wall.val fits mono parameterMono)
    exact (curry_parameter overY overE parameter extension).trans
      ((congrArg (curry overY overE) (Subtype.ext actual)).trans (curry_uncurry overY overE specified))
  · have actual : (tensor replacement (Map.identityMap L)).thenMap chosen = old.val :=
      (congrArg (fromX replacement parameter).thenMap onUnion).trans
        (glue_left replacement parameter old.val wall.val fits mono parameterMono)
    exact (curry_restrict overX overE overY replacement onBase extension).trans
      ((congrArg (curry overX overE) (Subtype.ext actual)).trans (curry_uncurry overX overE requested))

/-- Uniform product-union lifting gives lifts of mapping restriction
    against all parameter monos. -/
theorem restrictionLifts (mono : Mono replacement) (lifts : PairLifts overY overE replacement) :
    LiftsMonos (restrict overX overE overY replacement onBase) :=
  fun parameter parameterMono => restrictionLift overX overY overE replacement onBase parameter mono parameterMono
    (lifts parameter parameterMono)

end Slices

end
end NatCubical.Glue.Sections.SignatureNativePrefixLoopPairLifting
