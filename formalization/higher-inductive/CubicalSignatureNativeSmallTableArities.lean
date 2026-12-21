import CubicalSignatureNativeRelativeKanSmallness
import CubicalSignatureNativeGuardResolutionExtension

namespace NatCubical.Glue.Sections.SignatureNativeSmallTableArities

open BoundSides (CubeSub)
open DependentProduct (Section displayed)
open SignatureNativeArityMotionTables (Tables)
open SignatureNativeRelativeKanSmallness (Small SmallAt)

universe s u v w

noncomputable section

/-- The size of an actual dependent sum is bounded using a chosen name
    for its first projection and a name in that particular fibre. -/
theorem sigma_small {α : Type u} {β : α → Type v}
    (base : SmallAt.{s,u} α) (fibres : ∀ a, SmallAt.{s,v} (β a)) :
    SmallAt.{s,max u v} (Sigma β) := by
  let B := Classical.choice base
  let F (point : B.names) := Classical.choice (fibres (B.read point))
  refine ⟨⟨(Σ p : B.names, (F p).names), fun point => ⟨B.read point.1, (F point.1).read point.2⟩, ?_⟩⟩
  rintro ⟨a, value⟩
  obtain ⟨point, rfl⟩ := B.covers a
  obtain ⟨member, reads⟩ := (F point).covers value
  exact ⟨⟨point, member⟩, congrArg (Sigma.mk (B.read point)) reads⟩

section Sections

variable {K : Presheaf.{u}} {Q : Presheaf.{v}} {A : Presheaf.{w}}
  (q : Map Q K) (a : Map A Q)

abbrev FibreSmall : Prop := ∀ {e : Nat} (slot : Q.At e),
  SmallAt.{s,w} {value : A.At e // a.apply value = slot}

theorem fibres_small_of_total (values : Small.{s} A) : FibreSmall.{s} a :=
  fun {e} _ => SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same) (values e)

/-- A section needs names only for the slots actually over its
    generalized restrictions. It can have a small domain even when the
    whole external family or whole parameter space is large. -/
abbrev SlotsSmall {d : Nat} (k : K.At d) : Prop := ∀ {e : Nat} (sub : CubeSub d e),
  SmallAt.{s,v} {slot : Q.At e // q.apply slot = K.restrict k sub}

theorem slots_small_of_total {d : Nat} (k : K.At d) (slots : Small.{s} Q) :
    SlotsSmall.{s} q k :=
  fun {e} _ => SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same) (slots e)

theorem slots_small_of_monic {d : Nat} (k : K.At d)
    (monic : ∀ {e : Nat}, Function.Injective (@q.apply e)) : SlotsSmall.{s} q k := by
  intro e sub
  let unit := PUnit.{s+1}
  have small : SmallAt.{s,s} unit := ⟨⟨unit, id, fun point => ⟨point, rfl⟩⟩⟩
  refine SmallAt.of_injective (fun _ => PUnit.unit) (fun first next _ => ?_) small
  exact Subtype.ext (monic (first.property.trans next.property.symm))

/-- Name each reachable value at every degree and generalized
    substitution in the actual output fibre of that slot. The literal
    section keeps its original coherence laws. -/
theorem section_small_at {d : Nat} (k : K.At d) (slots : SlotsSmall.{s} q k)
    (values : FibreSmall.{s} a) : SmallAt.{s,max v w} (Section q a k) := by
  let S (e : Nat) (sub : CubeSub d e) := Classical.choice (slots sub)
  let V (e : Nat) (sub : CubeSub d e) (slot : (S e sub).names) :=
    Classical.choice (values ((S e sub).read slot).val)
  let Code : Type s := ∀ (e : Nat) (sub : CubeSub d e) (slot : (S e sub).names), (V e sub slot).names
  let code (table : Section q a k) : Code := fun e sub slot =>
    let reached := (S e sub).read slot
    (V e sub slot).name ⟨table.apply sub reached.val reached.property,
      table.atArgument sub reached.val reached.property⟩
  refine SmallAt.of_injective code ?_ ⟨⟨Code, id, fun value => ⟨value, rfl⟩⟩⟩
  intro first next same
  apply Section.ext
  intro e sub slot named
  let s := (S e sub).name ⟨slot, named⟩
  let reached := (S e sub).read s
  have slotReads : reached.val = slot :=
    congrArg Subtype.val ((S e sub).reads_name ⟨slot, named⟩)
  let old := (⟨first.apply sub reached.val reached.property, first.atArgument sub reached.val reached.property⟩ :
    {value : A.At e // a.apply value = reached.val})
  let new := (⟨next.apply sub reached.val reached.property, next.atArgument sub reached.val reached.property⟩ :
    {value : A.At e // a.apply value = reached.val})
  have names : (V e sub s).name old = (V e sub s).name new :=
    congrArg (fun code : Code => code e sub s) same
  have contents : old.val = new.val :=
    congrArg Subtype.val (((V e sub s).reads_name old).symm.trans
      ((congrArg (V e sub s).read names).trans ((V e sub s).reads_name new)))
  exact (first.apply_arg_eq sub slotReads reached.property named).symm.trans
    (contents.trans (next.apply_arg_eq sub slotReads reached.property named))

theorem section_small_of_fibres (slots : Small.{s} Q) (values : FibreSmall.{s} a)
    {d : Nat} (k : K.At d) : SmallAt.{s,max v w} (Section q a k) :=
  section_small_at q a k (slots_small_of_total q k slots) values

/-- The actual mixed-universe dependent product is small when the
    external parameter, slots and reached output fibres admit small names. -/
theorem dependent_product_small_of_fibres (base : Small.{s} K) (slots : Small.{s} Q)
    (values : FibreSmall.{s} a) : Small.{s} (displayed q a).total :=
  fun d => sigma_small (base d) (section_small_of_fibres q a slots values)

theorem dependent_product_small (base : Small.{s} K) (slots : Small.{s} Q)
    (values : Small.{s} A) : Small.{s} (displayed q a).total :=
  dependent_product_small_of_fibres q a base slots (fibres_small_of_total a values)

end Sections

/-- Degreewise smallness of the literal table object used by
    arity motion, with its original section type and restrictions. -/
theorem tables_small {K Q A : Presheaf.{u}} (q : Map Q K) (a : Map A Q)
    (base : Small.{s} K) (slots : Small.{s} Q) (values : Small.{s} A) :
    Small.{s} (Tables q a) :=
  dependent_product_small q a base slots values


/-- In a pullback anchored at a particular argument, the table parameter
    is read off from that argument. Only the reached slot fibres matter
    for the size of the pullback. -/
theorem anchored_pullback_small {K Q A D S : Presheaf.{u}}
    (q : Map Q K) (a : Map A Q) (b : Map D Q)
    (anchor : Map S (Tables q b)) (project : Map (Tables q a) (Tables q b))
    (profile : ∀ {d} (table : (Tables q a).At d), (project.apply table).1 = table.1)
    (source : Small.{s} S)
    (slots : ∀ {d} (point : S.At d), SlotsSmall.{s} q (anchor.apply point).1)
    (values : FibreSmall.{s} a) : Small.{s} (project.pullback anchor) := by
  intro d
  let Attached (point : S.At d) :=
    {table : (Tables q a).At d // table.1 = (anchor.apply point).1}
  have fibres (point : S.At d) : SmallAt.{s,u} (Attached point) := by
    let p := (anchor.apply point).1
    let pack (written : Section q a p) : Attached point := ⟨⟨p, written⟩, rfl⟩
    apply SmallAt.of_surjective pack _ (section_small_at q a p (slots point) values)
    rintro ⟨⟨named, written⟩, aligned⟩
    change named = p at aligned
    subst named
    exact ⟨written, rfl⟩
  let read (point : (project.pullback anchor).At d) : Sigma Attached :=
    ⟨point.val.1, point.val.2, (profile point.val.2).symm.trans (congrArg Sigma.fst point.property)⟩
  refine SmallAt.of_injective read (fun _ _ same => Subtype.ext ?_) (sigma_small (source d) fibres)
  exact congrArg (fun point : Sigma Attached => (point.1, point.2.val)) same

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixRuleCompilation (guardShape)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeGuardTableAnchor (anchor slot)
open SignatureNativeGuardResolutionExtension (full coordinate projectTable)
open SignatureNativeGuardedCellFilling (inclusion)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe x y

section Guard

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (parameter : Morphism S (external P K)) (face : CofibrantParameterFace Cofibrations.original K)
  (localResolution : Resolution (guardShape S parameter face)) (X : C.Obj)

/-- The actual full extension of a guarded resolution is small over a
    small original arity if its local output fibres are small. The guard
    inclusion is monic, so the external profile can be arbitrarily large. -/
theorem guard_full_small_of_fibres (source : Small.{s} (S.space X))
    (values : FibreSmall.{s} ((coordinate parameter face localResolution).map X)) :
    Small.{s} ((full parameter face localResolution).space X) :=
  anchored_pullback_small (inclusion face)
    ((coordinate parameter face localResolution).map X) ((slot parameter face).map X)
    ((anchor parameter face).map X) ((projectTable parameter face localResolution).map X)
    (fun _ => rfl) source
    (fun point => slots_small_of_monic (inclusion face)
      (((anchor parameter face).map X).apply point).1 (fun {_ _ _} same => Subtype.ext same))
    values

theorem guard_full_small (source : Small.{s} (S.space X))
    (values : Small.{s} (localResolution.arity.space X)) :
    Small.{s} ((full parameter face localResolution).space X) :=
  guard_full_small_of_fibres parameter face localResolution X source
    (fibres_small_of_total ((coordinate parameter face localResolution).map X) values)

end Guard

end
end NatCubical.Glue.Sections.SignatureNativeSmallTableArities
