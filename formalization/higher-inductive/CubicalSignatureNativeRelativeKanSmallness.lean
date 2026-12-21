import CubicalSignatureNativeRelativeKanCompletionWeak
import CubicalSignatureDependentResultRealization

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanSmallness

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanBoxArity (boxes)
open SignatureNativeRelativeKanBoxSignature (signature firstStage)
open SignatureNativeRelativeKanBoxContinuity (BoxSupport history)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativePrefixDirectedSlice (Chain)
open SignatureNativePrefixCellAttachment (pushout)
open SignatureNativePrefixRecursiveCellTower.Directed (History)
open SignatureNativePrefixRecursiveCellTower.Ordinal
open PrincipalMatching
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u v w

noncomputable section

/-- A lower-universe set of names for all elements of an actual
    possibly larger type. No resizing principle is used. -/
structure Presentation (α : Type v) where
  names : Type u
  read : names → α
  covers : Function.Surjective read

def SmallAt (α : Type v) : Prop := Nonempty (Presentation.{u, v} α)

abbrev Small (X : Presheaf.{v}) : Prop := ∀ d, SmallAt.{u, v} (X.At d)

namespace Presentation

variable {α : Type v} (P : Presentation.{u, v} α)

def name (value : α) : P.names := Classical.choose (P.covers value)

theorem reads_name (value : α) : P.read (P.name value) = value :=
  Classical.choose_spec (P.covers value)

end Presentation

namespace SmallAt

theorem of_surjective {α : Type v} {β : Type w} (f : α → β)
    (onto : Function.Surjective f) (small : SmallAt.{u, v} α) : SmallAt.{u, w} β := by
  obtain ⟨P⟩ := small
  exact ⟨⟨P.names, f ∘ P.read, onto.comp P.covers⟩⟩

theorem of_injective {α : Type v} {β : Type w} (f : α → β)
    (injective : Function.Injective f) (small : SmallAt.{u, w} β) : SmallAt.{u, v} α := by
  obtain ⟨P⟩ := small
  let names := {n : P.names // ∃ a, P.read n = f a}
  let read (n : names) := Classical.choose n.property
  refine ⟨⟨names, read, fun a => ?_⟩⟩
  obtain ⟨n, hits⟩ := P.covers (f a)
  exact ⟨⟨n, a, hits⟩, injective ((Classical.choose_spec (show ∃ b, P.read n = f b from ⟨a, hits⟩)).symm.trans hits)⟩

theorem sum {α : Type v} {β : Type w} (first : SmallAt.{u, v} α) (next : SmallAt.{u, w} β) :
    SmallAt.{u, max v w} (α ⊕ β) := by
  obtain ⟨P⟩ := first
  obtain ⟨Q⟩ := next
  refine ⟨⟨P.names ⊕ Q.names, Sum.map P.read Q.read, ?_⟩⟩
  intro result
  cases result with
  | inl a =>
    obtain ⟨n, rfl⟩ := P.covers a
    exact ⟨.inl n, rfl⟩
  | inr b =>
    obtain ⟨n, rfl⟩ := Q.covers b
    exact ⟨.inr n, rfl⟩

theorem product {α : Type v} {β : Type w} (first : SmallAt.{u, v} α) (next : SmallAt.{u, w} β) :
    SmallAt.{u, max v w} (α × β) := by
  obtain ⟨P⟩ := first
  obtain ⟨Q⟩ := next
  refine ⟨⟨P.names × Q.names, fun pair => (P.read pair.1, Q.read pair.2), ?_⟩⟩
  rintro ⟨a, b⟩
  obtain ⟨n, rfl⟩ := P.covers a
  obtain ⟨m, rfl⟩ := Q.covers b
  exact ⟨(n, m), rfl⟩

end SmallAt

theorem pushout_small {S D K : Context.{u}} (onFace : Map K D) (onSeed : Map K S)
    (old : Small.{u} S) (new : Small.{u} D) : Small.{u} (pushout onFace onSeed) := by
  intro d
  apply SmallAt.of_surjective (Quot.mk _) _ ((old d).sum (new d))
  intro point
  induction point using Quot.ind with
  | mk side => exact ⟨side, rfl⟩

theorem colimit_small {I : DirectedStages.{u}} (chain : Chain.{u, u+1} I)
    (stages : ∀ a, Small.{u} (chain.stage a)) : Small.{u} chain.colimit := by
  intro d
  let P (a : I.Stage) := Classical.choice (stages a d)
  refine ⟨⟨(Σ a : I.Stage, (P a).names),
    fun point => (chain.inclusion point.1).apply ((P point.1).read point.2), ?_⟩⟩
  intro point
  obtain ⟨a, old, reads⟩ := chain.represented point
  exact ⟨⟨a, (P a).name old⟩, (congrArg (chain.inclusion a).apply ((P a).reads_name old)).trans reads⟩

variable {A : Context.{u}}

theorem boxes_small (X : Object A) (base : Small.{u} A) (total : Small.{u} X.total) :
    Small.{u} (boxes X) := by
  classical
  intro d
  let B := Classical.choice (base (d+1))
  let T (e : Nat) := Classical.choice (total e)
  let Data : Type u := B.names × (Σ face : Extent d, (T d).names ×
    (∀ (e : Nat) (sub : CubeSub d e), face.holds sub → (T (e+1)).names))
  let code (box : (boxes X).At d) : Data :=
    (B.name box.val.parameter, ⟨box.val.extent, (T d).name box.val.cap,
      fun _ sub visible => (T _).name (box.val.side.value sub visible)⟩)
  have rawSmall : SmallAt.{u, u} Data := ⟨⟨Data, id, fun value => ⟨value, rfl⟩⟩⟩
  refine SmallAt.of_injective code ?_ rawSmall
  intro first next same
  apply Subtype.ext
  refine Box.ext_components
    (by simpa only [code, B.reads_name] using congrArg (fun value : Data => B.read value.1) same)
    (congrArg (fun value : Data => value.2.1) same)
    (by simpa only [code, (T d).reads_name] using congrArg (fun value : Data => (T d).read value.2.2.1) same)
    ?_
  intro e sub left right
  let readSide (value : Data) : Option (X.total.At (e+1)) :=
    if active : value.2.1.holds sub then some ((T (e+1)).read (value.2.2.2 e sub active)) else none
  exact Option.some.inj (by
    simpa only [readSide, code, dite_eq_left left, dite_eq_left right, (T (e+1)).reads_name]
      using congrArg readSide same)

theorem inputs_small (X : Object A) (base : Small.{u} A) (total : Small.{u} X.total) :
    Small.{u} ((signature A).input.obj X).total := by
  intro d
  have clockSmall : SmallAt.{u, u+1} (SignatureNativePathInputRule.Clock.{u}.At d) :=
    ⟨⟨ULift.{u,0} ((representable 1).At d), fun code => ⟨code.down⟩, fun value => ⟨⟨value.down⟩, rfl⟩⟩⟩
  exact (boxes_small X base total d).product clockSmall

theorem first_small (X : Object A) (base : Small.{u} A) (total : Small.{u} X.total) :
    Small.{u} (firstStage X).after.total :=
  pushout_small _ _ total (inputs_small X base total)

theorem stage_small (X : Object A) (base : Small.{u} A) (total : Small.{u} X.total)
    (cut : (SupportOrdinal.shape BoxSupport.{u}).Index) :
    Small.{u} (FromStage.stage (O := SupportOrdinal.shape BoxSupport.{u}) (signature A) (firstStage X) cut).after.total := by
  induction cut using (SupportOrdinal.shape BoxSupport.{u}).wellFounded.induction with
  | h cut prior =>
    by_cases earlier : Nonempty {a : (SupportOrdinal.shape BoxSupport.{u}).Index //
        (SupportOrdinal.shape BoxSupport.{u}).before a cut}
    · let past := FromStage.strictPredecessors (O := SupportOrdinal.shape BoxSupport.{u})
        (signature A) (firstStage X) cut earlier
      have old : Small.{u} past.accumulated.total :=
        colimit_small past.after.chain (fun a => prior a.val a.property)
      rw [FromStage.stage_from_predecessors (O := SupportOrdinal.shape BoxSupport.{u})
        (signature A) (firstStage X) cut earlier]
      exact pushout_small _ _ old (inputs_small past.accumulated base old)
    · rw [FromStage.first_stage (O := SupportOrdinal.shape BoxSupport.{u})
        (signature A) (firstStage X) earlier]
      exact first_small X base total

theorem completed_small (X : Object A) (base : Small.{u} A) (total : Small.{u} X.total) :
    Small.{u} (SignatureNativeRelativeKanCompletion.free X).carrier.total :=
  colimit_small (history (firstStage X)).after.chain (stage_small X base total)


namespace Presentation

variable {α : Type v} (P : Presentation.{u, v} α)

def Carrier : Type u := Quot (fun (left right : P.names) => P.read left = P.read right)

def decode : P.Carrier → α := Quot.lift P.read fun _ _ same => same

def encode (value : α) : P.Carrier := Quot.mk _ (P.name value)

@[simp] theorem decode_encode (value : α) : P.decode (P.encode value) = value :=
  P.reads_name value

@[simp] theorem encode_decode (value : P.Carrier) : P.encode (P.decode value) = value := by
  induction value using Quot.ind with
  | mk representative => exact Quot.sound (P.reads_name (P.read representative))

theorem decode_injective : Function.Injective P.decode :=
  fun _ _ same => (P.encode_decode _).symm.trans ((congrArg P.encode same).trans (P.encode_decode _))

end Presentation

section Realization

variable {S T V : Presheaf.{v}} (small : Small.{u} S)

private abbrev selected (d : Nat) := Classical.choice (small d)

private def restrict {d e : Nat} (value : (selected small d).Carrier) (sub : CubeSub d e) :
    (selected small e).Carrier :=
  (selected small e).encode (S.restrict ((selected small d).decode value) sub)

/-- A literal lower-universe presheaf whose restrictions are transported
    from the original complete observations. -/
def realize : Presheaf.{u} where
  At d := (selected small d).Carrier
  restrict := restrict small
  identity point := by simp [restrict, S.identity]
  compose point first next := by simp [restrict, S.compose]
  congruent := fun {_ _} point {_ _} same =>
    congrArg (selected small _).encode (S.congruent ((selected small _).decode point) same)

def realization : Iso S (realize small) where
  forward := ⟨fun point => (selected small _).encode point, fun point sub => by
    change (selected small _).encode (S.restrict ((selected small _).decode ((selected small _).encode point)) sub) = _
    rw [Presentation.decode_encode]⟩
  backward := ⟨fun point => (selected small _).decode point, fun point sub => by
    change _ = (selected small _).decode (restrict small point sub)
    simp [restrict]⟩
  backward_forward := (selected small _).decode_encode
  forward_backward := (selected small _).encode_decode

variable (next : Small.{u} T)

def realizeMap (f : Map S T) : Map (realize small) (realize next) :=
  (realization small).backward.thenMap (f.thenMap (realization next).forward)

theorem realizeMap_reads (f : Map S T) :
    (realizeMap small next f).thenMap (realization next).backward =
      (realization small).backward.thenMap f :=
  Map.equal_of_apply_eq fun point => (realization next).backward_forward (f.apply ((realization small).backward.apply point))

theorem realizeMap_id : realizeMap small small (Map.identityMap S) = Map.identityMap _ :=
  Map.equal_of_apply_eq (realization small).forward_backward

theorem realizeMap_comp (later : Small.{u} V) (f : Map S T) (g : Map T V) :
    realizeMap small later (f.thenMap g) = (realizeMap small next f).thenMap (realizeMap next later g) :=
  Map.equal_of_apply_eq fun point => congrArg (g.thenMap (realization later).forward).apply
    ((realization next).backward_forward (f.apply ((realization small).backward.apply point))).symm

section Kan

variable (f : Map S T)

def realizationFamily : FamilyMap (realizeMap small next f) f (realization next).backward :=
  ⟨(realization small).backward, fun point =>
    (congrArg (fun map => map.apply point) (realizeMap_reads small next f)).symm⟩

def realizationLift : (realizationFamily small next f).Lift where
  lift _ value _ := (realization small).forward.apply value
  lift_parameter parameter value atBase := by
    change (realization next).forward.apply (f.apply ((realization small).backward.apply ((realization small).forward.apply value))) = parameter
    rw [(realization small).backward_forward, atBase, (realization next).forward_backward]
  lift_value _ value _ := (realization small).backward_forward value
  ext := by
    intro d first other _ same
    exact ((realization small).forward_backward first).symm.trans
      ((congrArg (realization small).forward.apply same).trans ((realization small).forward_backward other))

def realizeKan {cof : Cofibrations} (kan : Kan cof f) : Kan cof (realizeMap small next f) :=
  (realizationLift small next f).liftKan kan

theorem realizeKan_preserves {cof : Cofibrations} (kan : Kan cof f) :
    (realizationFamily small next f).Preserves (realizeKan small next f kan) kan :=
  (realizationLift small next f).liftKan_preserves kan

end Kan
end Realization

/-- Both the seed and the completed relative Kan map now live in the
    lower universe, with their original chosen operations read by the chart. -/
abbrev completedCarrier (X : Object A) (base : Small.{u} A) (total : Small.{u} X.total) :=
  realize (completed_small X base total)

def completedProjection (X : Object A) (base : Small.{u} A) (total : Small.{u} X.total) :
    Map (completedCarrier X base total) (realize base) :=
  realizeMap (completed_small X base total) base (SignatureNativeRelativeKanCompletion.free X).carrier.project

def completedKan (X : Object A) (base : Small.{u} A) (total : Small.{u} X.total) :
    Kan Cofibrations.original (completedProjection X base total) :=
  realizeKan (completed_small X base total) base _ (SignatureNativeRelativeKanCompletion.chosenKan X)

def seedMap (X : Object A) (base : Small.{u} A) (total : Small.{u} X.total) :
    Map (realize total) (completedCarrier X base total) :=
  realizeMap total (completed_small X base total) (SignatureNativeRelativeKanCompletion.seedUnit X).val

theorem seedMap_over (X : Object A) (base : Small.{u} A) (total : Small.{u} X.total) :
    (seedMap X base total).thenMap (completedProjection X base total) = realizeMap total base X.project :=
  (realizeMap_comp total (completed_small X base total) base _ _).symm.trans
    (congrArg (realizeMap total base) (SignatureNativeRelativeKanCompletion.seedUnit X).property)

theorem seedMap_mono (X : Object A) (base : Small.{u} A) (total : Small.{u} X.total) {d : Nat} :
    Function.Injective (@(seedMap X base total).apply d) := by
  intro a b eq
  let charts := realization total
  have seen := congrArg (realization (completed_small X base total)).backward.apply eq
  have same := SignatureNativeRelativeKanCompletion.seedUnit_mono X d (by
    simpa only [seedMap, realizeMap, Map.thenMap, Iso.backward_forward] using seen)
  exact (charts.forward_backward a).symm.trans
    ((congrArg charts.forward.apply same).trans (charts.forward_backward b))


open SignatureDependentResultRealization (ambient ambientProjection ambient_preserves pack pack_unpack)
open SignatureNativeRelativeKanCompletion (free chosenKan seedUnit_weak)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixRecursiveCellTower.Directed (WeakLaws)

section NativeModel

variable (X : Object A) (base : Small.{u} A) (total : Small.{u} X.total)

private abbrev lowFamily := ambient (completedProjection X base total) (completedKan X base total)

/-- The reified completion has genuinely small fibres over the original
    base, so it is a native universe model without changing that base. -/
def nativeModel : Fibrant.{u+1,u} A :=
  (lowFamily X base total).reindex (realization base).forward

def nativeReading :=
  (((lowFamily X base total).family.reindexFamilyMap (realization base).forward).thenFamily
    (ambientProjection (completedProjection X base total))).thenFamily
      (realizationFamily (completed_small X base total) base (free X).carrier.project)

theorem nativeReading_preserves :
    (nativeReading X base total).Preserves (nativeModel X base total).kan (chosenKan X) :=
  FamilyMap.Preserves.thenFamily
    (FamilyMap.Preserves.thenFamily
      ((lowFamily X base total).reindex_preserves (realization base).forward)
      (ambient_preserves (completedProjection X base total) (completedKan X base total)))
    (realizeKan_preserves (completed_small X base total) base _ (chosenKan X))

private def iso_of_bijection {S T : Presheaf.{v}} (forward : Map S T)
    (bijective : ∀ {d : Nat}, Function.Injective (@forward.apply d) ∧ Function.Surjective (@forward.apply d)) : Iso S T := by
  let back {d} (value : T.At d) : S.At d := Classical.choose (bijective.2 value)
  have reads {d} (value : T.At d) : forward.apply (back value) = value :=
    Classical.choose_spec (bijective.2 value)
  exact ⟨forward, ⟨back, fun point sub => bijective.1
    ((forward.natural (back point) sub).symm.trans
      ((congrArg (fun named => T.restrict named sub) (reads point)).trans (reads (T.restrict point sub)).symm))⟩,
    fun point => bijective.1 (reads (forward.apply point)), reads⟩

/-- Both total maps are inverse on all cubes, not just on vertices or
    objects in the homotopy category. -/
def nativeChart : Iso (nativeModel X base total).family.total (free X).carrier.total := by
  let old := lowFamily X base total
  let low := (lowFamily X base total).family.reindexFamilyMap (realization base).forward
  let decode := realization (completed_small X base total)
  have lowInj {d : Nat} : Function.Injective (@low.value.apply d) := by
    intro a b same
    apply (old.family.reindexLift (realization base).forward).ext
    · exact ((realization base).backward_forward a.1).symm.trans
        ((congrArg (fun point => (realization base).backward.apply point.1) same).trans
          ((realization base).backward_forward b.1))
    · exact same
  have lowOnto {d : Nat} : Function.Surjective (@low.value.apply d) := by
    intro point
    let p := (realization base).backward.apply point.1
    let path := ((realization base).forward_backward point.1).symm
    exact ⟨(old.family.reindexLift (realization base).forward).lift p point path,
      (old.family.reindexLift (realization base).forward).lift_value p point path⟩
  refine iso_of_bijection (nativeReading X base total).value (fun {d} => ⟨?_, ?_⟩)
  · intro a b same
    let first := low.value.apply a
    let next := low.value.apply b
    have values : decode.backward.apply first.2.val = decode.backward.apply next.2.val := same
    have components := (decode.forward_backward first.2.val).symm.trans
      ((congrArg decode.forward.apply values).trans (decode.forward_backward next.2.val))
    exact lowInj ((pack_unpack (completedProjection X base total) first).symm.trans
      ((congrArg (pack (completedProjection X base total)).apply components).trans
        (pack_unpack (completedProjection X base total) next)))
  · intro point
    obtain ⟨x, reads⟩ := lowOnto ((pack (completedProjection X base total)).apply (decode.forward.apply point))
    refine ⟨x, ?_⟩
    change decode.backward.apply (low.value.apply x).2.val = point
    exact (congrArg (fun named : old.family.total.At d => decode.backward.apply named.2.val) reads).trans
      (decode.backward_forward point)


theorem nativeChart_over :
    (nativeChart X base total).forward.thenMap (free X).carrier.project =
      (nativeModel X base total).family.projection :=
  Map.equal_of_apply_eq fun point => (nativeReading X base total).over point |>.trans
    ((realization base).backward_forward point.1)

def nativeSeedUnit : Map X.total (nativeModel X base total).family.total :=
  (SignatureNativeRelativeKanCompletion.seedUnit X).val.thenMap (nativeChart X base total).backward

theorem nativeSeedUnit_reads :
    (nativeSeedUnit X base total).thenMap (nativeChart X base total).forward =
      (SignatureNativeRelativeKanCompletion.seedUnit X).val :=
  Map.equal_of_apply_eq fun point => (nativeChart X base total).forward_backward
    ((SignatureNativeRelativeKanCompletion.seedUnit X).val.apply point)

theorem nativeSeedUnit_over :
    (nativeSeedUnit X base total).thenMap (nativeModel X base total).family.projection = X.project := by
  rw [← nativeChart_over X base total]
  change ((nativeSeedUnit X base total).thenMap (nativeChart X base total).forward).thenMap
    (free X).carrier.project = X.project
  rw [nativeSeedUnit_reads]
  exact (SignatureNativeRelativeKanCompletion.seedUnit X).property

theorem nativeSeedUnit_mono {d : Nat} : Function.Injective (@(nativeSeedUnit X base total).apply d) := by
  intro a b same
  apply SignatureNativeRelativeKanCompletion.seedUnit_mono X d
  exact ((nativeChart X base total).forward_backward _).symm.trans
    ((congrArg (nativeChart X base total).forward.apply same).trans
      ((nativeChart X base total).forward_backward _))

end NativeModel

/-- Lift a lower-universe presheaf only for interpreting the ambient
    test predicates, which are formulated in their chosen higher universe. -/
def raised (S : Presheaf.{u}) : Context.{u} where
  At d := ULift.{u+1,u} (S.At d)
  restrict point sub := ⟨S.restrict point.down sub⟩
  identity point := congrArg ULift.up (S.identity point.down)
  compose point first next := congrArg ULift.up (S.compose point.down first next)
  congruent := fun {_ _} point {_ _} same => congrArg ULift.up (S.congruent point.down same)

def raisedMap {S T : Presheaf.{u}} (f : Map S T) : Map (raised S) (raised T) :=
  ⟨fun point => ⟨f.apply point.down⟩, fun point sub => congrArg ULift.up (f.natural point.down sub)⟩

private def raisedChart {S : Context.{u}} (small : Small.{u} S) : Iso (raised (realize small)) S where
  forward := (show Map (raised (realize small)) (realize small) from ⟨ULift.down, fun _ _ => rfl⟩).thenMap
    (realization small).backward
  backward := (realization small).forward.thenMap ⟨ULift.up, fun _ _ => rfl⟩
  backward_forward point := congrArg ULift.up ((realization small).forward_backward point.down)
  forward_backward := (realization small).backward_forward

private theorem iso_weak {S T : Context.{u}} {test : Tests.{u}} (clock : Laws test) (chart : Iso S T) :
    test.weak chart.forward :=
  clock.inverseWeak chart.forward chart.backward
    ((show chart.forward.thenMap chart.backward = Map.identityMap S from
      Map.equal_of_apply_eq chart.backward_forward).symm ▸ clock.identity S)
    ((show chart.backward.thenMap chart.forward = Map.identityMap T from
      Map.equal_of_apply_eq chart.forward_backward).symm ▸ clock.identity T)

/-- The literal lower-universe seed map is weak when read in the ambient
    test universe. Only an isomorphic lift of its cubes is used. -/
theorem seedMap_weak {test : Tests.{u}} (clock : Laws test)
    (laws : WeakLaws (fun {_ _} map => test.weak map))
    (X : Object A) (base : Small.{u} A) (total : Small.{u} X.total) :
    test.weak (raisedMap (seedMap X base total)) := by
  let source := raisedChart total
  let target := raisedChart (completed_small X base total)
  change test.weak (source.forward.thenMap ((SignatureNativeRelativeKanCompletion.seedUnit X).val.thenMap target.backward))
  exact laws.compose _ _ (iso_weak clock source)
    (laws.compose _ _ (seedUnit_weak clock laws X) (iso_weak clock target.symm))

theorem nativeSeedUnit_weak {test : Tests.{u}} (clock : Laws test)
    (laws : WeakLaws (fun {_ _} map => test.weak map))
    (X : Object A) (base : Small.{u} A) (total : Small.{u} X.total) :
    test.weak (nativeSeedUnit X base total) :=
  laws.compose _ _ (seedUnit_weak clock laws X) (iso_weak clock (nativeChart X base total).symm)

/-- An actual lower-universe presheaf chart supplies names for all of
    the corresponding original cubes. -/
theorem small_of_chart {S : Presheaf.{u}} {T : Presheaf.{v}} (chart : Iso S T) : Small.{u} T :=
  fun _ => ⟨⟨_, chart.forward.apply, fun point => ⟨chart.backward.apply point, chart.forward_backward point⟩⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanSmallness
