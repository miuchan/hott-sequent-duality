import CubicalSignatureSimplicialHornGridFiltration
import CubicalSignatureSimplicialHornProductReduction

namespace NatCubical.Glue.Sections.SignatureSimplicialHornGridAttachment

open SignatureSimplicialHorn (Shape)
open SignatureSimplicialHornGridPairing
open SignatureSimplicialHornGridFiltration
open SignatureSimplicialCellAttachment (Family)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Lifts Pushout)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap)

universe u
noncomputable section

variable {m d : Nat} {horn : Shape} {rank : Nat}

private theorem rank_fresh {tag : CellIndex.{u} (m := m) (horn := horn) rank}
    (cell : CellChart tag) {value : (SignatureSimplicialHorn.simplex.{u} cell.shape).grade d}
    (fresh : ¬ (SignatureSimplicialHorn.subobject.{u} cell.shape).holds value) :
    ¬ (stage.{u} m horn rank).holds (cell.cellValue value) := by
  obtain ⟨excluded, member⟩ := cell.cellValue_fresh fresh
  have regular : upperChain tag.chain = tag.chain := upper_fixed _ tag.high
  have atRank := (pairRank_sameUpper.{u} (member.trans regular.symm)).trans tag.stage_eq
  intro old
  rcases old with inside | ⟨_, earlier⟩
  · exact excluded inside
  · exact (Nat.lt_irrefl rank) (Nat.lt_of_le_of_lt (Nat.le_of_eq atRank.symm) earlier)

private theorem cell_factor {tag : CellIndex.{u} (m := m) (horn := horn) rank}
    (cell : CellChart tag) (simplex : GridSimplex.{u} m horn d)
    (fits : ∀ point, support simplex point → tag.chain.has point) :
    ∃ value : (SignatureSimplicialHorn.simplex.{u} cell.shape).grade d, cell.cellValue value = simplex := by
  have existsIndex (i : Fin (d+1)) : support cell.simplex (vertex simplex i) :=
    (cell.supports _).mpr (fits _ ⟨i, rfl⟩)
  let shape : OrdinalMap d cell.shape.dim :=
    ⟨fun i => Classical.choose (existsIndex i), fun {i j} order => by
      apply vertex_reflects cell.simplex cell.injective
      rw [Classical.choose_spec (existsIndex i), Classical.choose_spec (existsIndex j)]
      exact vertex_mono simplex order⟩
  refine ⟨⟨shape⟩, Prod.ext (congrArg ULift.up ?_) (congrArg ULift.up ?_)⟩
  · exact SignatureSimplicialOrdinals.ext fun i => congrArg Prod.fst (Classical.choose_spec (existsIndex i))
  · exact SignatureSimplicialOrdinals.ext fun i => congrArg Prod.snd (Classical.choose_spec (existsIndex i))

variable (m horn rank)

abbrev Indices := ULift.{u,0} (CellIndex.{u} (m := m) (horn := horn) rank)

def family : Family (stage.{u} m horn rank).domain (Indices.{u} m horn rank) where
  cell i := SignatureSimplicialHorn.simplex (chart i.down).shape
  boundary i := SignatureSimplicialHorn.subobject (chart i.down).shape
  attach i := ⟨fun value => ⟨(chart i.down).cellValue value.val, (chart i.down).cellValue_boundary value.property⟩,
    fun a value => Subtype.ext ((chart i.down).cellValue_natural a value.val).symm⟩

def attachCells : Simplicial.Map (family.{u} m horn rank).cells (stage.{u} m horn (rank+1)).domain where
  apply value := ⟨(chart value.1.down).cellValue value.2,
    (stage.{u} m horn (rank+1)).restrict value.2.down _ (chart value.1.down).top_in_stage⟩
  natural a value := Subtype.ext ((chart value.1.down).cellValue_natural a value.2).symm

def comparison : Simplicial.Map (family.{u} m horn rank).attachment (stage.{u} m horn (rank+1)).domain :=
  (family.{u} m horn rank).glue (stageInclusion m horn (Nat.le_succ rank)) (attachCells m horn rank) rfl

private theorem new_separate (tag : Indices.{u} m horn rank)
    {value : ((family.{u} m horn rank).cell tag).grade d}
    (fresh : ¬ ((family.{u} m horn rank).boundary tag).holds value) :
    ¬ (stage.{u} m horn rank).holds ((attachCells.{u} m horn rank).apply ⟨tag, value⟩).val :=
  rank_fresh (chart tag.down) fresh

private theorem fresh_tag_unique (first next : (family.{u} m horn rank).NewSimplex d)
    (same : (attachCells.{u} m horn rank).apply ⟨first.index, first.value⟩ =
      (attachCells.{u} m horn rank).apply ⟨next.index, next.value⟩) : first.index = next.index := by
  obtain ⟨ae, ar⟩ := (chart first.index.down).cellValue_fresh first.outside
  obtain ⟨be, br⟩ := (chart next.index.down).cellValue_fresh next.outside
  have underlying := congrArg Subtype.val same
  have supports : fromOutside _ ae = fromOutside _ be := GridChain.ext fun point => by
    change support ((attachCells.{u} m horn rank).apply ⟨first.index, first.value⟩).val point ↔
      support ((attachCells.{u} m horn rank).apply ⟨next.index, next.value⟩).val point
    rw [underlying]
  exact ULift.ext (CellIndex.ext (ar.symm.trans ((congrArg upperChain supports).trans br)))

theorem comparison_injective : Function.Injective ((comparison.{u} m horn rank).apply (n := d)) := by
  intro first next same
  rcases first with first | first <;> rcases next with next | next
  · have underlying := congrArg (fun x : (stage.{u} m horn (rank+1)).domain.grade d => x.val) same
    exact congrArg Sum.inl (Subtype.ext underlying)
  · have underlying := congrArg Subtype.val same
    exact (new_separate m horn rank next.index next.outside (underlying ▸ first.property)).elim
  · have underlying := congrArg Subtype.val same
    exact (new_separate m horn rank first.index first.outside (underlying.symm ▸ next.property)).elim
  · have tags := fresh_tag_unique m horn rank first next same
    apply congrArg Sum.inr
    cases first with
    | mk firstIndex firstValue firstOutside =>
      cases next with
      | mk nextIndex nextValue nextOutside =>
        change firstIndex = nextIndex at tags
        subst nextIndex
        have values : firstValue = nextValue :=
          (chart firstIndex.down).cellValue_injective (congrArg Subtype.val same)
        cases values
        rfl

theorem comparison_surjective : Function.Surjective ((comparison.{u} m horn rank).apply (n := d)) := by
  classical
  intro next
  by_cases old : (stage.{u} m horn rank).holds next.val
  · exact ⟨Sum.inl ⟨next.val, old⟩, Subtype.ext rfl⟩
  have excluded : outside next.val := fun inside => old (Or.inl inside)
  let C := fromOutside next.val excluded
  have before : pairRank.{u} C < rank+1 :=
    next.property.elim (fun inside => (excluded inside).elim) (fun ⟨_, earlier⟩ => earlier)
  have atRank : pairRank.{u} (upperChain C) = rank := by
    have equal : pairRank.{u} (upperChain C) = pairRank.{u} C := pairRank_sameUpper (upper_twice C)
    have notBefore : ¬ pairRank.{u} C < rank := fun earlier => old (Or.inr ⟨excluded, earlier⟩)
    omega
  let tag : CellIndex.{u} (m := m) (horn := horn) rank := ⟨upperChain C, upper_present C, atRank⟩
  let cell := chart tag
  obtain ⟨value, reads⟩ := cell_factor cell next.val fun _ hit => upper_has C hit
  have fresh : ¬ (SignatureSimplicialHorn.subobject.{u} cell.shape).holds value := by
    intro within
    exact old (reads ▸ cell.cellValue_boundary within)
  exact ⟨Sum.inr ⟨⟨tag⟩, value, fresh⟩, Subtype.ext reads⟩

def intoAttachment : Simplicial.Map (stage.{u} m horn (rank+1)).domain (family.{u} m horn rank).attachment where
  apply x := Classical.choose ((comparison_surjective m horn rank) x)
  natural a x := by
    apply comparison_injective m horn rank
    have first := Classical.choose_spec ((comparison_surjective m horn rank) x)
    have second := Classical.choose_spec ((comparison_surjective m horn rank)
      ((stage.{u} m horn (rank+1)).domain.restrict a x))
    rw [(comparison m horn rank).natural, first]
    exact second

theorem attachment_round_trip :
    (intoAttachment.{u} m horn rank).thenMap (comparison.{u} m horn rank) = Simplicial.Map.identity _ :=
  Simplicial.Map.ext fun x => Classical.choose_spec ((comparison_surjective m horn rank) x)

theorem attachment_other_round_trip :
    (comparison.{u} m horn rank).thenMap (intoAttachment.{u} m horn rank) = Simplicial.Map.identity _ := by
  apply Simplicial.Map.ext
  intro d x
  apply comparison_injective m horn rank
  exact Classical.choose_spec ((comparison_surjective m horn rank) ((comparison.{u} m horn rank).apply x))

theorem attachment_reads_old :
    (family.{u} m horn rank).oldInclusion.thenMap (comparison.{u} m horn rank) =
      stageInclusion m horn (Nat.le_succ rank) := rfl

theorem attachment_reads_cells :
    (family.{u} m horn rank).cellInclusion.thenMap (comparison.{u} m horn rank) =
      attachCells.{u} m horn rank :=
  (family.{u} m horn rank).pushout.readsRight
    (stageInclusion m horn (Nat.le_succ rank)) (attachCells m horn rank) rfl

/-- The concrete next subpresheaf is the pushout of the previous
    subpresheaf and all horn cells with this rank. -/
def successorPushout :
    Pushout (family.{u} m horn rank).attachingMap (family.{u} m horn rank).boundaryInclusion
      (stageInclusion m horn (Nat.le_succ rank)) (attachCells.{u} m horn rank) := by
  let F := family.{u} m horn rank
  let toNext := comparison.{u} m horn rank
  let toPushout := intoAttachment.{u} m horn rank
  let fromOld := stageInclusion.{u} m horn (Nat.le_succ rank)
  let fromCells := attachCells.{u} m horn rank
  have oldReads : F.oldInclusion.thenMap toNext = fromOld := attachment_reads_old m horn rank
  have newReads : F.cellInclusion.thenMap toNext = fromCells := attachment_reads_cells m horn rank
  have backOld : fromOld.thenMap toPushout = F.oldInclusion :=
    (congrArg (fun map => map.thenMap toPushout) oldReads.symm).trans
      (congrArg F.oldInclusion.thenMap (attachment_other_round_trip m horn rank))
  have backNew : fromCells.thenMap toPushout = F.cellInclusion :=
    (congrArg (fun map => map.thenMap toPushout) newReads.symm).trans
      (congrArg F.cellInclusion.thenMap (attachment_other_round_trip m horn rank))
  refine
    { square := rfl
      glue := fun f g agrees => toPushout.thenMap (F.pushout.glue f g agrees)
      readsLeft := fun f g agrees => (congrArg (fun map => map.thenMap (F.pushout.glue f g agrees)) backOld).trans
        (F.pushout.readsLeft f g agrees)
      readsRight := fun f g agrees => (congrArg (fun map => map.thenMap (F.pushout.glue f g agrees)) backNew).trans
        (F.pushout.readsRight f g agrees)
      unique := ?_ }
  intro Q f g agreeOld agreeNew
  have agreesOnPushout := F.pushout.unique (toNext.thenMap f) (toNext.thenMap g)
    ((congrArg (fun map => map.thenMap f) oldReads).trans
      (agreeOld.trans (congrArg (fun map => map.thenMap g) oldReads.symm)))
    ((congrArg (fun map => map.thenMap f) newReads).trans
      (agreeNew.trans (congrArg (fun map => map.thenMap g) newReads.symm)))
  have cancel := attachment_round_trip.{u} m horn rank
  exact (congrArg (fun map => map.thenMap f) cancel).symm.trans
    ((congrArg toPushout.thenMap agreesOnPushout).trans (congrArg (fun map => map.thenMap g) cancel))

section Lifting

variable {E T : Simplicial.{u}} {test : Simplicial.Map E T}

/-- The successor inclusion has the lifting property of the actual
    horn coproduct used to attach its paired simplices. -/
def successorLifts (kan : SignatureSimplicialHorn.Kan test) :
    Lifts (stageInclusion.{u} m horn (Nat.le_succ rank)) test :=
  (successorPushout.{u} m horn rank).lift test
    (Lifts.sums (fun i => ((family.{u} m horn rank).boundary i).include_) (fun tag => kan (chart tag.down).shape))

omit rank in
def initialLifts (kan : SignatureSimplicialHorn.Kan test) :
    ∀ rank, Lifts (stageInclusion.{u} m horn (Nat.zero_le rank)) test
  | 0 => Lifts.alongInverse _ (Simplicial.Map.identity _)
      (Simplicial.Map.ext fun _ => rfl) (Simplicial.Map.ext fun _ => rfl)
  | rank+1 => by
    have composed := Lifts.compose (initialLifts kan rank) (successorLifts m horn rank kan)
    exact composed

omit rank in
/-- The boundary-by-horn box is a composite of finite stages of
    ordinary horn attachments and has the corresponding lifting
    property in every simplicial degree. -/
def boxLifts (kan : SignatureSimplicialHorn.Kan test) :
    Lifts (SignatureSimplicialHornGridFiltration.Box.{u} m horn).include_ test := by
  let first := Lifts.alongInverse (boxToZero.{u} m horn) (zeroToBox.{u} m horn)
    (Simplicial.Map.ext fun _ => rfl) (Simplicial.Map.ext fun _ => rfl) (test := test)
  let final := Lifts.alongInverse (stage.{u} m horn (last m horn)).include_ (intoLast.{u} m horn)
    (Simplicial.Map.ext fun _ => rfl) (Simplicial.Map.ext fun _ => rfl) (test := test)
  exact Lifts.compose (Lifts.compose first (initialLifts m horn kan (last m horn))) final

omit m horn rank in
def basicProducts : SignatureSimplicialHornProductReduction.BasicProducts.{u} :=
  fun m horn {_ _} _ kan => boxLifts m horn kan

end Lifting

end
end NatCubical.Glue.Sections.SignatureSimplicialHornGridAttachment
