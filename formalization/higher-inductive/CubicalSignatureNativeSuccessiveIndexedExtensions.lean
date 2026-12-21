import CubicalSignatureNativeEnrichedIndexedExtension

namespace NatCubical.Glue.Sections.SignatureNativeSuccessiveIndexedExtensions

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Algebra Preserves StageMap)
open SignatureNativePrefixRecursiveCellTower.Ordinal
open SignatureNativePrefixRecursiveCellTower.Directed
open SignatureNativeIndexedGuardedOperations (signature FamilyAlgebra read read_name name_read preserves_iff)
open SignatureNativeIndexedAlgebraExtension (labels joint olderPart base unit unit_preserves extend extend_preserves extend_unit extend_unique)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {I J K : Type (u+1)} {A : Context.{u}}
  (older : I → Signature A) (middle : J → Signature A) (later : K → Signature A)

abbrev leftLabels := labels (labels older middle) later
abbrev rightLabels := labels older (labels middle later)
abbrev Left := Algebra (signature (leftLabels older middle later))
abbrev Right := Algebra (signature (rightLabels older middle later))

/-- Retag the three original operation families to the grouped order. -/
def group (model : Left older middle later) : Right older middle later :=
  let original := read (leftLabels older middle later) model
  let family : FamilyAlgebra (rightLabels older middle later) := {
    carrier := model.carrier
    operation
      | .inl i => original.operation (.inl (.inl i))
      | .inr (.inl j) => original.operation (.inl (.inr j))
      | .inr (.inr k) => original.operation (.inr k)
    agrees
      | .inl i => original.agrees (.inl (.inl i))
      | .inr (.inl j) => original.agrees (.inl (.inr j))
      | .inr (.inr k) => original.agrees (.inr k) }
  family.name _

/-- Retag the same operations for the two successive installations. -/
def ungroup (model : Right older middle later) : Left older middle later :=
  let original := read (rightLabels older middle later) model
  let family : FamilyAlgebra (leftLabels older middle later) := {
    carrier := model.carrier
    operation
      | .inl (.inl i) => original.operation (.inl i)
      | .inl (.inr j) => original.operation (.inr (.inl j))
      | .inr k => original.operation (.inr (.inr k))
    agrees
      | .inl (.inl i) => original.agrees (.inl i)
      | .inl (.inr j) => original.agrees (.inr (.inl j))
      | .inr k => original.agrees (.inr (.inr k)) }
  family.name _

private theorem sameFamily {L : Type (u+1)} {operations : L → Signature A} {X : Object A}
    {first next : ∀ i, Move ((operations i).input.obj X) X}
    {firstGuard : ∀ i, ((operations i).includeGuard X).val.thenMap (first i).val = ((operations i).boundary X).val}
    {nextGuard : ∀ i, ((operations i).includeGuard X).val.thenMap (next i).val = ((operations i).boundary X).val}
    (same : first = next) :
    (⟨X, first, firstGuard⟩ : FamilyAlgebra operations) = ⟨X, next, nextGuard⟩ := by
  cases same
  rfl

theorem group_ungroup (model : Right older middle later) :
    group older middle later (ungroup older middle later model) = model := by
  let together := group older middle later (ungroup older middle later model)
  have same : read (rightLabels older middle later) together = read (rightLabels older middle later) model :=
    sameFamily (funext fun label => by
      rcases label with i | j | k <;> rfl)
  exact (name_read _ together).symm.trans ((congrArg (fun family => family.name _) same).trans (name_read _ model))

theorem ungroup_group (model : Left older middle later) :
    ungroup older middle later (group older middle later model) = model := by
  let together := ungroup older middle later (group older middle later model)
  have same : read (leftLabels older middle later) together = read (leftLabels older middle later) model :=
    sameFamily (funext fun label => by
      rcases label with (i | j) | k <;> rfl)
  exact (name_read _ together).symm.trans ((congrArg (fun family => family.name _) same).trans (name_read _ model))

theorem group_preserves {source target : Left older middle later} {move : Move source.carrier target.carrier}
    (keeps : Preserves (signature (leftLabels older middle later)) source target move) :
    Preserves (signature (rightLabels older middle later)) (group older middle later source)
      (group older middle later target) move := by
  have perLabel := (preserves_iff _ source target move).mp keeps
  apply (preserves_iff (rightLabels older middle later) (group older middle later source)
    (group older middle later target) move).mpr
  intro label
  rcases label with i | j | k
  · exact perLabel (.inl (.inl i))
  · exact perLabel (.inl (.inr j))
  · exact perLabel (.inr k)

theorem ungroup_preserves {source target : Right older middle later} {move : Move source.carrier target.carrier}
    (keeps : Preserves (signature (rightLabels older middle later)) source target move) :
    Preserves (signature (leftLabels older middle later)) (ungroup older middle later source)
      (ungroup older middle later target) move := by
  have perLabel := (preserves_iff _ source target move).mp keeps
  apply (preserves_iff (leftLabels older middle later) (ungroup older middle later source)
    (ungroup older middle later target) move).mpr
  intro label
  rcases label with (i | j) | k
  · exact perLabel (.inl i)
  · exact perLabel (.inr (.inl j))
  · exact perLabel (.inr (.inr k))


section Installed

variable {L M : Type (u+1)} (first : L → Signature A) (added : M → Signature A) (initial : FamilyAlgebra first)

/-- The actual ordinal history and completion of one named block,
    starting from the already installed algebra. -/
structure Installation where
  order : OrdinalShape.{u}
  seed : order.Index
  least : ∀ a, order.atOrBefore seed a
  complete : (FromStage.history (O := order) (joint first added) (base first added initial) seed).Complete

namespace Installation

variable {first added initial} (installed : Installation first added initial)

abbrev algebra := installed.complete.algebra

abbrev seedMove : Move initial.carrier installed.algebra.carrier :=
  unit first added initial installed.least installed.complete

theorem keeps_seed :
    Preserves (signature first) (initial.name first) ((olderPart first added installed.algebra).name first)
      installed.seedMove :=
  unit_preserves first added initial installed.least installed.complete

variable {target : Algebra (joint first added)} (incoming : Move initial.carrier target.carrier)
  (retains : Preserves (signature first) (initial.name first) ((olderPart first added target).name first) incoming)

abbrev lift : Move installed.algebra.carrier target.carrier :=
  extend first added initial incoming retains installed.least installed.complete

theorem lift_preserves : Preserves (joint first added) installed.algebra target (installed.lift incoming retains) :=
  extend_preserves first added initial incoming retains installed.least installed.complete

theorem lift_seed : installed.seedMove.thenDo (installed.lift incoming retains) = incoming :=
  Subtype.ext (extend_unit first added initial incoming retains installed.least installed.complete)

theorem lift_unique (move : Move installed.algebra.carrier target.carrier)
    (keeps : Preserves (joint first added) installed.algebra target move)
    (onSeed : installed.seedMove.thenDo move = incoming) :
    move = installed.lift incoming retains :=
  extend_unique first added initial incoming retains installed.least installed.complete move keeps (congrArg Subtype.val onSeed)


abbrev history := FromStage.history (O := installed.order) (joint first added)
  (base first added initial) installed.seed

abbrev stageAt (cut : installed.order.Index) := FromStage.stage (O := installed.order) (joint first added)
  (base first added initial) cut

/-- The original partial state selected at this exact ordinal cut. -/
abbrev atCut (cut : installed.order.Index) : StageMap (joint first added) (installed.stageAt cut) target :=
  (FromStage.Relative.evaluate installed.least
    (SignatureNativeIndexedAlgebraExtension.anchor first added initial incoming retains) cut).val

theorem lift_after_cut (cut : installed.order.Index) :
    (installed.history.after.leg cut).val.thenMap (installed.lift incoming retains).val =
      (installed.atCut incoming retains cut).after.val :=
  (History.TargetCone.carrierCone installed.history (FromStage.Relative.targetCone installed.least
    (SignatureNativeIndexedAlgebraExtension.anchor first added initial incoming retains))).reads cut

theorem lift_before_cut (cut : installed.order.Index) :
    (installed.history.retained.leg cut).val.thenMap (installed.lift incoming retains).val =
      (installed.atCut incoming retains cut).before.val :=
  History.TargetCone.before_reads installed.history (FromStage.Relative.targetCone installed.least
    (SignatureNativeIndexedAlgebraExtension.anchor first added initial incoming retains)) cut

open SignatureNativeIndexedGuardedOperations.Stage (operationAt original_guard)

/-- At any original cut the named operation is evaluated on the
    selected earlier input map, including under a change of label group. -/
theorem lift_named_operation (cut : installed.order.Index) (label : Sum L M) :
    ((operationAt (installed.stageAt cut) label).val.thenMap (installed.history.after.leg cut).val).thenMap
        (installed.lift incoming retains).val =
      ((labels first added label).input.map (installed.atCut incoming retains cut).before).val.thenMap
        ((read (labels first added) target).operation label).val :=
  (congrArg (operationAt (installed.stageAt cut) label).val.thenMap (installed.lift_after_cut incoming retains cut)).trans
    (congrArg (SignatureNativeIndexedGuardedOperations.inputName (labels first added)
      (installed.stageAt cut).before label).val.thenMap (installed.atCut incoming retains cut).onOperations)

theorem lift_named_guard (cut : installed.order.Index) (label : Sum L M) :
    ((labels first added label).includeGuard (installed.stageAt cut).before).val.thenMap
        (((operationAt (installed.stageAt cut) label).val.thenMap (installed.history.after.leg cut).val).thenMap
          (installed.lift incoming retains).val) =
      ((labels first added label).boundary (installed.stageAt cut).before).val.thenMap
        (installed.atCut incoming retains cut).before.val :=
  (congrArg (fun map => map.thenMap ((installed.history.after.leg cut).val.thenMap (installed.lift incoming retains).val))
    (original_guard (installed.stageAt cut) label)).trans
    ((congrArg (fun map => (((labels first added label).boundary (installed.stageAt cut).before).val.thenMap
      (installed.stageAt cut).inclusion.val).thenMap map) (installed.lift_after_cut incoming retains cut)).trans
        (congrArg ((labels first added label).boundary (installed.stageAt cut).before).val.thenMap
          (installed.atCut incoming retains cut).onSeed))

end Installation

abbrev earlierPart (model : Algebra (joint first added)) : Algebra (signature first) :=
  (olderPart first added model).name first

variable {first added}

theorem preserves_earlier {source target : Algebra (joint first added)} {move : Move source.carrier target.carrier}
    (preserves : Preserves (joint first added) source target move) :
    Preserves (signature first) (earlierPart first added source) (earlierPart first added target) move := by
  have each := (preserves_iff (labels first added) source target move).mp preserves
  apply (preserves_iff first (earlierPart first added source) (earlierPart first added target) move).mpr
  intro i
  exact each (.inl i)

end Installed

variable (initial : FamilyAlgebra older)
  (installed : Installation older middle initial)
  (following : Installation (labels older middle) later (read (labels older middle) installed.algebra))

private abbrev prefixPart (model : Left older middle later) : Algebra (joint older middle) :=
  earlierPart (labels older middle) later model

private abbrev oldestPart (model : Left older middle later) : Algebra (signature older) :=
  earlierPart older middle (prefixPart older middle later model)

private theorem oldest_group (model : Left older middle later) :
    oldestPart older middle later model = earlierPart older (labels middle later) (group older middle later model) := rfl

private theorem preservesNamedSource {L : Type (u+1)} {ops : L → Signature A}
    {source target : Algebra (signature ops)} {move : Move source.carrier target.carrier} :
    Preserves (signature ops) ((read ops source).name ops) target move ↔
      Preserves (signature ops) source target move := by
  constructor
  · intro proof
    exact (preserves_iff ops source target move).mpr
      ((preserves_iff ops ((read ops source).name ops) target move).mp proof)
  · intro proof
    exact (preserves_iff ops ((read ops source).name ops) target move).mpr
      ((preserves_iff ops source target move).mp proof)

abbrev successiveUnit : Move initial.carrier following.algebra.carrier :=
  installed.seedMove.thenDo following.seedMove

theorem successive_keeps :
    Preserves (signature older) (initial.name older) (oldestPart older middle later following.algebra)
      (successiveUnit older middle later initial installed following) := by
  have middleKept : Preserves (joint older middle) installed.algebra
      (prefixPart older middle later following.algebra) following.seedMove :=
    (preservesNamedSource (source := installed.algebra)).mp following.keeps_seed
  exact installed.keeps_seed.thenDo (preserves_earlier middleKept)

variable {initial} {target : Left older middle later}
  (incoming : Move initial.carrier target.carrier)
  (retains : Preserves (signature older) (initial.name older) (oldestPart older middle later target) incoming)

abbrev firstLift : Move installed.algebra.carrier (prefixPart older middle later target).carrier :=
  installed.lift (target := prefixPart older middle later target) incoming retains

private theorem firstLift_keeps :
    Preserves (joint older middle) ((read (labels older middle) installed.algebra).name (labels older middle))
      (prefixPart older middle later target)
      (firstLift older middle later installed incoming retains) := by
  have result := installed.lift_preserves (target := prefixPart older middle later target) incoming retains
  exact (preservesNamedSource (ops := labels older middle) (source := installed.algebra)
    (target := prefixPart older middle later target) (move := firstLift older middle later installed incoming retains)).mpr result

/-- The true ordinal extension for each successive block evaluates
    into the same target and preserves every older operation. -/
def successiveLift : Move following.algebra.carrier target.carrier :=
  following.lift (firstLift older middle later installed incoming retains)
    (firstLift_keeps older middle later installed incoming retains)

theorem successiveLift_preserves : Preserves (signature (leftLabels older middle later))
    following.algebra target (successiveLift older middle later installed following incoming retains) :=
  following.lift_preserves _ _

theorem successiveLift_middle :
    following.seedMove.thenDo (successiveLift older middle later installed following incoming retains) =
      firstLift older middle later installed incoming retains :=
  following.lift_seed _ _

theorem successiveLift_seed :
    (successiveUnit older middle later initial installed following).thenDo
      (successiveLift older middle later installed following incoming retains) = incoming := by
  have middleRead := successiveLift_middle older middle later installed following incoming retains
  have firstRead := installed.lift_seed (target := prefixPart older middle later target) incoming retains
  exact (congrArg installed.seedMove.thenDo middleRead).trans firstRead


/-- Successive installation is already free for every target with the
    three original families installed, measured under the first seed. -/
theorem successiveLift_unique (candidate : Move following.algebra.carrier target.carrier)
    (preserves : Preserves (signature (leftLabels older middle later)) following.algebra target candidate)
    (onSeed : (successiveUnit older middle later initial installed following).thenDo candidate = incoming) :
    candidate = successiveLift older middle later installed following incoming retains := by
  have kept := following.keeps_seed.thenDo (preserves_earlier preserves)
  have prefixKept : Preserves (joint older middle) installed.algebra (prefixPart older middle later target)
      (following.seedMove.thenDo candidate) :=
    (preservesNamedSource (ops := labels older middle) (source := installed.algebra)
      (target := prefixPart older middle later target)).mp kept
  have middleRead := installed.lift_unique (target := prefixPart older middle later target) incoming retains
    (following.seedMove.thenDo candidate) prefixKept onSeed
  exact following.lift_unique _ (firstLift_keeps older middle later installed incoming retains) candidate preserves middleRead

section Grouped

variable (grouped : Installation older (labels middle later) initial)

private theorem keeps_grouped :
    Preserves (signature older) (initial.name older)
      (oldestPart older middle later (ungroup older middle later grouped.algebra)) grouped.seedMove := by
  have each := (preserves_iff older (initial.name older)
    (earlierPart older (labels middle later) grouped.algebra) grouped.seedMove).mp grouped.keeps_seed
  apply (preserves_iff older (initial.name older)
    (oldestPart older middle later (ungroup older middle later grouped.algebra)) grouped.seedMove).mpr
  intro i
  exact each i

private theorem keeps_successive_grouped :
    Preserves (signature older) (initial.name older)
      (earlierPart older (labels middle later) (group older middle later following.algebra))
      (successiveUnit older middle later initial installed following) :=
  successive_keeps older middle later initial installed following

/-- The comparison from the two actual sequential ordinal
    completions to the actual grouped ordinal completion. -/
def toGrouped : Move following.algebra.carrier grouped.algebra.carrier :=
  successiveLift older middle later installed following (target := ungroup older middle later grouped.algebra)
    grouped.seedMove (keeps_grouped older middle later grouped)

/-- The comparison back preserves the same named argument probes. -/
def toSuccessive : Move grouped.algebra.carrier following.algebra.carrier :=
  grouped.lift (target := group older middle later following.algebra)
    (successiveUnit older middle later initial installed following)
    (keeps_successive_grouped older middle later installed following)

theorem toGrouped_seed :
    (successiveUnit older middle later initial installed following).thenDo
      (toGrouped older middle later installed following grouped) = grouped.seedMove :=
  successiveLift_seed older middle later installed following _ (keeps_grouped older middle later grouped)

theorem toGrouped_middle :
    following.seedMove.thenDo (toGrouped older middle later installed following grouped) =
      firstLift older middle later installed (target := ungroup older middle later grouped.algebra) grouped.seedMove
        (keeps_grouped older middle later grouped) :=
  successiveLift_middle older middle later installed following _ (keeps_grouped older middle later grouped)

theorem toSuccessive_seed :
    grouped.seedMove.thenDo (toSuccessive older middle later installed following grouped) =
      successiveUnit older middle later initial installed following :=
  grouped.lift_seed (target := group older middle later following.algebra) _
    (keeps_successive_grouped older middle later installed following)

theorem toGrouped_preserves :
    Preserves (signature (rightLabels older middle later)) (group older middle later following.algebra)
      grouped.algebra (toGrouped older middle later installed following grouped) := by
  have strict := successiveLift_preserves older middle later installed following
    (target := ungroup older middle later grouped.algebra) grouped.seedMove (keeps_grouped older middle later grouped)
  have each := (preserves_iff (leftLabels older middle later) following.algebra
    (ungroup older middle later grouped.algebra) _).mp strict
  apply (preserves_iff (rightLabels older middle later) (group older middle later following.algebra)
    grouped.algebra (toGrouped older middle later installed following grouped)).mpr
  intro label
  rcases label with i | j | k
  · exact each (.inl (.inl i))
  · exact each (.inl (.inr j))
  · exact each (.inr k)

theorem toSuccessive_preserves :
    Preserves (signature (rightLabels older middle later)) grouped.algebra
      (group older middle later following.algebra) (toSuccessive older middle later installed following grouped) :=
  grouped.lift_preserves (target := group older middle later following.algebra) _
    (keeps_successive_grouped older middle later installed following)

theorem toGrouped_named (label : Sum I (Sum J K)) :
    ((read (rightLabels older middle later) (group older middle later following.algebra)).operation label).val.thenMap
        (toGrouped older middle later installed following grouped).val =
      ((rightLabels older middle later label).input.map
        (toGrouped older middle later installed following grouped)).val.thenMap
          ((read (rightLabels older middle later) grouped.algebra).operation label).val :=
  (preserves_iff (rightLabels older middle later) (group older middle later following.algebra) grouped.algebra
    (toGrouped older middle later installed following grouped)).mp
      (toGrouped_preserves older middle later installed following grouped) label

theorem toGrouped_guard (label : Sum I (Sum J K)) :
    ((rightLabels older middle later label).guard.map
      (toGrouped older middle later installed following grouped)).val.thenMap
        ((rightLabels older middle later label).boundary grouped.algebra.carrier).val =
      ((rightLabels older middle later label).boundary following.algebra.carrier).val.thenMap
        (toGrouped older middle later installed following grouped).val :=
  (rightLabels older middle later label).boundary_natural (toGrouped older middle later installed following grouped)

private theorem toSuccessive_preservesLeft :
    Preserves (signature (leftLabels older middle later)) (ungroup older middle later grouped.algebra)
      following.algebra (toSuccessive older middle later installed following grouped) := by
  have each := (preserves_iff (rightLabels older middle later) grouped.algebra
    (group older middle later following.algebra) _).mp (toSuccessive_preserves older middle later installed following grouped)
  apply (preserves_iff (leftLabels older middle later) (ungroup older middle later grouped.algebra)
    following.algebra (toSuccessive older middle later installed following grouped)).mpr
  intro label
  rcases label with (i | j) | k
  · exact each (.inl i)
  · exact each (.inr (.inl j))
  · exact each (.inr (.inr k))

theorem successive_grouped :
    (toGrouped older middle later installed following grouped).thenDo
      (toSuccessive older middle later installed following grouped) = Move.id following.algebra.carrier := by
  let first := toGrouped older middle later installed following grouped
  let next := toSuccessive older middle later installed following grouped
  let seed := successiveUnit older middle later initial installed following
  have kept := (successiveLift_preserves older middle later installed following
    (target := ungroup older middle later grouped.algebra) grouped.seedMove (keeps_grouped older middle later grouped)).thenDo
      (toSuccessive_preservesLeft older middle later installed following grouped)
  have named : seed.thenDo (first.thenDo next) = seed :=
    (congrArg (fun move => move.thenDo next) (toGrouped_seed older middle later installed following grouped)).trans
      (toSuccessive_seed older middle later installed following grouped)
  let oldKept := successive_keeps older middle later initial installed following
  exact (successiveLift_unique older middle later installed following seed oldKept (first.thenDo next) kept named).trans
    (successiveLift_unique older middle later installed following seed oldKept (Move.id following.algebra.carrier)
      (Preserves.identity following.algebra) rfl).symm

theorem grouped_successive :
    (toSuccessive older middle later installed following grouped).thenDo
      (toGrouped older middle later installed following grouped) = Move.id grouped.algebra.carrier := by
  let first := toSuccessive older middle later installed following grouped
  let next := toGrouped older middle later installed following grouped
  let seed := grouped.seedMove
  have named : seed.thenDo (first.thenDo next) = seed :=
    (congrArg (fun move => move.thenDo next) (toSuccessive_seed older middle later installed following grouped)).trans
      (toGrouped_seed older middle later installed following grouped)
  have kept := (toSuccessive_preserves older middle later installed following grouped).thenDo
    (toGrouped_preserves older middle later installed following grouped)
  exact (grouped.lift_unique seed grouped.keeps_seed (first.thenDo next) kept named).trans
    (grouped.lift_unique seed grouped.keeps_seed (Move.id grouped.algebra.carrier)
      (Preserves.identity grouped.algebra) rfl).symm

/-- The two free presentations are strictly isomorphic over the
    same result base and under the exact original algebra. -/
def iso : Iso following.algebra.carrier.total grouped.algebra.carrier.total where
  forward := (toGrouped older middle later installed following grouped).val
  backward := (toSuccessive older middle later installed following grouped).val
  backward_forward point :=
    congrArg (fun move => move.val.apply point) (successive_grouped older middle later installed following grouped)
  forward_backward point :=
    congrArg (fun move => move.val.apply point) (grouped_successive older middle later installed following grouped)

end Grouped
end
end NatCubical.Glue.Sections.SignatureNativeSuccessiveIndexedExtensions
