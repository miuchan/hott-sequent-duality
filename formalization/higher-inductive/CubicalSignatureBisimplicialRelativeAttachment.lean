import CubicalSignatureBisimplicialSkeletalAttachment

namespace NatCubical.Glue.Sections.SignatureBisimplicialRelativeAttachment

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves.Nerve (OrdinalMap)
open SignatureSimplicialRealization (Simplicial Bisimplicial)
open SignatureBisimplicialSkeletalAttachment (earlier earlier_inner earlier_outer earlier_mono skeleton skeletonStep
  cells readCell read_inside read_boundary cellValue preimage_earlier covered_by_cells)
open SignatureSimplicialOrdinals (chooseSection chooseSection_comp)

universe u

noncomputable section

/-- A pointwise subdiagram of the actual bisimplicial set. -/
structure Subdiagram (Y : Bisimplicial.{u}) where
  holds : ∀ {p q : Nat}, (Y.row p).grade q → Prop
  inner : ∀ {p q q' : Nat} (a : OrdinalMap q' q) {x : (Y.row p).grade q}, holds x → holds ((Y.row p).restrict a x)
  outer : ∀ {p p' q : Nat} (a : OrdinalMap p' p) {x : (Y.row p).grade q}, holds x → holds ((Y.restrict a).apply x)

namespace Subdiagram

variable {Y : Bisimplicial.{u}} (S : Subdiagram Y)

def domain : Bisimplicial.{u} where
  row p := {
    grade q := {value : (Y.row p).grade q // S.holds value}
    restrict a value := ⟨(Y.row p).restrict a value.val, S.inner a value.property⟩
    ident value := Subtype.ext ((Y.row p).ident value.val)
    comp a b value := Subtype.ext ((Y.row p).comp a b value.val) }
  restrict a := ⟨fun value => ⟨(Y.restrict a).apply value.val, S.outer a value.property⟩,
    fun shape value => Subtype.ext ((Y.restrict a).natural shape value.val)⟩
  ident p := Simplicial.Map.ext fun value => Subtype.ext (congrArg (fun map : Simplicial.Map (Y.row p) (Y.row p) => map.apply value.val) (Y.ident p))
  comp {l _m k} a b := Simplicial.Map.ext fun value => Subtype.ext
    (congrArg (fun map : Simplicial.Map (Y.row k) (Y.row l) => map.apply value.val) (Y.comp a b))

def include_ : Bisimplicial.Map S.domain Y where
  row _ := ⟨Subtype.val, fun _ _ => rfl⟩
  natural _ := Simplicial.Map.ext fun _ => rfl

end Subdiagram

private def composite {A B C : Bisimplicial.{u}} (f : Bisimplicial.Map A B) (g : Bisimplicial.Map B C) : Bisimplicial.Map A C where
  row n := (f.row n).thenMap (g.row n)
  natural {m n} a := (congrArg (fun h : Simplicial.Map (A.row n) (B.row m) => h.thenMap (g.row m)) (f.natural a)).trans
    (congrArg (f.row n).thenMap (g.natural a))

variable {X Y : Bisimplicial.{u}} (f : Bisimplicial.Map X Y)

/-- The pointwise image in each actual pair of simplex degrees. -/
def inImage {p q : Nat} (value : (Y.row p).grade q) : Prop :=
  ∃ original : (X.row p).grade q, (f.row p).apply original = value

private theorem image_inner {p q q' : Nat} (shape : OrdinalMap q' q) {value : (Y.row p).grade q} (belongs : inImage f value) :
    inImage f ((Y.row p).restrict shape value) := by
  obtain ⟨original, reads⟩ := belongs
  exact ⟨(X.row p).restrict shape original, ((f.row p).natural shape original).trans (congrArg ((Y.row p).restrict shape) reads)⟩

private theorem image_outer {p p' q : Nat} (shape : OrdinalMap p' p) {value : (Y.row p).grade q} (belongs : inImage f value) :
    inImage f ((Y.restrict shape).apply value) := by
  obtain ⟨original, reads⟩ := belongs
  exact ⟨(X.restrict shape).apply original,
    (congrArg (fun map : Simplicial.Map (X.row p) (Y.row p') => map.apply original) (f.natural shape)).trans
      (congrArg (Y.restrict shape).apply reads)⟩

/-- A genuine surjective ordinal restriction reflects membership in
    the image: read it back along a chosen monotone section. -/
theorem image_reflect {p m q : Nat} (shape : OrdinalMap p m) (onto : Function.Surjective shape.value)
    (value : (Y.row m).grade q) (belongs : inImage f ((Y.restrict shape).apply value)) : inImage f value := by
  let sectionValue := chooseSection shape onto
  have round : (Y.restrict sectionValue).apply ((Y.restrict shape).apply value) = value :=
    congrArg (fun map : Simplicial.Map (Y.row m) (Y.row m) => map.apply value)
      ((Y.comp sectionValue shape).trans ((congrArg (fun a => Y.restrict a) (chooseSection_comp shape onto)).trans (Y.ident m)))
  exact round ▸ image_outer f sectionValue belongs

variable (n : Nat)

def previously {p q : Nat} (value : (Y.row p).grade q) : Prop := inImage f value ∨ earlier Y n value

private def previousSubdiagram : Subdiagram Y where
  holds := previously f n
  inner {_p _q _q'} shape {_value} proof := proof.imp (image_inner f shape) (earlier_inner Y n shape _)
  outer {_p _p' _q} shape {_value} proof := proof.imp (image_outer f shape) (earlier_outer Y n shape _)

/-- The relative skeleton at dimension n, with all the original image
    cells present from the beginning. -/
abbrev stage : Bisimplicial.{u} := (previousSubdiagram f n).domain

def stageStep : Bisimplicial.Map (stage f n) (stage f (n+1)) where
  row _ := ⟨fun value => ⟨value.val, value.property.imp id (earlier_mono Y (n+1) (Nat.le_succ n))⟩, fun _ _ => rfl⟩
  natural _ := Simplicial.Map.ext fun _ => rfl

def absoluteIntoStage : Bisimplicial.Map (skeleton Y n) (stage f n) where
  row _ := ⟨fun value => ⟨value.val, .inr value.property⟩, fun _ _ => rfl⟩
  natural _ := Simplicial.Map.ext fun _ => rfl

def latching : Simplicial.{u} := (stage f n).row n

/-- If f is pointwise mono, its original degree-n term embeds into the
    relative latching term by the same actual components of f. -/
def imageIntoLatching : Simplicial.Map (X.row n) (latching f n) where
  apply value := ⟨(f.row n).apply value, .inl ⟨value, rfl⟩⟩
  natural shape value := Subtype.ext ((f.row n).natural shape value)

theorem imageIntoLatching_injective {q : Nat} (mono : Function.Injective ((f.row n).apply (n := q))) :
    Function.Injective ((imageIntoLatching f n).apply (n := q)) :=
  fun _ _ same => mono (congrArg Subtype.val same)

private def relativeAttaches {p q : Nat} (point : ((cells Y n).row p).grade q) : Prop :=
  previously f n (readCell Y n point)

/-- Exact relative boundary: either the shape lies in the proper-image
    boundary, or its actual generator lies in the relative latching term. -/
theorem relative_preimage {p q : Nat} (point : ((cells Y n).row p).grade q) :
    relativeAttaches f n point ↔ ¬ Function.Surjective point.1.down.value ∨ previously f n point.2 := by
  constructor
  · intro before
    by_cases onto : Function.Surjective point.1.down.value
    · apply Or.inr
      rcases before with image | low
      · exact .inl (image_reflect f point.1.down onto point.2 image)
      · rcases (preimage_earlier Y n point).mp low with impossible | reduced
        · exact (impossible onto).elim
        · exact .inr reduced
    · exact .inl onto
  · rintro (boundary | image | low)
    · exact .inr (read_boundary Y n point boundary)
    · exact .inl (image_outer f point.1.down image)
    · exact .inr (earlier_outer Y n point.1.down point.2 low)

private def attachSubdiagram : Subdiagram (cells Y n) where
  holds := relativeAttaches f n
  inner {p _q _q'} shape {value} belongs := by
    have read : readCell Y n (((cells Y n).row p).restrict shape value) = (Y.row p).restrict shape (readCell Y n value) :=
      congrArg Subtype.val (((cellValue Y n).row p).natural shape value)
    change previously f n (readCell Y n (((cells Y n).row p).restrict shape value))
    rw [read]
    exact (previousSubdiagram f n).inner shape belongs
  outer {p p' _q} shape {value} belongs := by
    have read : readCell Y n (((cells Y n).restrict shape).apply value) = (Y.restrict shape).apply (readCell Y n value) :=
      congrArg Subtype.val (congrArg (fun map : Simplicial.Map ((cells Y n).row p) ((skeleton Y (n+1)).row p') =>
        map.apply value) ((cellValue Y n).natural shape))
    change previously f n (readCell Y n (((cells Y n).restrict shape).apply value))
    rw [read]
    exact (previousSubdiagram f n).outer shape belongs

abbrev attachingDomain : Bisimplicial.{u} := (attachSubdiagram f n).domain
abbrev attachingInclusion : Bisimplicial.Map (attachingDomain f n) (cells Y n) := (attachSubdiagram f n).include_

def attachToStage : Bisimplicial.Map (attachingDomain f n) (stage f n) where
  row _ := ⟨fun point => ⟨readCell Y n point.val, point.property⟩, fun shape point =>
    Subtype.ext ((Y.restrict point.val.1.down).natural shape point.val.2)⟩
  natural {p p'} shape := Simplicial.Map.ext fun {q} value => Subtype.ext
    (congrArg (fun point : ((skeleton Y (n+1)).row p).grade q => point.val)
      (congrArg (fun map : Simplicial.Map ((cells Y n).row p') ((skeleton Y (n+1)).row p) =>
        map.apply value.val) ((cellValue Y n).natural shape)))

def cellToStage : Bisimplicial.Map (cells Y n) (stage f (n+1)) :=
  composite (cellValue Y n) (absoluteIntoStage f (n+1))

theorem attaching_square {p q : Nat} (point : ((attachingDomain f n).row p).grade q) :
    ((stageStep f n).row p).apply (((attachToStage f n).row p).apply point) =
      ((cellToStage f n).row p).apply (((attachingInclusion f n).row p).apply point) := Subtype.ext rfl

def includeAbsoluteBoundary : Bisimplicial.Map (SignatureBisimplicialSkeletalAttachment.attachingDomain Y n) (attachingDomain f n) where
  row _ := ⟨fun point => ⟨point.val, .inr ((preimage_earlier Y n point.val).mpr point.property)⟩, fun _ _ => rfl⟩
  natural _ := Simplicial.Map.ext fun _ => rfl

/-- Every point in a relative skeletal successor is either an original
    earlier-stage point or the read of an actual dimension-n cell. -/
theorem covered {p q : Nat} (value : ((stage f (n+1)).row p).grade q) :
    (∃ old, ((stageStep f n).row p).apply (n := q) old = value) ∨ ∃ cell, ((cellToStage f n).row p).apply (n := q) cell = value := by
  rcases value.property with image | low
  · exact .inl ⟨⟨value.val, .inl image⟩, Subtype.ext rfl⟩
  · rcases covered_by_cells Y n ⟨value.val, low⟩ with ⟨old, reads⟩ | ⟨cell, reads⟩
    · exact .inl ⟨((absoluteIntoStage f n).row p).apply old,
        Subtype.ext (congrArg (fun point : ((skeleton Y (n+1)).row p).grade q => point.val) reads)⟩
    · exact .inr ⟨cell, Subtype.ext (congrArg (fun point : ((skeleton Y (n+1)).row p).grade q => point.val) reads)⟩

section Glue

variable {Z : Bisimplicial.{u}} (oldMap : Bisimplicial.Map (stage f n) Z) (newMap : Bisimplicial.Map (cells Y n) Z)

def Compatible : Prop := ∀ {p q : Nat} (point : ((attachingDomain f n).row p).grade q),
    (oldMap.row p).apply (((attachToStage f n).row p).apply point) =
      (newMap.row p).apply (((attachingInclusion f n).row p).apply point)

variable (compatible : Compatible f n oldMap newMap)

private abbrev oldAbsolute := composite (absoluteIntoStage f n) oldMap

include compatible in
private theorem compatibleAbsolute :
    SignatureBisimplicialSkeletalAttachment.Compatible Y n (oldAbsolute f n oldMap) newMap := by
  intro p q point
  exact compatible (((includeAbsoluteBoundary f n).row p).apply point)

private def gluedAbsolute : Bisimplicial.Map (skeleton Y (n+1)) Z :=
  SignatureBisimplicialSkeletalAttachment.glue Y n (oldAbsolute f n oldMap) newMap
    (compatibleAbsolute f n oldMap newMap compatible)

private theorem glueAbsolute_reads_old {p q : Nat} (point : ((skeleton Y n).row p).grade q) :
    ((gluedAbsolute f n oldMap newMap compatible).row p).apply (((skeletonStep Y n).row p).apply point) =
      (oldMap.row p).apply (((absoluteIntoStage f n).row p).apply point) :=
  SignatureBisimplicialSkeletalAttachment.glue_reads_old Y n (oldAbsolute f n oldMap) newMap
    (compatibleAbsolute f n oldMap newMap compatible) point

private theorem glueAbsolute_reads_cell {p q : Nat} (point : ((cells Y n).row p).grade q) :
    ((gluedAbsolute f n oldMap newMap compatible).row p).apply (((cellValue Y n).row p).apply point) =
      (newMap.row p).apply point :=
  SignatureBisimplicialSkeletalAttachment.glue_reads_cell Y n (oldAbsolute f n oldMap) newMap
    (compatibleAbsolute f n oldMap newMap compatible) point

private theorem overlap {p q : Nat} (point : ((skeleton Y (n+1)).row p).grade q) (belongs : previously f n point.val) :
    ((gluedAbsolute f n oldMap newMap compatible).row p).apply point = (oldMap.row p).apply ⟨point.val, belongs⟩ := by
  rcases covered_by_cells Y n point with ⟨old, same⟩ | ⟨cell, same⟩
  · subst point
    exact glueAbsolute_reads_old f n oldMap newMap compatible old
  · subst point
    exact (glueAbsolute_reads_cell f n oldMap newMap compatible cell).trans (compatible ⟨cell, belongs⟩).symm

private theorem absolute_outside {p q : Nat} (point : ((stage f (n+1)).row p).grade q)
    (outside : ¬ previously f n point.val) : earlier Y (n+1) point.val :=
  point.property.resolve_left (fun image => outside (.inl image))

private def glueValue {p q : Nat} (point : ((stage f (n+1)).row p).grade q) : (Z.row p).grade q := by
  classical
  exact if before : previously f n point.val then (oldMap.row p).apply ⟨point.val, before⟩
    else ((gluedAbsolute f n oldMap newMap compatible).row p).apply ⟨point.val, absolute_outside f n point before⟩

private theorem glue_readsOld {p q : Nat} (point : ((stage f n).row p).grade q) :
    glueValue f n oldMap newMap compatible (((stageStep f n).row p).apply point) = (oldMap.row p).apply point := by
  unfold glueValue
  split
  · rfl
  · rename_i outside
    exact (outside point.property).elim

private theorem glue_readsAbsolute {p q : Nat} (point : ((skeleton Y (n+1)).row p).grade q) :
    glueValue f n oldMap newMap compatible (((absoluteIntoStage f (n+1)).row p).apply point) =
      ((gluedAbsolute f n oldMap newMap compatible).row p).apply point := by
  unfold glueValue
  split
  · rename_i before
    exact (overlap f n oldMap newMap compatible point before).symm
  · rfl

private theorem glue_readsCell {p q : Nat} (point : ((cells Y n).row p).grade q) :
    glueValue f n oldMap newMap compatible (((cellToStage f n).row p).apply point) = (newMap.row p).apply point :=
  (glue_readsAbsolute f n oldMap newMap compatible (((cellValue Y n).row p).apply point)).trans
    (glueAbsolute_reads_cell f n oldMap newMap compatible point)

/-- The strict map out of the relative skeletal pushout. The original
    image and the absolute successor are glued along their actual common
    cells, using the agreement on the relative attaching domain. -/
def glue : Bisimplicial.Map (stage f (n+1)) Z where
  row p := ⟨glueValue f n oldMap newMap compatible, by
    intro q q' shape point
    rcases covered f n point with ⟨oldPoint, same⟩ | ⟨cell, same⟩
    · subst point
      exact (congrArg (glueValue f n oldMap newMap compatible) (((stageStep f n).row p).natural shape oldPoint).symm).trans
        ((glue_readsOld f n oldMap newMap compatible ((stage f n).row p |>.restrict shape oldPoint)).trans
          (((oldMap.row p).natural shape oldPoint).trans
            (congrArg ((Z.row p).restrict shape) (glue_readsOld f n oldMap newMap compatible oldPoint).symm)))
    · subst point
      exact (congrArg (glueValue f n oldMap newMap compatible) (((cellToStage f n).row p).natural shape cell).symm).trans
        ((glue_readsCell f n oldMap newMap compatible ((cells Y n).row p |>.restrict shape cell)).trans
          (((newMap.row p).natural shape cell).trans
            (congrArg ((Z.row p).restrict shape) (glue_readsCell f n oldMap newMap compatible cell).symm)))⟩
  natural {p p'} shape := Simplicial.Map.ext fun {q} point => by
    rcases covered f n point with ⟨oldPoint, same⟩ | ⟨cell, same⟩
    · subst point
      have inclusions := congrArg (fun map : Simplicial.Map ((stage f n).row p') ((stage f (n+1)).row p) =>
        map.apply oldPoint) ((stageStep f n).natural shape)
      have observed := congrArg (fun map : Simplicial.Map ((stage f n).row p') (Z.row p) =>
        map.apply oldPoint) (oldMap.natural shape)
      exact (congrArg (glueValue f n oldMap newMap compatible) inclusions.symm).trans
        ((glue_readsOld f n oldMap newMap compatible (((stage f n).restrict shape).apply oldPoint)).trans
          (observed.trans (congrArg (Z.restrict shape).apply (glue_readsOld f n oldMap newMap compatible oldPoint).symm)))
    · subst point
      have inclusions := congrArg (fun map : Simplicial.Map ((cells Y n).row p') ((stage f (n+1)).row p) =>
        map.apply cell) ((cellToStage f n).natural shape)
      have observed := congrArg (fun map : Simplicial.Map ((cells Y n).row p') (Z.row p) =>
        map.apply cell) (newMap.natural shape)
      exact (congrArg (glueValue f n oldMap newMap compatible) inclusions.symm).trans
        ((glue_readsCell f n oldMap newMap compatible (((cells Y n).restrict shape).apply cell)).trans
          (observed.trans (congrArg (Z.restrict shape).apply (glue_readsCell f n oldMap newMap compatible cell).symm)))

theorem glue_reads_old {p q : Nat} (point : ((stage f n).row p).grade q) :
    ((glue f n oldMap newMap compatible).row p).apply (((stageStep f n).row p).apply point) = (oldMap.row p).apply point :=
  glue_readsOld f n oldMap newMap compatible point

theorem glue_reads_cell {p q : Nat} (point : ((cells Y n).row p).grade q) :
    ((glue f n oldMap newMap compatible).row p).apply (((cellToStage f n).row p).apply point) = (newMap.row p).apply point :=
  glue_readsCell f n oldMap newMap compatible point

theorem glue_unique (other : Bisimplicial.Map (stage f (n+1)) Z)
    (readsOld : ∀ {p q : Nat} (point : ((stage f n).row p).grade q),
      (other.row p).apply (((stageStep f n).row p).apply point) = (oldMap.row p).apply point)
    (readsCell : ∀ {p q : Nat} (point : ((cells Y n).row p).grade q),
      (other.row p).apply (((cellToStage f n).row p).apply point) = (newMap.row p).apply point) :
    other = glue f n oldMap newMap compatible := by
  cases other with
  | mk rows _ =>
    have same : rows = (glue f n oldMap newMap compatible).row := by
      funext p
      apply Simplicial.Map.ext
      intro q point
      rcases covered f n point with ⟨old, reads⟩ | ⟨cell, reads⟩
      · subst point
        exact (readsOld old).trans (glue_reads_old f n oldMap newMap compatible old).symm
      · subst point
        exact (readsCell cell).trans (glue_reads_cell f n oldMap newMap compatible cell).symm
    cases same
    rfl

end Glue

section Exhaustion

private theorem zero_image {p q : Nat} (point : ((stage f 0).row p).grade q) : inImage f point.val :=
  point.property.resolve_right (fun ⟨_, small, _⟩ => Nat.not_lt_zero _ small)

def imageAtZero : Bisimplicial.Map X (stage f 0) where
  row p := ⟨fun point => ⟨(f.row p).apply point, .inl ⟨point, rfl⟩⟩,
    fun shape value => Subtype.ext ((f.row p).natural shape value)⟩
  natural {p p'} shape := Simplicial.Map.ext fun value => Subtype.ext
    (congrArg (fun map : Simplicial.Map (X.row p') (Y.row p) => map.apply value) (f.natural shape))

private def recoverZero {p q : Nat} (point : ((stage f 0).row p).grade q) : (X.row p).grade q :=
  Classical.choose (zero_image f point)

private theorem recoverZero_reads {p q : Nat} (point : ((stage f 0).row p).grade q) :
    (f.row p).apply (recoverZero f point) = point.val := Classical.choose_spec (zero_image f point)

variable (mono : ∀ p q, Function.Injective ((f.row p).apply (n := q)))

/-- A monomorphism identifies its original bisimplicial source with the
    actual zero stage of the relative filtration. -/
def zeroToSource : Bisimplicial.Map (stage f 0) X where
  row p := ⟨recoverZero f, fun {m _n} shape point => mono p m
    ((recoverZero_reads f (((stage f 0).row p).restrict shape point)).trans
      (((congrArg ((Y.row p).restrict shape) (recoverZero_reads f point)).symm).trans
        ((f.row p).natural shape (recoverZero f point)).symm))⟩
  natural {p p'} shape := Simplicial.Map.ext fun {q} point => mono p q
    ((recoverZero_reads f (((stage f 0).restrict shape).apply point)).trans
      ((congrArg (Y.restrict shape).apply (recoverZero_reads f point)).symm.trans
        ((congrArg (fun map : Simplicial.Map (X.row p') (Y.row p) => map.apply (recoverZero f point)) (f.natural shape)).symm)))

theorem zero_source_round {p q : Nat} (point : (X.row p).grade q) :
    ((zeroToSource f mono).row p).apply (((imageAtZero f).row p).apply point) = point :=
  mono p q (recoverZero_reads f (((imageAtZero f).row p).apply point))

theorem source_zero_round {p q : Nat} (point : ((stage f 0).row p).grade q) :
    ((imageAtZero f).row p).apply (((zeroToSource f mono).row p).apply point) = point :=
  Subtype.ext (recoverZero_reads f point)

def stageInclude {n m : Nat} (less : n ≤ m) : Bisimplicial.Map (stage f n) (stage f m) where
  row _ := ⟨fun value => ⟨value.val, value.property.imp id (earlier_mono Y m less)⟩, fun _ _ => rfl⟩
  natural _ := Simplicial.Map.ext fun _ => rfl

def stageRead (n : Nat) : Bisimplicial.Map (stage f n) Y := (previousSubdiagram f n).include_

theorem stageInclude_reads {n m p q : Nat} (less : n ≤ m) (point : ((stage f n).row p).grade q) :
    ((stageRead f m).row p).apply (((stageInclude f less).row p).apply point) = ((stageRead f n).row p).apply point := rfl

/-- A point in outer rank p already occurs at stage p+1, through
    the literal identity ordinal map on its own rank. -/
def stagePoint {p q : Nat} (point : (Y.row p).grade q) : ((stage f (p+1)).row p).grade q :=
  ⟨point, .inr ⟨p, Nat.lt_succ_self p, OrdinalMap.identity p, point,
    congrArg (fun map : Simplicial.Map (Y.row p) (Y.row p) => map.apply point) (Y.ident p)⟩⟩

theorem stagePoint_reads {p q : Nat} (point : (Y.row p).grade q) :
    ((stageRead f (p+1)).row p).apply (stagePoint f point) = point := rfl

section Colimit

variable {T : Bisimplicial.{u}} (cocone : ∀ n, Bisimplicial.Map (stage f n) T)

def StageCompatible : Prop := ∀ {n m}, (less : n ≤ m) → ∀ {p q : Nat} (point : ((stage f n).row p).grade q),
    ((cocone m).row p).apply (((stageInclude f less).row p).apply point) = ((cocone n).row p).apply point

private def coconeValue {p q : Nat} (point : (Y.row p).grade q) : (T.row p).grade q :=
  ((cocone (p+1)).row p).apply (stagePoint f point)

variable (agrees : StageCompatible f cocone)

include agrees in
private theorem cocone_reads {n p q : Nat} (point : ((stage f n).row p).grade q) :
    coconeValue f cocone (((stageRead f n).row p).apply point) = ((cocone n).row p).apply point := by
  let common := max n (p+1)
  let first : p+1 ≤ common := Nat.le_max_right _ _
  let next : n ≤ common := Nat.le_max_left _ _
  exact (agrees first (stagePoint f point.val)).symm.trans
    ((congrArg ((cocone common).row p).apply (Subtype.ext rfl)).trans (agrees next point))

/-- The relative stages exhaust the ambient object. A compatible
    sequential cocone descends by reading each point at its own rank. -/
def colimitLift : Bisimplicial.Map Y T where
  row p := ⟨coconeValue f cocone, fun shape point =>
    ((cocone (p+1)).row p).natural shape (stagePoint f point)⟩
  natural {p p'} shape := Simplicial.Map.ext fun value =>
    (cocone_reads f cocone agrees (((stage f (p'+1)).restrict shape).apply (stagePoint f value))).trans
      (congrArg (fun map : Simplicial.Map ((stage f (p'+1)).row p') (T.row p) => map.apply (stagePoint f value))
        ((cocone (p'+1)).natural shape))

theorem colimitLift_reads {n p q : Nat} (point : ((stage f n).row p).grade q) :
    ((colimitLift f cocone agrees).row p).apply (((stageRead f n).row p).apply point) = ((cocone n).row p).apply point :=
  cocone_reads f cocone agrees point

theorem colimitLift_unique (other : Bisimplicial.Map Y T)
    (reads : ∀ {n p q : Nat} (point : ((stage f n).row p).grade q),
      (other.row p).apply (((stageRead f n).row p).apply point) = ((cocone n).row p).apply point) :
    other = colimitLift f cocone agrees := by
  cases other with
  | mk rows _ =>
    have same : rows = (colimitLift f cocone agrees).row :=
      funext fun p => Simplicial.Map.ext fun point => reads (stagePoint f point)
    cases same
    rfl

end Colimit
end Exhaustion

end
end NatCubical.Glue.Sections.SignatureBisimplicialRelativeAttachment
